//! The environment as Lean code sees it: a Lean `Environment` whose header, diagnostics and flags are Lean
//! values and whose constant map and extension states are the engine's. Constants are looked up through the
//! engine (so the hidden target stays hidden from meta code) and become Lean `ConstantInfo`s; extension states
//! live in [`Exts`], versioned so that an environment Lean modifies keeps its own.
use crate::elab::lean_meta::lend::Lend as _;
use super::{MetaHost, owned};
use super::handles::expr;
use super::syntax::{lean_name, native_name};
use crate::core::Core;
use crate::meta::Resolved;
use crate::env::{Const, Hints, Kind};
use crate::modules::Exported;
use crate::name::Name;
use crate::record::RecordLayer;
use lean_rt::images::Images;
use lean_rt::interp::{Own, Prim, R, Rt, Trap, trap};
use lean_rt::typed::{Erased, Typed};
use lean_rt::name::NameKey;
use lean_rt::obj::*;
use crate::shared::Shared;
use rustc_hash::{FxHashMap, FxHashSet};

type H<C> = MetaHost<C>;

/// Borrowed immutable image entries, by module and exported/private part. Null is unread, `bx(0)` absent. With the
/// modules that have entries, in the directory's order.
#[derive(Clone)]
struct ImageEntryTable(std::rc::Rc<[[O; 2]]>, std::rc::Rc<[usize]>);

impl ImageEntryTable {
    fn get(&self, module: usize, private: bool) -> Option<O> {
        let o = self.0[module][usize::from(private)];
        (!o.is_null()).then_some(o)
    }

    /// Whether the module's part has a nonempty entry array.
    fn has_entries(&self, module: usize, private: bool) -> bool {
        self.get(module, private).is_some_and(|a| unsafe { array_size(a) } > 0)
    }

    /// The modules that have entries.
    fn present(&self) -> &[usize] {
        &self.1
    }
}

#[path = "env/realize.rs"]
mod realize;

#[derive(Clone)]
pub(super) struct Checkpoint(realize::View);

pub(super) fn checkpoint(exts: &mut Exts) -> Checkpoint {
    Checkpoint(realize::View::capture(exts))
}

/// Whether the current extension view is the one `saved` captured, unchanged since.
pub(super) fn checkpoint_is_current(exts: &Exts, saved: &Checkpoint) -> bool {
    saved.0.is_current(exts)
}

pub(super) fn restore_checkpoint(exts: &mut Exts, saved: Option<&Checkpoint>) {
    let mut view = saved.map_or_else(realize::View::default, |s| s.0.clone());
    view.swap(exts);
}

/// Make `saved`'s extension states the current ones and keep the current ones in `saved`, the constants view staying
/// (`View::swap_extensions`): swapping again goes back.
pub(super) fn swap_checkpoint_extensions(exts: &mut Exts, saved: &mut Checkpoint) {
    saved.0.swap_extensions(exts);
}

/// Whether the current extension states are those `saved` captured, unchanged since.
pub(super) fn checkpoint_extensions_current(exts: &Exts, saved: &Checkpoint) -> bool {
    saved.0.extensions_current(exts)
}
mod async_consts;
mod compiler;
mod epochs;
pub(super) mod lifetimes;
mod maps;
pub(super) use realize::{K_MODULES, cell_context, owned as retain_value, published as publish_value, retain_cell_value};

pub(super) use async_consts::{K_ASYNC_CONSTS, view_field as async_consts_field};

/// External objects standing for the parts of an environment the engine keeps.
pub const K_CONSTS: usize = 10;
pub const K_EXTS: usize = 11;
pub const K_OPAQUE: usize = 12;
/// The extension states of the imported modules' IR (`irBaseExts`).
pub const K_IR_EXTS: usize = 14;
/// The imported entries available to tooling through `Environment.serverBaseExts`.
const K_SERVER_EXTS: usize = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum OLeanLevel { Exported, Server, Private }

impl OLeanLevel {
    fn declaration(import_all: bool) -> Self {
        if import_all { Self::Private } else { Self::Exported }
    }
}

/// An interned module name shared by import views and layer edges.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct ModuleId(u32);

#[derive(Default)]
struct ModuleNames {
    ids: FxHashMap<std::rc::Rc<str>, ModuleId>,
    names: Vec<std::rc::Rc<str>>,
    images: Vec<Option<usize>>,
}

/// Interned persistent extension names for compact per-module entry tables (`Exts::module_entries`).
#[derive(Default)]
struct ExtNames {
    ids: FxHashMap<Box<str>, u16>,
    names: Vec<Box<str>>,
}

impl ExtNames {
    fn intern(&mut self, name: &str) -> u16 {
        if let Some(&id) = self.ids.get(name) {
            return id;
        }
        let id = u16::try_from(self.names.len()).expect("extension name id fits in u16");
        let owned: Box<str> = name.into();
        self.ids.insert(owned.clone(), id);
        self.names.push(owned);
        id
    }

    #[inline]
    fn get(&self, name: &str) -> Option<u16> {
        self.ids.get(name).copied()
    }

    #[inline]
    fn name(&self, id: u16) -> &str {
        &self.names[id as usize]
    }
}

/// Sorted `(ext_id, entries_array)` slice for one olean level of a build module.
type ModuleEntryPart = Box<[(u16, O)]>;

const IR_OWNER_MULTI_TAG: u32 = 1 << 31;

#[inline]
fn ir_name_key_str(name: &str) -> u128 {
    let hash = blake3::hash(name.as_bytes());
    u128::from_le_bytes(hash.as_bytes()[..16].try_into().expect("blake3 16-byte prefix"))
}

enum IrOwnerSlice<'a> {
    One([ModuleId; 1]),
    Many(&'a [ModuleId]),
}

impl IrOwnerSlice<'_> {
    #[inline]
    fn as_slice(&self) -> &[ModuleId] {
        match self {
            IrOwnerSlice::One(arr) => arr,
            IrOwnerSlice::Many(s) => s,
        }
    }
}

/// Compact map from 128-bit BLAKE3 hash of dotted IR declaration name to owning build module(s).
/// Frozen read-only in forked lanes so lanes neither CoW inherited zygote pages nor duplicate IR names.
#[derive(Default)]
struct IrOwners {
    zygote: FxHashMap<u128, u32>,
    own: FxHashMap<u128, u32>,
    zygote_multi: Vec<Vec<ModuleId>>,
    multi: Vec<Vec<ModuleId>>,
}

impl IrOwners {
    fn len(&self) -> usize { self.zygote.len() + self.own.len() }

    fn is_empty(&self) -> bool { self.zygote.is_empty() && self.own.is_empty() }

    fn layer_for_lane(&mut self) {
        assert!(self.zygote.is_empty() && self.zygote_multi.is_empty(), "a lane forked from a lane");
        self.zygote = std::mem::take(&mut self.own);
        self.zygote_multi = std::mem::take(&mut self.multi);
    }

    #[inline]
    fn decode(&self, v: u32) -> IrOwnerSlice<'_> {
        if v < IR_OWNER_MULTI_TAG {
            IrOwnerSlice::One([ModuleId(v)])
        } else {
            let idx = (v & !IR_OWNER_MULTI_TAG) as usize;
            let zlen = self.zygote_multi.len();
            if idx < zlen {
                IrOwnerSlice::Many(&self.zygote_multi[idx])
            } else {
                IrOwnerSlice::Many(&self.multi[idx - zlen])
            }
        }
    }

    #[inline]
    fn get(&self, key: u128) -> Option<IrOwnerSlice<'_>> {
        self.own.get(&key).or_else(|| self.zygote.get(&key)).map(|&v| self.decode(v))
    }

    fn insert(&mut self, name: &str, id: ModuleId) {
        let key = ir_name_key_str(name);
        let existing = self.own.get(&key).or_else(|| self.zygote.get(&key)).copied();
        match existing {
            None => {
                self.own.insert(key, id.0);
            }
            Some(v) if v == id.0 => {}
            Some(v) if v < IR_OWNER_MULTI_TAG => {
                let idx = self.zygote_multi.len() + self.multi.len();
                self.multi.push(vec![ModuleId(v), id]);
                self.own.insert(key, IR_OWNER_MULTI_TAG | u32::try_from(idx).expect("ir_owner multi index"));
            }
            Some(v) => {
                let idx = (v & !IR_OWNER_MULTI_TAG) as usize;
                let zlen = self.zygote_multi.len();
                if idx < zlen {
                    if !self.zygote_multi[idx].contains(&id) {
                        let mut cloned = self.zygote_multi[idx].clone();
                        cloned.push(id);
                        let new_idx = zlen + self.multi.len();
                        self.multi.push(cloned);
                        self.own.insert(key, IR_OWNER_MULTI_TAG | u32::try_from(new_idx).expect("ir_owner multi index"));
                    }
                } else {
                    let list = &mut self.multi[idx - zlen];
                    if !list.contains(&id) {
                        list.push(id);
                    }
                }
            }
        }
    }

    /// Remove `id` from all entries in the mutable (zygote/pre-fork) layer when a stand-in replaces a module.
    fn remove_module(&mut self, id: ModuleId) {
        assert!(self.zygote.is_empty(), "removing module IR owners in a forked lane");
        let multi = &mut self.multi;
        self.own.retain(|_, v| {
            if *v < IR_OWNER_MULTI_TAG {
                *v != id.0
            } else {
                let list = &mut multi[(*v & !IR_OWNER_MULTI_TAG) as usize];
                list.retain(|&m| m != id);
                !list.is_empty()
            }
        });
    }
}

/// Compact stored descriptor for an unmapped `Section::Entries` of a build module.
#[derive(Clone)]
pub struct PendingModuleEntries {
    pub path: std::path::PathBuf,
    pub offset: usize,
    pub len: usize,
    pub hash: [u8; 32],
    pub immutable: Option<bool>,
}

/// Unmapped `Section::ColdEntries` descriptor for a build module, mapped lazily on first cold extension access.
#[derive(Clone)]
pub struct PendingModuleColdEntries {
    pub path: std::path::PathBuf,
    pub offset: usize,
    pub len: usize,
    pub hash: [u8; 32],
    pub immutable: Option<bool>,
    pub exts: Option<Vec<String>>,
}

/// Extensions separated into `Section::ColdEntries` so hot meta/tactic reads do not fault
/// compiler LCNF or LSP/documentation pages.
pub(crate) fn is_cold_entry_ext(name: &str) -> bool {
    name.starts_with("Lean.Compiler.LCNF.")
        || name.contains(".Lean.Compiler.LCNF.")
        || matches!(
            name,
            "Lean.Compiler.inlineAttrs"
                | "Lean.declRangeExt"
                | "Lean.docStringExt"
                | "_private.Lean.DocString.Extension.0.Lean.moduleDocExt"
                | "Lean.versoDocStringExt"
                | "Lean.Meta.completionBlackListExt"
        )
}

/// Compact stored descriptor for an unmapped `Section::Ir` (without holding `decls` strings).
#[derive(Clone)]
struct StoredPendingIr {
    path: std::path::PathBuf,
    offset: usize,
    len: usize,
    hash: [u8; 32],
    immutable: Option<bool>,
    exts: Option<Box<[u16]>>,
}

#[inline]
fn lookup_entry_part(part: &[(u16, O)], id: u16) -> Option<O> {
    part.binary_search_by_key(&id, |&(k, _)| k).ok().map(|i| part[i].1)
}

fn compact_entries(ext_names: &mut ExtNames, raw: O) -> ModuleEntryPart {
    let raw = unsafe { Ref::from_raw(raw) };
    let n = raw.array_size();
    if n == 0 {
        return Box::new([]);
    }
    let mut entries: Vec<(u16, O)> = Vec::with_capacity(n);
    for j in 0..n {
        let pair = raw.array_get(j);
        let name = lean_rt::name::name_string(pair.field(0).raw());
        let ext_id = ext_names.intern(&name);
        entries.push((ext_id, pair.field(1).raw()));
    }
    // Stable sort + dedup keeps the first entry per extension name, matching `Images::index_entries`.
    entries.sort_by_key(|&(ext_id, _)| ext_id);
    entries.dedup_by_key(|&mut (ext_id, _)| ext_id);
    entries.into_boxed_slice()
}

/// Whether Lean `Name` object `o` equals dotted name `dotted`, with zero heap allocation.
fn lean_name_eq_dotted(mut o: Ref<'_>, dotted: &str) -> bool {
    if dotted.is_empty() {
        return o.is_scalar();
    }
    for part in dotted.rsplit('.') {
        if o.is_scalar() {
            return false;
        }
        match o.tag() {
            1 => {
                if o.field(1).bytes() != part.as_bytes() {
                    return false;
                }
                o = o.field(0);
            }
            2 => {
                let Ok(n) = part.parse::<usize>() else { return false };
                if o.field(1).index() != n {
                    return false;
                }
                o = o.field(0);
            }
            _ => return false,
        }
    }
    o.is_scalar()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum ImportSource {
    Image(usize, bool),
    /// A build module's exported entries (`Exts::module_entries`).
    Entries(ModuleId, bool),
}

#[derive(Default)]
struct ImportLayers {
    /// Import edges planned before the lanes fork; they remain shared and read-only in each lane.
    edges: FxHashMap<(usize, ImportSource), usize>,
    nodes: Vec<(usize, ImportSource)>,
    project: Vec<bool>,
    frozen: bool,
    /// Import views created by one lane after the fork.
    lane_edges: FxHashMap<(usize, ImportSource), usize>,
    lane_nodes: Vec<(usize, ImportSource)>,
    lane_project: Vec<bool>,
}

impl ImportLayers {
    fn freeze(&mut self) {
        assert!(self.lane_edges.is_empty() && self.lane_nodes.is_empty() && self.lane_project.is_empty());
        self.frozen = true;
    }

    fn extend(&mut self, parent: usize, source: ImportSource) -> usize {
        let edge = (parent, source);
        if !self.frozen {
            let next = self.nodes.len() + 1;
            let project = self.is_project(parent) || !matches!(source, ImportSource::Image(..));
            return *self.edges.entry(edge).or_insert_with(|| {
                self.nodes.push(edge);
                self.project.push(project);
                next
            });
        }
        if let Some(&layer) = self.edges.get(&edge).or_else(|| self.lane_edges.get(&edge)) { return layer; }
        let next = self.nodes.len() + self.lane_nodes.len() + 1;
        let project = self.is_project(parent) || !matches!(source, ImportSource::Image(..));
        self.lane_edges.insert(edge, next);
        self.lane_nodes.push(edge);
        self.lane_project.push(project);
        next
    }
    fn node(&self, layer: usize) -> &(usize, ImportSource) {
        if layer <= self.nodes.len() { &self.nodes[layer - 1] } else { &self.lane_nodes[layer - self.nodes.len() - 1] }
    }
    fn is_project(&self, layer: usize) -> bool {
        if layer == 0 { false }
        else if layer <= self.project.len() { self.project[layer - 1] }
        else { self.lane_project[layer - self.project.len() - 1] }
    }
}

pub(super) fn freeze_import_layers<C: Core>(rt: &mut Rt<H<C>>) {
    rt.host.exts.imports.freeze();
}

/// The accumulator of `ScopedEnvExtension.addImportedFn`, before `finalizeImport` runs. Keeping the raw
/// accumulator makes sharing valid even for extensions whose finalization changes the state.
struct ScopedImports {
    descr: O,
    template: O,
    insert: u32,
    /// By entry key.
    states: FxHashMap<usize, (O, O)>,
    finalized: FxHashMap<usize, O>,
    published_layer: Option<usize>,
    lifetime: lifetimes::ScopedPlan,
}

#[derive(Clone)]
struct CheckedEnvironment {
    object: State,
    scope: usize,
    exporting: bool,
}

struct RegistryArray {
    source: u32,
    input: O,
    output: O,
}

struct PersistentRegistry {
    input: State,
    extensions: FxHashMap<usize, O>,
}

/// An owned extension-state root. Persistent map branches retain the versions they share.
#[derive(PartialEq, Eq, Hash)]
pub(in crate::elab) struct State(pub(super) O);

impl std::borrow::Borrow<O> for State {
    fn borrow(&self) -> &O { &self.0 }
}

impl State {
    pub(super) fn ref_handle(&self) -> Ref<'_> { unsafe { Ref::from_raw(self.0) } }
    pub(super) fn retain(o: O) -> Self { inc(o); Self(o) }
    pub(super) fn reference_value(reference: O) -> Self { Self(unsafe { read_ref(reference, false) }) }
    /// Pass a retained object with the ownership declared by the interpreted function.
    pub(super) fn argument<C: Core>(&self, rt: &Rt<H<C>>, f: u32, index: usize) -> u64 {
        borrowed_argument(rt, f, index, self.0)
    }
    pub(super) fn into_object(self) -> O { let o = self.0; std::mem::forget(self); o }
    /// The root, owned.
    pub(super) fn into_obj(self) -> Obj { unsafe { Obj::from_raw(self.into_object()) } }
}

pub(super) fn borrowed_argument<C: Core>(rt: &Rt<H<C>>, f: u32, index: usize, o: O) -> u64 {
    let p = &rt.fns[f as usize].head.as_ref().expect("interpreted function signature").params[index];
    assert!(p.ty.is_obj(), "an object argument");
    if !p.borrow { inc(o); }
    o as u64
}

impl Clone for State {
    fn clone(&self) -> Self { inc(self.0); Self(self.0) }
}
impl Drop for State {
    fn drop(&mut self) { dec(self.0); }
}

/// Extension roots owned by the module environment. A realization retains the same
/// persistent map. Replacing one entry leaves the other roots and all older views shared.
type ExtensionStates = im::HashMap<usize, State, rustc_hash::FxBuildHasher>;

/// The record-log revisions an extension version's states hold the module's records through: `all` for each state
/// but those of `behind`, which hold them through an earlier revision of their own (a diagnostic's pinned module
/// states, which had not taken the records logged since they last caught up).
/// Every read of a version checks `earliest` (`sync_version`): it is kept, and a version without `behind` allocates
/// nothing.
#[derive(Clone)]
struct Marks {
    all: usize,
    /// The earliest revision any of the states holds the module's records through.
    earliest: usize,
    behind: Option<std::rc::Rc<FxHashMap<usize, usize>>>,
}

impl Marks {
    fn through(all: usize) -> Self { Self { all, earliest: all, behind: None } }
    /// `all`, but for the states of `behind`, each through its own revision before `all`.
    fn pinned(all: usize, behind: FxHashMap<usize, usize>) -> Self {
        let earliest = behind.values().copied().fold(all, usize::min);
        Self { all, earliest, behind: (!behind.is_empty()).then(|| std::rc::Rc::new(behind)) }
    }
    /// The revision extension `i`'s state holds the module's records through.
    fn of(&self, i: usize) -> usize { self.behind.as_ref().and_then(|b| b.get(&i).copied()).unwrap_or(self.all) }
    fn is_behind(&self, i: usize) -> bool { self.behind.as_ref().is_some_and(|b| b.contains_key(&i)) }
}

/// A version's marks, and the states it replaced, before it took the module's records through revision `through`.
struct VersionUndo {
    version: usize,
    marks: Marks,
    states: Vec<(usize, State)>,
    through: usize,
}

struct Version {
    index: usize,
    dead: std::rc::Rc<std::cell::RefCell<Vec<usize>>>,
    _scope: Option<realize::Root>,
}

unsafe fn drop_version(data: usize) {
    let version = unsafe { Box::from_raw(data as *mut Version) };
    if version.index > 0 && version.index & (1 << 63) == 0 {
        version.dead.borrow_mut().push(version.index);
    }
}

/// Rollback removes the live binding. Environments that contained it retain both
/// visibility forms until the last snapshot of the binding is released.
#[derive(Clone)]
struct Binding {
    module: Name,
    epoch: usize,
    /// A new branch can reuse an installation that already belongs to another branch.
    previous: Option<std::rc::Rc<Binding>>,
    /// Whether discarding the installation's last binding retracts the declaration.
    owns_installation: bool,
    retired: std::rc::Rc<std::cell::OnceCell<[Option<State>; 2]>>,
    /// The installation's position in the native constant index, when it has one: a branch that adds a constant of a
    /// name another branch's binding has makes an installation of its own, chained to that binding (`previous`).
    installation: Option<u32>,
}

type Bindings = im::HashMap<u32, Binding, rustc_hash::FxBuildHasher>;

impl Binding {
    fn new(module: Name, epoch: usize, installation: Option<u32>) -> Self {
        Self { module, epoch, previous: None, owns_installation: true, retired: Default::default(), installation }
    }

    /// A binding at `epoch` of `installation`, which replaces this binding's in the environments that see it.
    fn superseded(&self, epoch: usize, owns_installation: bool, installation: Option<u32>) -> Self {
        Self { epoch, previous: Some(std::rc::Rc::new(self.clone())), owns_installation, retired: Default::default(), installation, ..self.clone() }
    }

    /// The newest of this binding and those it supersedes that environments at `seen` see.
    fn seen_by<'a>(&'a self, epochs: &epochs::EpochTree, seen: usize) -> Option<&'a Self> {
        let mut binding = self;
        while !epochs.sees(seen, binding.epoch) {
            binding = binding.previous.as_deref()?;
        }
        Some(binding)
    }

    fn on_branch(&self, epoch: usize) -> Self {
        Self { epoch, previous: Some(std::rc::Rc::new(self.clone())), ..self.clone() }
    }

    fn before(&self, epoch: usize) -> Option<&Self> {
        let mut binding = self;
        while binding.epoch > epoch {
            binding = binding.previous.as_deref()?;
        }
        Some(binding)
    }
}

/// The current module's bindings, and the order Lean code made them in, so that finding the bindings an environment
/// does not see costs what was bound since an environment last saw all of them.
#[derive(Clone, Default)]
struct BoundConstants {
    map: Bindings,
    /// Each binding made, with the newest constants epoch at the time: nondecreasing, as bindings at an epoch are made
    /// once it exists.
    log: im::Vector<(usize, u32)>,
    /// An epoch whose environments see every binding of the map made before the log's length here.
    seen_by: (usize, usize),
    /// Recent answers of `Exts::hidden_from`: an epoch, the log's length then, and the bound names its environments do
    /// not see.
    hidden: Vec<(usize, usize, crate::meta::BranchView)>,
    /// The answer that hides nothing, shared.
    none_hidden: crate::meta::BranchView,
    /// The last answer, with its epoch and the log's length then.
    last_hidden: Option<(usize, usize, crate::meta::BranchView)>,
}

impl std::ops::Deref for BoundConstants {
    type Target = Bindings;
    fn deref(&self) -> &Bindings { &self.map }
}

impl BoundConstants {
    fn insert(&mut self, n: u32, binding: Binding, newest: usize) {
        self.log.push_back((newest, n));
        self.map.insert(n, binding);
    }

    fn remove(&mut self, n: u32) -> Option<Binding> {
        self.hidden.clear();
        self.last_hidden = None;
        self.map.remove(&n)
    }

    /// Drop the bindings of the modules `keep` refuses.
    fn retain_modules(&mut self, keep: impl Fn(Name) -> bool) {
        let gone: Vec<u32> = self.map.iter().filter(|(_, b)| !keep(b.module)).map(|(&n, _)| n).collect();
        for n in gone {
            self.remove(n);
        }
    }

    /// The bindings after epoch `epoch0` that environments at `seen` do not see, and whether every other binding is
    /// one they see.
    fn unseen(&self, epochs: &epochs::EpochTree, epoch0: usize, seen: usize) -> (Vec<u32>, bool) {
        // Bindings after `epoch0` were made after the log's entries at `epoch0` and before.
        let after = self.log.binary_search_by(|&(e, _)| if e <= epoch0 { std::cmp::Ordering::Less } else { std::cmp::Ordering::Greater })
            .unwrap_or_else(|i| i);
        let (by, made) = self.seen_by;
        let known = if epochs.sees(seen, by) { made } else { 0 };
        let mut from = after.max(known);
        if self.log.len() - from >= self.map.len() {
            from = 0;
        }
        // Bindings made between `known` and `from` are not checked: they are from `epoch0` or before.
        let mut all_seen = from == 0 || from == known;
        let mut unseen = Vec::new();
        let mut check = |n: u32, binding: &Binding| {
            if epochs.sees(seen, binding.epoch) { return; }
            if binding.epoch > epoch0 { unseen.push(n); } else { all_seen = false; }
        };
        if from == 0 {
            for (&n, binding) in self.map.iter() { check(n, binding); }
        } else {
            let mut checked = rustc_hash::FxHashSet::default();
            for &(_, n) in self.log.skip(from).iter() {
                if !checked.insert(n) { continue; }
                if let Some(binding) = self.map.get(&n) { check(n, binding); }
            }
        }
        (unseen, all_seen)
    }
}

/// `lookup_constant`'s answers for constants of imported modules (`Core::finds_imported`), by Lean name object,
/// the constants map's bindings and export level: Lean code looks the same constants up in the same environments again
/// and again in a declaration (the compiler's passes above all). Such an answer reads of the constants map only that
/// its bindings lack the name, and besides the engine's lookup state that `Core::find_revision` stamps and `added_at`
/// (whose bindings, outside the map's, hide a name from it); an entry made under another stamp is stale. An entry
/// retains its name, so that its address names it, the bindings and its answer.
struct FindMemo {
    slots: Box<[FindEntry]>,
    /// The slots filled since the last `clear`.
    filled: Vec<u32>,
    stamp: Option<FindStamp>,
    /// The number of stamps so far: the entries made under the current one have it.
    generation: u64,
}

struct FindStamp {
    found: crate::meta::Found,
    added_at: Bindings,
    revision: crate::meta::FindRevision,
}

#[derive(Clone)]
struct FindEntry {
    name: O,
    bindings: Option<Bindings>,
    public: bool,
    generation: u64,
    value: O,
    /// The objects Lean's lookups made of `value` (`Form`), null until made.
    forms: [O; 3],
}

/// The objects Lean's lookups give of a constant: `find?`'s `some info`, `findConstVal?`'s `some val` and
/// `findAsync?`'s `some async`. Lean objects are values, so one made for a memo entry serves its later lookups.
#[derive(Clone, Copy)]
enum Form { Info, Val, Async }

const FIND_MEMO_BITS: u32 = 12;
const NO_FIND: FindEntry = FindEntry { name: std::ptr::null_mut(), bindings: None, public: false, generation: 0,
    value: std::ptr::null_mut(), forms: [std::ptr::null_mut(); 3] };

impl Default for FindMemo {
    fn default() -> Self {
        Self { slots: vec![NO_FIND; 1 << FIND_MEMO_BITS].into_boxed_slice(), filled: Vec::new(), stamp: None, generation: 0 }
    }
}

impl FindMemo {
    fn slot(name: O) -> usize {
        (name as usize).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (usize::BITS - FIND_MEMO_BITS)
    }

    /// Whether the current stamp is the engine's lookup state, with bindings `added_at`.
    fn stamped(&self, found: &crate::meta::Found, revision: crate::meta::FindRevision, added_at: &Bindings) -> bool {
        self.stamp.as_ref().is_some_and(|s| std::rc::Rc::ptr_eq(&s.found, found) && s.revision == revision && s.added_at.ptr_eq(added_at))
    }

    /// The generation of the entries made under the stamp of another lookup state.
    fn restamp(&mut self, found: crate::meta::Found, revision: crate::meta::FindRevision, added_at: Bindings) -> u64 {
        self.generation += 1;
        self.stamp = Some(FindStamp { found, added_at, revision });
        self.generation
    }

    /// The slot of the entry of `name`, `bindings` and `public` made under `generation`.
    fn get(&self, name: O, bindings: &Bindings, public: bool, generation: u64) -> Option<usize> {
        let i = Self::slot(name);
        let e = &self.slots[i];
        (e.name == name && e.public == public && e.generation == generation && e.bindings.as_ref().is_some_and(|b| b.ptr_eq(bindings)))
            .then_some(i)
    }

    /// Enter `value`: the slot of its entry.
    fn insert(&mut self, name: O, bindings: &Bindings, public: bool, generation: u64, value: O) -> usize {
        for o in [name, value] { inc(o); }
        let i = Self::slot(name);
        let entry = FindEntry { name, bindings: Some(bindings.clone()), public, generation, value, forms: NO_FIND.forms };
        let old = std::mem::replace(&mut self.slots[i], entry);
        if old.name.is_null() { self.filled.push(i as u32); }
        Self::release(old);
        i
    }

    fn release(e: FindEntry) {
        if !e.name.is_null() {
            for o in [e.name, e.value] { dec(o); }
            for o in e.forms { if !o.is_null() { dec(o); } }
        }
    }

    fn clear(&mut self) {
        for i in std::mem::take(&mut self.filled) {
            Self::release(std::mem::replace(&mut self.slots[i as usize], NO_FIND));
        }
        self.stamp = None;
    }
}

impl Drop for FindMemo {
    fn drop(&mut self) { self.clear(); }
}

struct ExtraConst(O, std::rc::Rc<std::cell::RefCell<Vec<O>>>);

impl Drop for ExtraConst {
    fn drop(&mut self) {
        self.1.borrow_mut().push(self.0);
    }
}

type ExtraConsts = im::HashMap<u32, std::rc::Rc<ExtraConst>, rustc_hash::FxBuildHasher>;

struct Constants {
    bindings: Bindings,
    epoch_scope: usize,
    /// Unchecked `ConstantInfo`s inserted directly into this `SMap` (`SMap.insert` / `Kernel.Environment.add`,
    /// e.g. `lakeAdd` loading a cached `lakefile.olean`), kept lazily without materializing `map₁`.
    extra: Option<ExtraConsts>,
    /// `SMap.map₂`, once materialized, with the revision of the native constant index it was made at: the native
    /// elaborator adds constants an environment sees without a new epoch.
    materialized: std::cell::Cell<(usize, O)>,
    /// `SMap.map₁`, once materialized (`imported_constant_map`).
    imported: std::cell::Cell<O>,
    /// The private and public collections of `Environment.asyncConstsMap` these constants make, once materialized, with
    /// the revision of the native constant index each was made at.
    async_consts: [std::cell::Cell<(usize, O)>; 2],
    retired: std::rc::Rc<std::cell::RefCell<Vec<O>>>,
    /// The registry of the constants epochs of live constants objects (`Exts::live_epochs`), which counts this one.
    live: std::rc::Rc<std::cell::RefCell<FxHashMap<usize, usize>>>,
    _scope: Option<realize::Root>,
}

#[inline]
fn constants_ref(o: O) -> &'static Constants {
    unsafe { &*(external_data(o) as *const Constants) }
}

#[inline]
fn extra_constant(consts: O, n: Name) -> Option<O> {
    constants_ref(consts).extra.as_ref()?.get(&n.0).map(|e| e.0)
}

unsafe fn drop_constants(data: usize) {
    let constants = unsafe { Box::from_raw(data as *mut Constants) };
    {
        let mut live = constants.live.borrow_mut();
        let epoch = realize::epoch(constants.epoch_scope);
        let count = live.get_mut(&epoch).expect("a live constants epoch");
        *count -= 1;
        if *count == 0 { live.remove(&epoch); }
    }
    let [private, public] = &constants.async_consts;
    for map in [constants.materialized.get().1, constants.imported.get(), private.get().1, public.get().1] {
        if !map.is_null() { constants.retired.borrow_mut().push(map); }
    }
}

fn constants_object(exts: &Exts, epoch_scope: usize, bindings: &Bindings) -> O {
    constants_object_with_extra(exts, epoch_scope, bindings, None)
}

fn constants_object_with_extra(exts: &Exts, epoch_scope: usize, bindings: &Bindings, extra: Option<ExtraConsts>) -> O {
    let scope = epoch_scope >> 32;
    let constants = Constants { bindings: bindings.clone(), epoch_scope, extra, materialized: std::cell::Cell::new((0, std::ptr::null_mut())),
        imported: std::cell::Cell::new(std::ptr::null_mut()),
        async_consts: std::array::from_fn(|_| std::cell::Cell::new((0, std::ptr::null_mut()))),
        retired: exts.retired_objects.clone(), live: exts.live_epochs.clone(),
        _scope: (scope != 0).then(|| exts.realizations.root(scope)) };
    *exts.live_epochs.borrow_mut().entry(realize::epoch(epoch_scope)).or_insert(0) += 1;
    unsafe { alloc_external_owned(K_CONSTS, Box::into_raw(Box::new(constants)) as usize, drop_constants) }
}

fn constants_insert<C: Core>(rt: &mut Rt<H<C>>, consts: O, key: O, value: O) -> O {
    let n = native_name(&mut rt.host, key);
    let prev = constants_ref(consts);
    let mut extra = prev.extra.clone().unwrap_or_default();
    let retained = State::retain(value).into_object();
    extra.insert(n.0, std::rc::Rc::new(ExtraConst(retained, prev.retired.clone())));
    constants_object_with_extra(&rt.host.exts, prev.epoch_scope, &prev.bindings, Some(extra))
}

fn constants_data(o: O) -> usize {
    // A kernel environment Lean code made (`mkEmptyEnvironment`'s) holds Lean's own constant map, of no epoch or
    // realization scope: the first declaration the meta layer adds to it gives it its constants.
    if is_scalar(o) || unsafe { tag(o) != lean_rt::obj::EXTERNAL || lean_rt::obj::external_kind(o) != K_CONSTS } {
        return 0;
    }
    constants_ref(o).epoch_scope
}

/// Extension states: those of the environment (built once, shared), and the versions Lean code made by
/// modifying them in this declaration (persistent maps from extension index to state).
#[derive(Default)]
pub struct Exts {
    compiler_entries: compiler::Entries,
    persistent_registry: Option<PersistentRegistry>,
    pub base: ExtensionStates,
    realizations: realize::Scopes,
    /// The import roots running programs' `importModules` made (`import_modules`), which number the next one's name.
    import_roots: usize,
    /// The evaluations that installed declarations of an environment of their own (`load_reachable`), which number the
    /// next one's scope.
    eval_scopes: usize,
    /// The name each such evaluation ran under, by its function and its environment's own declarations (persistent, so
    /// their addresses are theirs): another evaluation of them reuses the scope its functions were installed under.
    eval_scoped: rustc_hash::FxHashMap<(u32, Vec<usize>), O>,
    /// The persistent IR declaration pointer last installed into `rt.fns[f]` by `Host::resolve` from an environment's
    /// `find_ir_decl` (not from an imported module image). When an LSP edit rolls back and recompiles an in-file
    /// declaration, its new IR pointer differs, so `load_reachable` scopes the updated IR instead of running stale IR.
    pub(super) resolved_ir: rustc_hash::FxHashMap<u32, usize>,
    /// Extension versions created by `lsp_snapshot_environment`: frozen per-command snapshots whose absent
    /// non-record-taking extensions read `import_state` instead of leaking later commands' live `base` states.
    frozen_lsp_versions: FxHashSet<usize>,
    version_scopes: Vec<usize>,
    /// The record-log revisions each version's states hold the module's records through (`sync_version`).
    version_records: Vec<Marks>,
    /// Each extension's `PersistentEnvExtension` and name when its states take the module's records (`decoded`), by
    /// extension index.
    record_takers: FxHashMap<usize, Option<(State, std::rc::Rc<str>)>>,
    dead_versions: std::rc::Rc<std::cell::RefCell<Vec<usize>>>,
    retired_objects: std::rc::Rc<std::cell::RefCell<Vec<O>>>,
    /// The imports of each module's environment, with its header.
    headers: FxHashMap<u32, Imported>,
    /// Immutable imported-module descriptors shared by headers with the same effective import flags.
    imported_modules: FxHashMap<(Name, u8), O>,
    /// The `ModuleData` of build modules, at the private level or the exported one.
    build_data: FxHashMap<(u32, bool), State>,
    /// The images found so far to declare an auxiliary declaration of the compiler (`extra_owner`), by the image's name.
    extra_owners: FxHashMap<NameKey, usize>,
    /// The images' IR regions by address (begin, end, image), for the image that holds a declaration (`extra_owner`).
    ir_regions: Vec<(usize, usize, usize)>,
    /// The build modules whose IR (`declMapExt` entries) declares each name, indexed by 128-bit hash of dotted name.
    ir_owners: IrOwners,
    /// On-demand cache of IR declarations requested by `build_ir_decl` (only decls actually queried by the interpreter).
    build_ir_cache: FxHashMap<NameKey, State>,
    /// Changes of `ir_owners` and of the modules' headers, which `lean_module_idx` answers from.
    owners_revision: usize,
    /// `lean_module_idx`'s answers by native name, with the module, view and owners revision they hold for.
    module_idx_memo: Option<ModuleIdxMemo>,
    /// The current view's IR extension states (`irBaseExts`), by module and extension index.
    ir_states: FxHashMap<(u32, usize), State>,
    /// The current module's sources of its IR extension states (`ir_sources`), with the owners revision they hold for.
    ir_sources: Option<std::rc::Rc<IrSources>>,
    server_states: FxHashMap<(Name, usize, OLeanLevel), State>,
    /// Immutable image entries by physical `ModuleData` root, shared between module views.
    server_images: FxHashMap<usize, FxHashMap<String, O>>,
    /// Each extension's immutable imported-entry table, in the importing module's header order.
    ordered_entries: FxHashMap<(u32, usize, EntrySource), OrderedEntries>,
    /// The header-sized table shared by extensions with no entries in any import.
    empty_import_entries: Option<State>,
    versions: Vec<ExtensionStates>,
    /// Slots whose last environment reference has been released.
    free_versions: Vec<usize>,
    /// Retired version slots share one empty trie.
    empty_version: ExtensionStates,
    checked_extensions: rustc_hash::FxHashSet<usize>,
    /// The versions that are views of the checked environment (`checked_environment`), each with the version it
    /// views.
    checked_views: FxHashMap<usize, usize>,
    /// The module's extension states at import, for checked views: extensions other than the checked ones keep them
    /// there.
    import_states: FxHashMap<usize, State>,
    /// Persistent extensions' imported states ([`import_built`]), shared by the current module's realization contexts
    /// that have the import view they were built in.
    import_built: Option<ImportBuilt>,
    /// Environment objects by module, of the current constants epoch.
    pub envs: FxHashMap<u32, State>,
    /// The latest owned diagnostic base in this module and its declaration-local identity.
    diagnostic_env: Option<DiagnosticEnvironment>,
    /// The current module's scope changes in order (`section`, `namespace`, `end`, `open`, `in`), and how many of
    /// them each scoped extension's state has had applied: a state takes them when it is read.
    scope_log: Shared<Vec<ScopeOp>>,
    scope_seen: Shared<FxHashMap<usize, usize>>,
    /// Each extension's state with the scope changes it lacked, as the last deferred diagnostic that pinned the
    /// extension took it (`caught_up_pins`), with what it was made from. A native backtracking point restores the
    /// module's states (`restore_checkpoint`), dropping the scope changes they took; the next diagnostic it pins from
    /// the same states takes the state from here.
    pinned_catch_ups: FxHashMap<usize, PinnedCatchUp>,
    /// What each version's states were before they took the module's records in place (`sync_version`), in the order
    /// they took them, for the records a native backtrack removes (`rewind_versions`), until the command settles them.
    version_undo: Vec<VersionUndo>,
    /// The constants epochs and their ancestry: an epoch for each time Lean code added constants. An environment
    /// object carries the epoch it was made at, and sees the constants added at that epoch and its ancestors (Lean's
    /// environments are values).
    epochs: epochs::EpochTree,
    /// The epoch of the environment in force in the native elaborator.
    current_epoch: usize,
    /// Published native declarations already visible to frames of the current forwarded command.
    forwarded_prefix: Option<usize>,
    /// The explicit extension states of the current forwarded command's Lean environment.
    forwarded_exts: Option<State>,
    /// The epoch at which Lean code, or a command it elaborated natively, added each constant.
    added_at: BoundConstants,
    /// The highest constants epoch the environments of the Lean frames that finished during the running native call
    /// ended at (`Out.env`): what Lean code the native elaborator ran for its Lean caller added and kept. Each
    /// native callback and each Lean command counts afresh, and restoring an extension view brings back the view's.
    pub frames_epoch: usize,
    /// `ConstantInfo`s by constant name, each with the version of the constant it encodes: a later declaration of
    /// the name (a recursive function's definition after its provisional axiom) is encoded anew.
    pub consts: FxHashMap<u32, (ConstVersion, O)>,
    /// The last view `hidden_constants` gave: of which hidden constants, with how many realizations then.
    realized_view: Option<(crate::meta::BranchView, (usize, usize, usize, u64, usize), crate::meta::BranchView)>,
    /// `lookup_constant`'s answers for constants of imported modules in the current declaration.
    find_memo: FindMemo,
    /// Constant versions in the native environment, separately for original and axiom export forms.
    imported_consts: FxHashMap<(usize, bool), O>,
    /// A rejected declaration's preliminary elaboration info, keyed by its installation.
    preliminary_consts: FxHashMap<usize, (State, Exported)>,
    /// The axiom forms the public environment has of constants without an exposed value, by constant name.
    public_axioms: FxHashMap<u32, O>,
    module_indices: FxHashMap<String, usize>,
    module_names: ModuleNames,
    imports: ImportLayers,
    import_plan: lifetimes::ImportPlan,
    pub(super) imported_paths: Option<super::simp::trie::ImportedPaths>,
    dependency_layer: usize,
    layers_ready: bool,
    /// A saved imported environment retains its main module's identity after removing its local data.
    main_module: Option<ModuleId>,
    /// The visible modules in the order of the current module's imports (Lean's `header.moduleNames`), with whether
    /// each one's private part is visible.
    order: crate::shared::Shared<Vec<(ModuleId, bool)>>,
    /// The layers of the scoped extensions, which fold every module's entries in that order (the build's modules
    /// among the dependencies): of the dependencies' entries alone, and with the build's modules' exported entries.
    scoped_dependency_layer: usize,
    scoped_entries_layer: usize,
    scoped_imports: FxHashMap<usize, ScopedImports>,
    scoped_descrs: Option<FxHashMap<usize, O>>,
    dependency_states: FxHashMap<(usize, usize), O>,
    /// Per-lane overlays for import caches after `fork()` so lanes never CoW zygote tables.
    lane_mode: bool,
    lane_ignore_zygote_deps: bool,
    lane_invalidated_deps: rustc_hash::FxHashSet<usize>,
    lane_dependency_states: FxHashMap<(usize, usize), State>,
    lane_scoped_states: FxHashMap<(usize, usize), (State, State)>,
    lane_scoped_finalized: FxHashMap<(usize, usize), State>,
    lane_published_layer: FxHashMap<usize, usize>,
    lane_entry_keys: FxHashMap<usize, lifetimes::LayerKeys>,
    lane_entry_key_ids: FxHashMap<(usize, usize, usize), usize>,
    lane_entry_sources: Vec<(usize, O, usize)>,
    lane_project_entry_keys: rustc_hash::FxHashSet<usize>,
    /// Arbitrary import folds can depend on module indices and the importing environment.
    imported_states: FxHashMap<(u32, usize), State>,
    /// The current module's constants at an epoch as a `PersistentHashMap` (`SMap.map₂`), for the last epoch and native
    /// index revision asked.
    module_constant_map: Option<(u32, usize, usize, State)>,
    /// The imported constants of the last module asked as a `Std.HashMap` (`SMap.map₁`).
    imported_constant_map: Option<(u32, State)>,
    /// `Environment.const2ModIdx` of a module's imports, materialized (`imported_const2modidx`).
    imported_const2modidx: Option<(u32, State)>,
    /// The views of `Environment.asyncConstsMap`'s collections Lean code can reach (`async_consts`).
    async_views: Vec<State>,
    /// The private and public collection of `asyncConstsMap` materialized last.
    async_cache: [Option<async_consts::Cached>; 2],
    /// The entry key of each extension's state after an import layer (`scoped_state`), and the entry keys by
    /// extension, parent key and entry array. The arrays are retained by the image or entry caches.
    entry_keys: FxHashMap<usize, lifetimes::LayerKeys>,
    entry_key_ids: FxHashMap<(usize, usize, usize), usize>,
    /// Each entry key's parent, immutable entry array and non-empty source depth.
    entry_sources: Vec<(usize, O, usize)>,
    /// Entry chains containing build-module entries; dependency chains stay shared across module views.
    project_entry_keys: rustc_hash::FxHashSet<usize>,
    class_extension: Option<O>,
    image_entry_tables: FxHashMap<String, ImageEntryTable>,
    /// The `ModuleData` objects Lean code gets for artifact images ([`artifact_module_data`]): each view's image, level
    /// and fields made so far, and the object of each image and level.
    module_data_views: Vec<ModuleDataView>,
    module_data_objects: FxHashMap<(usize, bool), O>,
    /// Lazy value roots made and read ([`super::lazy_value`]).
    pub(super) lazy_values: super::lazy_value::LazyValues,
    /// The simp theorem tries' lazy root subtrees (`K_LAZY_TRIE`).
    pub(in crate::elab::lean_meta) lazy_tries: super::simp::trie::lazy::LazyTries,
    /// The extensions in `base` that are not persistent (their state is their initial state).
    pub initial: Shared<rustc_hash::FxHashSet<usize>>,
    /// Extension states adjusted for the replay declaration's visibility, rebuilt between declarations.
    replay_local: Shared<rustc_hash::FxHashSet<usize>>,
    /// Instructions spent building extension states in this declaration (excluded from its count).
    pub excluded: u64,
    record_module: Option<(Name, String)>,
    /// The modules (image indices) whose entries Lean code sees, each with whether it sees the private ones (its
    /// `.olean.private` part) rather than the exported ones (its `.olean`); all when the declarations do not see their
    /// modules' environments.
    pub visible: Option<crate::shared::Shared<FxHashMap<usize, bool>>>,
    /// Why the current module's view is incomplete (a module outside the meta layer's imports, in a run that is no
    /// file build): Lean code does not run in it.
    pub module_error: Option<String>,
    /// The modules of the current view outside the images (a file build's own), each with whether the view sees
    /// its private part, in import order, the current one last: their simp and `grind` entries come from records.
    project: crate::shared::Shared<Vec<(ModuleId, bool)>>,
    /// The extensions without records whose states commands of the current module changed: the state in `base` is
    /// the module's, whose entries the module exports at its end.
    carried: Shared<rustc_hash::FxHashSet<usize>>,
    /// The commands Lean code elaborated natively in the running Lean commands, innermost last: the constants epoch
    /// each made and the module's extension states before it, which Lean code that goes back to an earlier
    /// environment goes back to.
    forwarded: Vec<Forwarded>,
    /// Interned extension names used as keys in `module_entries`.
    ext_names: ExtNames,
    /// The entries a build module exports at each olean level, or the entries of a stand-in's olean parts.
    module_entries: crate::shared::LaneMap<ModuleId, [ModuleEntryPart; 3]>,
    /// Unmapped `Section::Entries` descriptors for installed build modules, read-only in forked lanes.
    pending_module_entries: crate::shared::LaneMap<ModuleId, PendingModuleEntries>,
    /// Cold compiler/LSP entries a build module exports at each olean level (`Section::ColdEntries`).
    module_cold_entries: crate::shared::LaneMap<ModuleId, [ModuleEntryPart; 3]>,
    /// Unmapped `Section::ColdEntries` descriptors for installed build modules, read-only in forked lanes.
    pending_module_cold_entries: crate::shared::LaneMap<ModuleId, StoredPendingIr>,
    /// The entries each build module's `.ir` holds, compacted by interned extension id; frozen read-only in forked lanes.
    module_ir_entries: crate::shared::LaneMap<ModuleId, ModuleEntryPart>,
    /// Unmapped `Section::Ir` descriptors for installed build modules, read-only in forked lanes.
    pending_module_ir: crate::shared::LaneMap<ModuleId, StoredPendingIr>,
    /// Unmapped build modules whose artifact did not record `ir_decls` (legacy fallback scan set).
    pending_module_ir_unknown: rustc_hash::FxHashSet<ModuleId>,
    /// Legacy unknown modules already mapped in this lane (avoids mutating `pending_module_ir_unknown` after fork).
    resolved_ir_unknown: rustc_hash::FxHashSet<ModuleId>,
    /// The content hash of each build module's entries (its artifact's section), which its precompiled library is kept
    /// by.
    module_entries_content: crate::shared::LaneMap<ModuleId, [u8; 32]>,
    /// The import layer of the dependencies and the current module's imports among the build's modules, for
    /// extensions without records.
    entries_layer: usize,
    /// The extensions whose module states take the current module's records (`LeapMeta.decodedExtensions`), on first
    /// use.
    decoded: Option<rustc_hash::FxHashSet<String>>,
    /// The `RecordEntry`s (`LeapMeta`'s) of the logged records, by record id (`Logged::id`), until their module ends.
    record_entries: FxHashMap<u64, O>,
    /// Sorted attribute registries, retained until their source reference changes.
    registries: FxHashMap<u32, RegistryArray>,
    /// The cached states of those extensions (by index), with their `PersistentEnvExtension` and the revision of the
    /// current module's latest record they hold (they hold every record of its log logged by then): a record Lean code
    /// drops before it leaves the position of those after it to them.
    pub applied: Shared<realize::Retained<(O, usize)>>,
    /// The Lean names `contains` found in this declaration and module (a constant found stays found until either
    /// changes).
    pub found: Found,
    /// The last environment whose shape was checked, owned until the declaration ends.
    checked_env: Option<CheckedEnvironment>,
    /// The environment layers of native work Lean code entered that took records Lean code can still drop, each
    /// with the constants epoch of the Lean environment it is in (`bind_record_layer`).
    record_layers: Shared<Vec<BoundRecordLayer>>,
    /// The last layer made, and the last one whose records are the module's (`settle_record_layers`).
    last_record_layer: RecordLayer,
    settled_record_layer: RecordLayer,
    /// For each extension taking the module's records (`applied`), its state before it took up the first record of
    /// a layer not yet settled, with the revision of the latest of the module's records and how many scope changes it
    /// had taken up then (`catch_up`): what it goes back to when Lean code drops such a layer.
    layered_bases: Shared<FxHashMap<usize, (State, usize, usize)>>,
    /// The records that left the module's log (Lean code going back to an earlier environment, a native rollback)
    /// while an environment that saw them can live on (`retire_records`), in the order they left.
    retired: Vec<Retired>,
    /// Changes of `retired`, which the views made from it follow.
    retired_revision: usize,
    /// Extension states with the retired records an epoch sees (`retired_view`), by extension index and epoch: the
    /// module state they were made from (held, so that it is the same state while the entry lasts), the `retired`
    /// revision, and the state.
    retired_views: FxHashMap<(usize, usize), (State, usize, State)>,
    /// The constants of discarded native branches (an `example`'s) by name, each with the branch's constants epoch and
    /// its private and public forms: the environments that saw the branch keep them (`retire_discarded`).
    discarded: FxHashMap<u32, Vec<(usize, [Option<State>; 2])>>,
    /// How many live constants objects are at each epoch: the environments that can still read retired records and
    /// discarded constants.
    live_epochs: std::rc::Rc<std::cell::RefCell<FxHashMap<usize, usize>>>,
}

impl Exts {
    fn intern_module(&mut self, name: &str) -> ModuleId {
        if let Some(&id) = self.module_names.ids.get(name) { return id; }
        let id = ModuleId(u32::try_from(self.module_names.names.len()).expect("module name index"));
        let name: std::rc::Rc<str> = name.into();
        self.module_names.names.push(name.clone());
        self.module_names.images.push(self.module_indices.get(name.as_ref()).copied());
        self.module_names.ids.insert(name, id);
        id
    }

    fn module_name(&self, id: ModuleId) -> std::rc::Rc<str> { self.module_names.names[id.0 as usize].clone() }

    pub fn layer_for_lane(&mut self) {
        self.lane_mode = true;
        self.ir_owners.layer_for_lane();
        self.module_entries.layer_for_lane();
        self.pending_module_entries.layer_for_lane();
        self.module_cold_entries.layer_for_lane();
        self.pending_module_cold_entries.layer_for_lane();
        self.module_entries_content.layer_for_lane();
        self.module_ir_entries.layer_for_lane();
        self.pending_module_ir.layer_for_lane();
        self.realizations.objects_mut().layer_for_lane();
    }

    fn has_unresolved_ir_unknown(&self) -> bool {
        !self.pending_module_ir_unknown.is_empty()
            && self.pending_module_ir_unknown.iter().any(|id| !self.resolved_ir_unknown.contains(id))
    }

    pub(super) fn memory_counts(&self) -> serde_json::Value {
        serde_json::json!({"baseStates": self.base.len(), "versions": self.versions.len(), "freeVersions": self.free_versions.len(),
            "environments": self.envs.len(), "constants": self.consts.len(), "importedConstants": self.imported_consts.len(),
            "realizationContexts": self.realizations.retained_contexts(),
            "dependencyStates": self.dependency_states.len(), "importedStates": self.imported_states.len(),
            "scopedStates": self.scoped_imports.values().map(|i| i.states.len()).sum::<usize>(),
            "scopedFinalized": self.scoped_imports.values().map(|i| i.finalized.len()).sum::<usize>(),
            "orderedEntries": self.ordered_entries.len(), "irStates": self.ir_states.len(),
            "entrySources": self.entry_sources.len(),
            "buildIRModules": self.module_ir_entries.len(), "buildIRDecls": self.build_ir_cache.len(),
            "irOwners": self.ir_owners.len(), "buildData": self.build_data.len(),
            "lazySimpTries": self.lazy_tries.counts().0, "lazySimpTriesBuilt": self.lazy_tries.counts().1})
    }
    /// Retain the immutable dependency folds, and the project folds the build plans a later reader for
    /// (`advance_import_plan` releases them). Live environments own any other project states they still need;
    /// another import view can replay its project entries over the dependency prefix.
    fn dependency_state_get(&self, key: (usize, usize)) -> Option<O> {
        if self.lane_mode {
            if let Some(v) = self.lane_dependency_states.get(&key) {
                return Some(v.0);
            }
            if self.lane_ignore_zygote_deps || self.lane_invalidated_deps.contains(&key.1) {
                return None;
            }
        }
        self.dependency_states.get(&key).copied()
    }

    fn dependency_state_insert(&mut self, key: (usize, usize), value: O) {
        if self.lane_mode {
            self.lane_dependency_states.insert(key, State(value));
        } else {
            if let Some(old) = self.dependency_states.insert(key, value) { dec(old); }
        }
    }

    pub(super) fn entry_source(&self, key: usize) -> (usize, O, usize) {
        let base = self.entry_sources.len();
        if key <= base {
            self.entry_sources[key - 1]
        } else {
            self.lane_entry_sources[key - base - 1]
        }
    }

    pub(super) fn is_project_entry_key(&self, key: usize) -> bool {
        self.project_entry_keys.contains(&key)
            || (!self.lane_project_entry_keys.is_empty() && self.lane_project_entry_keys.contains(&key))
    }

    fn forget_project_imports(&mut self) {
        if self.lane_mode {
            let imports = &self.imports;
            let import_plan = &self.import_plan;
            self.lane_dependency_states.retain(|&(layer, _), _| {
                !imports.is_project(layer) || import_plan.last_reader(layer).is_some()
            });
            let project_keys = &self.project_entry_keys;
            let lane_project_keys = &self.lane_project_entry_keys;
            self.lane_scoped_states.retain(|&(_, key), _| {
                !project_keys.contains(&key) && !lane_project_keys.contains(&key)
            });
            self.lane_scoped_finalized.retain(|&(_, key), _| {
                !project_keys.contains(&key) && !lane_project_keys.contains(&key)
            });
            return;
        }
        self.dependency_states.retain(|&(layer, _), state| {
            if !self.imports.is_project(layer) || self.import_plan.last_reader(layer).is_some() { return true; }
            dec(*state);
            false
        });
        for imports in self.scoped_imports.values_mut() {
            let lifetime = &imports.lifetime;
            imports.states.retain(|key, (state, scoped)| {
                if !self.project_entry_keys.contains(key) || lifetime.planned_key(*key) { return true; }
                dec(*state);
                dec(*scoped);
                false
            });
            imports.finalized.retain(|key, state| {
                if !self.project_entry_keys.contains(key) || lifetime.planned_view(*key) { return true; }
                dec(*state);
                false
            });
        }
    }

    fn cached_entry_key(&self, extension: usize, layer: usize) -> Option<usize> {
        if self.lane_mode
            && let Some(key) = self.lane_entry_keys.get(&extension).and_then(|keys| keys.get(layer))
        {
            return Some(key);
        }
        self.entry_keys.get(&extension)?.get(layer)
    }

    fn cache_entry_key(&mut self, extension: usize, layer: usize, key: usize) {
        if self.lane_mode {
            self.lane_entry_keys.entry(extension).or_default().insert(layer, key);
        } else {
            self.entry_keys.entry(extension).or_default().insert(layer, key);
        }
    }

    fn persistent_descriptor(&mut self, input: O, index: usize) -> Option<O> {
        if self.persistent_registry.as_ref().is_none_or(|r| r.input.0 != input) {
            let mut extensions = FxHashMap::default();
            for k in 0..unsafe { array_size(input) } {
                let p = unsafe { array_get(input, k) };
                extensions.entry(ext_idx(unsafe { ctor_get(p, 0) })).or_insert(p);
            }
            // Retaining the source makes any registry mutation copy its array before changing entries.
            self.persistent_registry = Some(PersistentRegistry { input: State::retain(input), extensions });
        }
        self.persistent_registry.as_ref().expect("persistent extension registry").extensions.get(&index).copied()
    }

    fn version_object(&self, index: usize) -> O {
        let scope = if index & (1 << 63) != 0 { index & !(1 << 63) }
            else if index != 0 { self.version_scopes[index - 1] } else { 0 };
        let payload = Box::into_raw(Box::new(Version { index, dead: self.dead_versions.clone(),
            _scope: (scope != 0).then(|| self.realizations.root(scope)) }));
        unsafe { alloc_external_owned(K_EXTS, payload as usize, drop_version) }
    }

    fn push_version(&mut self, states: ExtensionStates, scope: usize) -> O {
        // The states come from versions read (`sync_version`) or from the module's: they hold its records so far.
        self.push_marked_version(states, scope, Marks::through(super::record_revision()))
    }

    /// A version of `states`, which hold the module's records through `records`.
    fn push_marked_version(&mut self, states: ExtensionStates, scope: usize, records: Marks) -> O {
        let collect = self.dead_versions.borrow().len() >= 64;
        if collect { self.collect_versions(); }
        let index = if let Some(index) = self.free_versions.pop() {
            self.versions[index - 1] = states;
            self.version_scopes[index - 1] = scope;
            self.version_records[index - 1] = records;
            index
        } else {
            self.versions.push(states);
            self.version_scopes.push(scope);
            self.version_records.push(records);
            self.versions.len()
        };
        self.version_object(index)
    }

    /// Release state maps after the last environment referencing them dies, including nested environments.
    fn collect_versions(&mut self) {
        loop {
            let dead = std::mem::take(&mut *self.dead_versions.borrow_mut());
            if dead.is_empty() { break; }
            for version in dead {
                self.versions[version - 1] = self.empty_version.clone();
                self.checked_views.remove(&version);
                self.frozen_lsp_versions.remove(&version);
                self.version_undo.retain(|u| u.version != version);
                self.free_versions.push(version);
            }
        }
    }

    pub fn forget_terms(&mut self) {
        self.retired_views.clear();
        if let Some(env) = &mut self.diagnostic_env {
            env.input = None;
            env.extensions = None;
        }
        self.pinned_catch_ups.clear();
        self.checked_env = None;
        self.find_memo.clear();
        for (_, (_, o)) in self.consts.drain() { dec(o); }
        // A view only the table holds is out of Lean code's reach.
        self.async_views.retain(|v| unsafe { ref_count(v.0) } > 1);
        loop {
            self.collect_versions();
            let collected = self.realizations.collect();
            let retired = std::mem::take(&mut *self.retired_objects.borrow_mut());
            if retired.is_empty() && !collected { break; }
            for o in retired { dec(o); }
        }
    }

    /// File commands keep their extension states and release their term-conversion roots.
    pub fn forget_file_terms(&mut self) {
        self.realizations.end_declaration();
        self.forget_terms();
    }

    pub fn end_declaration(&mut self) {
        self.forget_terms();
        self.realizations.end_declaration();
        self.collect_versions();
        for i in self.replay_local.drain() {
            self.base.remove(&i);
        }
        // A non-persistent extension's state (often a cache updated in place) starts afresh in each environment
        // stock Lean elaborates in, so each declaration gets its initial state again, unless a command of the
        // module made it (the module's environment keeps it).
        for i in self.initial.drain() {
            if self.carried.contains(&i) {
                continue;
            }
            self.base.remove(&i);
        }
    }
}

pub(super) fn mk(tag: u8, fields: &[O], scalars: usize) -> O {
    unsafe {
        let o = alloc_ctor(tag, fields.len(), scalars);
        for (i, f) in fields.iter().enumerate() {
            ctor_set(o, i, *f);
        }
        o
    }
}
fn opaque(what: usize) -> O {
    let o = unsafe { alloc_external(K_OPAQUE, what) };
    mark_persistent(o);
    o
}

/// Freeze the current module's `Environment` for an LSP command snapshot so later commands'
/// mutations to `PersistentEnvExtension`s (`userRpcProcedures`, `moduleRegistry`, `panelWidgetsExt`,
/// etc.) never leak backwards into earlier snapshots.
pub fn lsp_snapshot_environment<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<State> {
    let base = environment(rt, module)?;
    let pinned = PinnedStates {
        states: rt.host.exts.base.clone(),
        applied: rt.host.exts.applied.clone(),
        scope_log: rt.host.exts.scope_log.len(),
        scope_seen: rt.host.exts.scope_seen.clone(),
    };
    let (caught_up, marks) = caught_up_pins(rt, &pinned)?;
    let extensions = rt.host.exts.push_marked_version(caught_up, 0, marks);
    let v = exts_version(extensions)?;
    sync_version(rt, v)?;
    rt.host.exts.version_records[v - 1] = Marks::through(usize::MAX);
    rt.host.exts.frozen_lsp_versions.insert(v);
    let frozen = with_env_kernel(&mut rt.host.exts, rt.tasks.owner_id(), base.0, |kernel| {
        replace_field(kernel, 3, extensions)
    });
    Ok(State(frozen))
}

/// The environment of module `module`, retained independently of the current epoch's lookup cache.
pub fn environment<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<State> {
    sync_forwarded_declarations(rt);
    if let Some(o) = rt.host.exts.envs.get(&module.0) {
        return Ok(o.clone());
    }
    if let Some(mut env) = realize::active_environment(rt, module) {
        if let Some(states) = rt.host.exts.forwarded_exts.clone() && env_exts(env.0)? != states.0 {
            env = State(with_env_kernel(&mut rt.host.exts, rt.tasks.owner_id(), env.0, |kernel| replace_field(kernel, 3, states.into_object())));
        }
        rt.host.exts.envs.insert(module.0, env.clone());
        return Ok(env);
    }
    // A frame entered for the Lean code the native elaborator runs for shares that code's constants.
    let consts = match rt.host.core_state.get().map(|state| env_constants(unsafe { ctor_get(*cell_val(state), 0) })) {
        Some(own) if constants_data(own) == rt.host.exts.current_epoch => { inc(own); own }
        _ => constants_object(&rt.host.exts, rt.host.exts.current_epoch, &rt.host.exts.added_at),
    };
    let exts = rt.host.exts.forwarded_exts.as_ref().map_or_else(
        || rt.host.exts.version_object(0), |states| states.clone().into_object());
    let header = header(rt, module)?.into_object();
    let env = State(new_environment(rt, consts, exts, header)?);
    let is_module = unsafe { *ctor_scalar(header, 7, 4) != 0 };
    let initial = at_import_level(rt, module, is_module, env)?;
    rt.host.exts.envs.insert(module.0, initial.clone());
    let env = realize::initialize(rt, module, initial.0)?;
    let env = State(env);
    rt.host.exts.envs.insert(module.0, env.clone());
    Ok(env)
}

/// The module's changed extension roots and the two version overlays visible at a proof signature.
/// Records and scope operations are installed before this packet, so a carried state replaces their replayed value.
pub(super) struct BranchExtensionStates {
    local_decls: lean_rt::interp::LocalDecls,
    graph: super::proof_graph::BranchLeanGraph,
    base: Vec<(usize, usize)>,
    current: Vec<(usize, usize)>,
    checked: Vec<(usize, usize)>,
    checked_is_current: bool,
    checked_constants: usize,
    scope_len: usize,
}

/// Number of module bindings visible to a checked kernel environment. Imported constants are shared by both runtimes.
fn checked_constants_count(exts: &Exts, kernel: O) -> Result<usize, String> {
    let consts = unsafe { ctor_get(kernel, 0) };
    if is_scalar(consts) || unsafe { tag(consts) != EXTERNAL || external_kind(consts) != K_CONSTS } {
        return Err("a proof's checked constants are not an engine environment".into());
    }
    let data = unsafe { &*(external_data(consts) as *const Constants) };
    let seen = realize::epoch(data.epoch_scope);
    Ok(data.bindings.values().filter(|binding| binding.seen_by(&exts.epochs, seen).is_some()).count())
}

pub(super) fn with_proof_objects<C: Core, T>(rt: &mut Rt<H<C>>,
    f: impl FnOnce(&mut Rt<H<C>>, &mut super::handles::Objects) -> T) -> T {
    let mut objects = std::mem::take(rt.host.exts.realizations.objects_mut());
    let result = f(rt, &mut objects);
    *rt.host.exts.realizations.objects_mut() = objects;
    result
}

impl BranchExtensionStates {
    pub(super) fn capture<C: Core>(rt: &mut Rt<H<C>>) -> Result<Self, String> {
        let tr = |Trap(message)| message;
        let module = rt.elab().module;
        let env = environment(rt, module).map_err(tr)?;
        let current = exts_version(env_exts(env.0).map_err(tr)?).map_err(tr)?;
        if current & realize::FROZEN != 0 || rt.host.exts.realizations.active() != 0 {
            return Err("a proof signature is in a realization context".into());
        }
        let checked_task = unsafe { ctor_get(env.0, 2) };
        let checked_kernel = unsafe { task_result(checked_task) };
        if checked_kernel.is_null() {
            return Err("a proof signature has a pending checked environment".into());
        }
        let checked_constants = checked_constants_count(&rt.host.exts, checked_kernel)?;
        let checked_version = exts_version(unsafe { ctor_get(checked_kernel, 3) }).map_err(tr)?;
        if checked_version & realize::FROZEN != 0 {
            return Err("a proof's checked environment is in a realization context".into());
        }
        if rt.host.exts.checked_views.contains_key(&checked_version) {
            return Err("a proof's checked environment is a diagnostic view".into());
        }
        sync_version(rt, current).map_err(tr)?;
        sync_version(rt, checked_version).map_err(tr)?;
        let carried: Vec<usize> = rt.host.exts.carried.iter().copied().collect();
        for &i in &carried {
            let Some(s) = rt.host.exts.base.get(&i).map(|s| s.0) else { continue };
            let s = if pending_records(rt, i) { catch_up(rt, i, s).map_err(tr)? } else { s };
            scope_catch_up(rt, i, s).map_err(tr)?;
        }
        let mut roots = Vec::new();
        let mut indices = FxHashMap::default();
        let mut add = |o: O| *indices.entry(o as usize).or_insert_with(|| {
            let index = roots.len();
            roots.push(o);
            index
        });
        let mut base = Vec::new();
        for i in carried {
            if let Some(s) = rt.host.exts.base.get(&i) { base.push((i, add(s.0))); }
        }
        let mut current_states = Vec::new();
        for (i, s) in realize::version_states(rt, current) { current_states.push((i, add(s.0))); }
        let checked_is_current = checked_version == current;
        let mut checked_states = Vec::new();
        if !checked_is_current {
            for (i, s) in realize::version_states(rt, checked_version) { checked_states.push((i, add(s.0))); }
        }
        let local_decls = rt.local_decls();
        let refused = local_decls.refused().iter().map(|&(id, _)| id).collect();
        let roots: Vec<_> = roots.iter().map(|&o| super::boundary::lent(o)).collect();
        let graph = super::proof_graph::BranchLeanGraph::capture(rt, &roots, &refused)?;
        Ok(Self { local_decls, graph, base, current: current_states, checked: checked_states,
            checked_is_current, checked_constants,
            scope_len: rt.host.exts.scope_log.len() })
    }

    /// Install after the record and scope packets, including the checked environment the proof sees.
    pub(super) fn install<C: Core>(self, rt: &mut Rt<H<C>>) -> Result<(), String> {
        if !rt.host.exts.carried.is_empty() || rt.host.exts.forwarded_exts.is_some() {
            return Err("proof runtime has a preceding module extension view".into());
        }
        if rt.host.exts.scope_log.len() != self.scope_len {
            return Err("proof scope operations differ at extension install".into());
        }
        let function_ids = rt.install_local_decls(&self.local_decls);
        let values = self.graph.replay(rt, &function_ids);
        let state = |index: usize| State::retain(values[index].borrow().raw());
        let revision = super::record_revision();
        for (i, index) in self.base {
            rt.host.exts.base.insert(i, state(index));
            rt.host.exts.carried.insert(i);
            rt.host.exts.scope_seen.insert(i, self.scope_len);
            if let Some((p, _)) = record_taker(rt, i).map_err(|Trap(message)| message)? {
                inc(p);
                if let Some((old, _)) = rt.host.exts.applied.insert(i, (p, revision)) { dec(old); }
            }
        }
        rt.host.exts.forwarded_exts = None;
        if !self.current.is_empty() {
            let states = self.current.into_iter().map(|(i, index)| (i, state(index))).collect();
            rt.host.exts.forwarded_exts = Some(State(rt.host.exts.push_version(states, 0)));
        }
        let checked = if self.checked_is_current { None } else {
            let states = self.checked.into_iter().map(|(i, index)| (i, state(index))).collect();
            Some(State(rt.host.exts.push_version(states, 0)))
        };
        rt.host.exts.envs.clear();
        let module = rt.elab().module;
        let env = environment(rt, module).map_err(|Trap(message)| message)?;
        let task = unsafe { ctor_get(env.0, 2) };
        let kernel = unsafe { task_result(task) };
        if kernel.is_null() { return Err("proof runtime has a pending checked environment".into()); }
        let count = checked_constants_count(&rt.host.exts, kernel)?;
        if count != self.checked_constants {
            return Err(format!("proof checked constants differ: source {}, worker {count}", self.checked_constants));
        }
        if let Some(checked) = checked {
            let checked_kernel = replace_field(kernel, 3, checked.into_object());
            let checked_task = unsafe { completed_task(checked_kernel, rt.tasks.owner_id()) };
            let bound = State(replace_field(env.0, 2, checked_task));
            rt.host.exts.envs.insert(module.0, bound);
        }
        Ok(())
    }
}

/// Environment `env` of module `module` with the header extension states (`Environment.serverBaseExts`) of the
/// module's import level (`ImportedModule.serverData?`), when that level reads other parts of its imports than their
/// exported ones.
fn at_import_level<C: Core>(rt: &mut Rt<H<C>>, module: Name, is_module: bool, env: State) -> R<State> {
    let level = import_level(rt, module, is_module);
    let differs = level != OLeanLevel::Exported && imported(rt, module)?.srcs.iter().any(|(_, main)| *main == Some(OLeanLevel::Exported));
    if !differs { return Ok(env); }
    let data = ((module.0 as usize) << 1) | usize::from(level == OLeanLevel::Private);
    Ok(unsafe {
        let copy = copy_ctor(env.0);
        dec(ctor_get(copy, 1));
        ctor_set(copy, 1, alloc_external(K_SERVER_EXTS, data));
        State(copy)
    })
}

/// A fresh `Environment` (`Environment.ofKernelEnv`) of the constants `consts`, extension states `exts` and header
/// `header` (all consumed), its `asyncConstsMap` the constants' collections.
fn new_environment<C: Core>(rt: &mut Rt<H<C>>, consts: O, exts: O, header: O) -> R<O> {
    let empty_phm = rt.call(rt.host.fns.phm_empty, &[bx(0) as u64, bx(0) as u64, bx(0) as u64, bx(0) as u64])? as O;
    let diag = mk(0, &[empty_phm], 1);
    // `Kernel.Environment`: constants, diagnostics, const2ModIdx, extensions, irBaseExts, header; quotInit.
    let ir_exts = unsafe { alloc_external(K_IR_EXTS, 0) };
    let kenv = mk(0, &[consts, diag, unsafe { alloc_external(realize::K_MODULES, 0) }, exts, ir_exts, header], 1);
    unsafe { *ctor_scalar(kenv, 6, 0) = 1 };
    let f = rt.find_str("Lean.Environment.ofKernelEnv").expect("empty asynchronous environment");
    let env = rt.call_borrowing(f, &[kenv as u64])? as O;
    dec(kenv);
    // `ofKernelEnv` leaves `asyncConstsMap` empty; this environment's collections are the module's constants.
    unsafe {
        dec(ctor_get(env, 3));
        ctor_set(env, 3, async_consts::async_consts_map(&mut rt.host.exts, consts, bx(0)));
    }
    Ok(env)
}

#[derive(Clone)]
pub(super) struct DiagnosticEnvironmentInput {
    env: State,
    base: Option<PinnedStates>,
}

/// The module's states a deferred diagnostic pins, with the length of the scope log then and how much of it each
/// state had applied: the scope changes a state had not had applied are its too.
#[derive(Clone)]
struct PinnedStates {
    states: ExtensionStates,
    /// The records the states had taken (`Exts::applied` then).
    applied: Shared<realize::Retained<(O, usize)>>,
    scope_log: usize,
    scope_seen: Shared<FxHashMap<usize, usize>>,
}

struct DiagnosticEnvironment {
    // Only a live input environment can serve as the identity key.
    input: Option<State>,
    owned: State,
    extensions: Option<(ExtensionStates, State)>,
}

pub(super) fn capture_diagnostic_environment<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<DiagnosticEnvironmentInput> {
    let env = environment(rt, module)?;
    let exts = &rt.host.exts;
    let base = (exts_version(env_exts(env.0)?)? == 0 && !exts.base.is_empty())
        .then(|| PinnedStates { states: exts.base.clone(), applied: exts.applied.clone(), scope_log: exts.scope_log.len(),
            scope_seen: exts.scope_seen.clone() });
    Ok(DiagnosticEnvironmentInput { env, base })
}

/// A module state with the scope changes it lacked (`Exts::pinned_catch_ups`), and what it was made from: the module
/// state, the module's records it had taken and those of the module then, how much of the scope log it had applied
/// and the log (kept, so that its contents stay those it had).
struct PinnedCatchUp {
    from: State,
    applied: Option<usize>,
    records: super::RecordKey,
    seen: usize,
    scope_log: Shared<Vec<ScopeOp>>,
    caught_up: State,
    /// `caught_up` with the module's records it lacked, through a revision, as the last version that held it took
    /// them (`sync_version`): the diagnostics that pin it take them once.
    with_records: Option<(State, usize)>,
}

/// The states `pinned` with the scope changes each had not had applied when it was pinned, as Lean's environment has
/// them at once: a scoped extension of the pinned environment reads as the scopes were. A diagnostic materializes in
/// the declaration it was thrown in, before the module's scopes change again; the module's states take them too.
/// With the revisions through which the states hold the module's records: those of the states they came from.
fn caught_up_pins<C: Core>(rt: &mut Rt<H<C>>, pinned: &PinnedStates) -> R<(ExtensionStates, Marks)> {
    let behind: Vec<usize> = pinned.states.keys().copied()
        .filter(|i| pinned.scope_seen.get(i).copied().unwrap_or(0) < pinned.scope_log).collect();
    let mut states = pinned.states.clone();
    let module = { let e = rt.elab(); e.m.st_ref().names.display(e.module).to_string() };
    let records = record_key(&module);
    // The states that had not taken the module's latest records, through the last they had.
    let last = super::last_record(&module);
    let mut marks: FxHashMap<usize, usize> = pinned.applied.iter()
        .filter(|&(i, &(_, taken))| taken < last && pinned.states.contains_key(i)).map(|(&i, &(_, taken))| (i, taken)).collect();
    for i in behind {
        let Some(from) = rt.host.exts.base.get(&i).cloned() else { continue };
        let exts = &rt.host.exts;
        let applied = exts.applied.get(&i).map(|&(_, n)| n);
        let seen = exts.scope_seen.get(&i).copied().unwrap_or(0);
        let made = exts.pinned_catch_ups.get(&i).filter(|c| c.from.0 == from.0 && c.applied == applied && c.records == records
            && c.seen == seen && Shared::ptr_eq(&c.scope_log, &exts.scope_log));
        let caught_up = match made {
            Some(c) => c.caught_up.clone(),
            None => {
                let caught_up = State::retain(scope_catch_up(rt, i, from.0)?);
                let scope_log = rt.host.exts.scope_log.clone();
                rt.host.exts.pinned_catch_ups.insert(i, PinnedCatchUp { from, applied, records, seen, scope_log, caught_up: caught_up.clone(),
                    with_records: None });
                caught_up
            }
        };
        states.insert(i, caught_up);
        match applied {
            Some(taken) if taken < last => marks.insert(i, taken),
            _ => marks.remove(&i),
        };
    }
    Ok((states, Marks::pinned(super::record_revision(), marks)))
}

/// Own the saved environment and its declaration-local terms. A live extension view
/// receives an explicit version so later queries see the roots from the throw.
pub(super) fn own_diagnostic_environment<C: Core>(
    rt: &mut Rt<H<C>>, current: DiagnosticEnvironmentInput, module: Name,
    auxiliary: &[crate::meta::projection::DiagnosticAuxiliary],
) -> R<State> {
    let base = if let Some(base) = &rt.host.exts.diagnostic_env
        && base.input.as_ref() == Some(&current.env)
    {
        base.owned.clone()
    } else {
        let previous = rt.host.exts.diagnostic_env.as_ref().map(|base| base.owned.clone());
        let value = match previous {
            Some(previous) => realize::updated_state(rt, current.env.0, previous.0)?.0,
            None => retain_value(rt, current.env.ref_handle())?.into_raw(),
        };
        let owned = State(value);
        rt.host.exts.diagnostic_env = Some(DiagnosticEnvironment { input: Some(current.env), owned: owned.clone(), extensions: None });
        owned
    };
    let owned = match current.base {
        None => base,
        Some(pinned) => {
            let cached = rt.host.exts.diagnostic_env.as_ref().and_then(|saved| saved.extensions.as_ref());
            if let Some((previous, environment)) = cached && pinned.states.ptr_eq(previous) {
                environment.clone()
            } else {
                let states = pinned.states.clone();
                // Replacing the extension version changes only the wrapper. Start
                // from the owned base so unchanged fields witness the delta.
                // The pinned states hold the module's records they had taken: those since join them when read.
                let (caught_up, marks) = caught_up_pins(rt, &pinned)?;
                let extensions = rt.host.exts.push_marked_version(caught_up, 0, marks);
                let environment = State(with_env_kernel(&mut rt.host.exts, rt.tasks.owner_id(), base.0, |kernel| replace_field(kernel, 3, extensions)));
                let environment = State(realize::updated_state(rt, environment.0, base.0)?.0);
                rt.host.exts.diagnostic_env.as_mut().expect("owned diagnostic base").extensions = Some((states, environment.clone()));
                environment
            }
        }
    };
    if auxiliary.is_empty() {
        Ok(owned)
    } else {
        diagnostic_auxiliary_environment(rt, &owned, module, auxiliary)
    }
}

/// Preserve the temporary declarations and match metadata a delayed diagnostic can still query.
fn diagnostic_auxiliary_environment<C: Core>(
    rt: &mut Rt<H<C>>, base: &State, module: Name, auxiliary: &[crate::meta::projection::DiagnosticAuxiliary],
) -> R<State> {
    use crate::modules::Exported;
    let constants = constants_ref(env_constants(base.0));
    let epoch = realize::epoch(constants.epoch_scope);
    let mut bindings = constants.bindings.clone();
    for aux in auxiliary {
        let c = &aux.constant;
        let raw = State(encode_constant_info(&mut rt.host, c));
        let private = State(retain_value(rt, raw.ref_handle())?.into_raw());
        let public = match aux.export {
            Exported::Absent => None,
            Exported::AsIs => Some(private.clone()),
            Exported::Axiom => {
                let raw = State(encode_constant_info(&mut rt.host, &c.exported_axiom()));
                Some(State(retain_value(rt, raw.ref_handle())?.into_raw()))
            }
        };
        let binding = Binding::new(module, epoch, None);
        assert!(binding.retired.set([Some(private), public]).is_ok());
        bindings.insert(c.name.0, binding);
    }
    let consts = constants_object_with_extra(&rt.host.exts, constants.epoch_scope, &bindings, constants.extra.clone());
    let mut env = State(with_env_constants(&mut rt.host.exts, rt.tasks.owner_id(), base.0, consts));
    let f = rt.find_str("Leap.addDiagnosticMatcher").expect("Leap.addDiagnosticMatcher");
    for aux in auxiliary {
        if let Some(info) = &aux.matcher {
            let name = lean_name(&mut rt.host, aux.constant.name);
            let info = State(super::records::matcher_info(rt, info)?.into_raw());
            env = State(rt.call_borrowing(f, &[env.0 as u64, name as u64, info.0 as u64])? as O);
        }
    }
    // The new wrapper shares the already-owned environment fields and extension roots.
    Ok(State(realize::updated_state(rt, env.0, base.0)?.0))
}

/// Lean's `Import`.
pub(super) fn import_obj(module: O, all: bool, exported: bool, meta: bool) -> O {
    let o = mk(0, &[module], 3);
    unsafe {
        *ctor_scalar(o, 1, 0) = all as u8;
        *ctor_scalar(o, 1, 1) = exported as u8;
        *ctor_scalar(o, 1, 2) = meta as u8;
    }
    o
}

/// The image index of each dependency module, by name (excluding modules being built from source).
fn module_indices<C: Core>(rt: &mut Rt<H<C>>) -> &FxHashMap<String, usize> {
    if rt.host.exts.module_indices.is_empty() {
        rt.host.exts.module_indices = rt.host.im.modules().iter().enumerate()
            .map(|(i, m)| (lean_rt::name::name_string(m.name), i))
            .filter(|(n, _)| !super::is_build_module(n))
            .collect();
    }
    &rt.host.exts.module_indices
}

/// Where an imported module's data comes from: a dependency's image, or a module of the build.
#[derive(Clone, Copy)]
enum Src {
    Image(u32),
    Build(Name),
}

/// The modules module `module`'s environment imports, as Lean's `importModules` gives them (`header.modules`): their
/// positions are the `ModuleIdx`s Lean code sees. Extension states are shared across a build underneath; what an
/// index reaches is translated here.
pub(super) struct Imported {
    header: State,
    /// Each module and its main olean level, or `None` when only its IR is imported.
    srcs: Vec<(Src, Option<OLeanLevel>)>,
    /// The position of each image among `srcs`.
    image_pos: FxHashMap<usize, usize>,
    /// The positions in `srcs` of build modules and of images imported without data.
    without_image_data: Vec<usize>,
    by_native_module: FxHashMap<Name, usize>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum EntrySource { Declarations, Ir }

/// The imports of module `module`'s environment (built once, as import work).
fn imported<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<&Imported> {
    if !rt.host.exts.headers.contains_key(&module.0) {
        let h = import_work(rt, |rt| build_imported(rt, module))?;
        rt.host.exts.headers.insert(module.0, h);
    }
    Ok(&rt.host.exts.headers[&module.0])
}

/// The owned `EnvironmentHeader` of module `module`'s environment: its imports, and as `modules` and
/// `moduleData` the modules Lean's import loads for it (`importModulesCore`), the main data of each. Without modules,
/// every image is loaded entirely.
fn header<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<State> {
    Ok(imported(rt, module)?.header.clone())
}

fn build_imported<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<Imported> {
    use crate::modules::IrPhases;
    // Per module: its source, name, import all, exported, meta, IR phases, data.
    let mut mods: Vec<(Src, O, bool, bool, bool, IrPhases, bool)> = Vec::new();
    let known = rt.elab().m.module_header(module);
    let (is_module, imports) = match &known {
        Some(h) => {
            for (name, e) in &h.modules {
                let text = rt.elab().m.st_ref().names.display(*name);
                let src = match module_indices(rt).get(&text) {
                    Some(&i) => Src::Image(u32::try_from(i).expect("image module index")),
                    None => Src::Build(*name),
                };
                let n = match src {
                    Src::Image(i) => rt.host.im.modules()[i as usize].name,
                    Src::Build(n) => lean_name(&mut rt.host, n),
                };
                mods.push((src, n, e.import_all, e.is_exported, e.is_meta, e.ir_phases, e.has_data));
            }
            let imports: Vec<O> = h.imports.iter().map(|&(m, public, all, meta)| {
                let m = lean_name(&mut rt.host, m);
                import_obj(m, all, public, meta)
            }).collect();
            (h.is_module, imports)
        }
        None => {
            for i in 0..rt.host.im.modules().len() {
                mods.push((Src::Image(u32::try_from(i).expect("image module index")), rt.host.im.modules()[i].name, true, true, false, IrPhases::All, true));
            }
            (true, Vec::new())
        }
    };
    let (mut modules, mut all, mut data) = (Vec::with_capacity(mods.len()), Vec::new(), Vec::with_capacity(mods.len()));
    let mut image_pos = FxHashMap::default();
    let mut by_native_module = FxHashMap::default();
    for (k, &(src, name, import_all, exported, meta, phases, has_data)) in mods.iter().enumerate() {
        let native = native_name(&mut rt.host, name);
        by_native_module.insert(native, k);
        let flags = import_all as u8 | (exported as u8) << 1 | (meta as u8) << 2
            | (phases as u8) << 3 | (has_data as u8) << 5;
        let e = *rt.host.exts.imported_modules.entry((native, flags)).or_insert_with(|| {
            let import = import_obj(name, import_all, exported, meta);
            let e = mk(0, &[import], 2);
            unsafe {
                *ctor_scalar(e, 1, 0) = phases as u8;
                *ctor_scalar(e, 1, 1) = has_data as u8;
            }
            mark_persistent(e);
            e
        });
        if import_all {
            inc(e);
            all.push(e);
        }
        modules.push(e);
        // `ImportedModule.mainModule?`: the data part at the level imported, or the IR.
        data.push(match src {
            Src::Image(i) => {
                let i = i as usize;
                image_pos.insert(i, k);
                if has_data {
                    let parts = rt.host.im.olean(i).map_err(|e| lean_rt::interp::Trap(format!("{e}")))?;
                    let root = parts[if import_all { 2 } else { 0 }].root;
                    let text = lean_rt::name::name_string(rt.host.im.modules()[i].name);
                    if super::artifact_module(&text) { artifact_module_data(rt, i, import_all, root) } else { root }
                } else {
                    rt.host.im.modules()[i].ir.root
                }
            }
            Src::Build(n) => build_module_data(rt, n, import_all)?.into_object(),
        });
    }
    let main = lean_name(&mut rt.host, module);
    let empty = lean_rt::prims::array::mk_array(&[]);
    let arr = lean_rt::prims::array::mk_array;
    // `EnvironmentHeader`: mainModule, imports, regions, modules, moduleName2Idx, importAllModules, moduleData;
    // trustLevel and isModule.
    let h = mk(0, &[main, arr(&imports), empty, arr(&modules), opaque(1), arr(&all), arr(&data)], 5);
    unsafe {
        *(ctor_scalar(h, 7, 0) as *mut u32) = 1;
        *ctor_scalar(h, 7, 4) = is_module as u8;
    }
    let srcs: Vec<(Src, Option<OLeanLevel>)> = mods.iter().map(|m| (m.0, m.6.then(|| OLeanLevel::declaration(m.2)))).collect();
    let without_image_data = srcs.iter().enumerate()
        .filter(|(_, (src, data))| matches!(src, Src::Build(_)) || data.is_none()).map(|(k, _)| k).collect();
    Ok(Imported { header: State(h), srcs, image_pos, without_image_data, by_native_module })
}

/// The `ModuleData` of build module `m` at the level imported (private or exported): its imports, constants and the
/// entries it exports to extensions without records, owned by the cache and its importing headers. Like an artifact
/// image's ([`artifact_module_data`]), an external object whose fields are materialized lazily on first projection
/// ([`module_data_field`]), avoiding eager constant decoding and IR loading when building `EnvironmentHeader`.
fn build_module_data<C: Core>(rt: &mut Rt<H<C>>, m: Name, private: bool) -> R<State> {
    if let Some(d) = rt.host.exts.build_data.get(&(m.0, private)) {
        return Ok(d.clone());
    }
    let is_module = rt.elab().m.module_is_module(m).expect("a build module's isModule flag");
    let empty = empty_array_literal();
    // `ModuleData`: imports, constNames, constants, extraConstNames, entries (all materialized lazily); isModule.
    let root = mk(0, &[empty, empty, empty, empty, empty], 1);
    unsafe { *ctor_scalar(root, 5, 0) = is_module as u8 };
    let d = State(module_data_external(rt, ModuleDataSource::Build(m), private, root));
    rt.host.exts.build_data.insert((m.0, private), d.clone());
    // A module Lake precompiles runs from its native code in its importers; skip loading Section::Ir otherwise.
    let text = rt.elab().m.st_ref().names.display(m);
    if super::precompiled::is_precompiled(&text)
        && let Some(decls) = module_ir_entries(rt, &text, "Lean.IR.declMapExt")
        && let Some(&content) = rt.host.exts.module_names.ids.get(text.as_str()).and_then(|id| rt.host.exts.module_entries_content.get(id))
    {
        let n = super::syntax::lean_name_owned(&mut rt.host, m);
        let exports = super::precompiled::exports(module_private_entries(rt, &text, "Lean.exportAttr"));
        super::precompiled::load(rt, &text, n.borrow(), unsafe { Ref::from_raw(decls).cast() }, &exports, content);
    }
    Ok(d)
}

/// A Lean array in import order. Its image fields are already persistent. The cache's own reference
/// keeps Lean updates copy-on-write until the view is released.
struct OrderedEntries {
    array: State,
    /// Fields outside the dependency images for which the array owns a reference.
    owned: Vec<O>,
    /// All fields are literals or come from image regions safe to retain without a walk.
    immutable: bool,
}

/// An import fold can return declaration-local values. Its entry array, assembled
/// from compacted module exports, already outlives the declaration.
struct ImportState {
    entries: Option<State>,
    payload: State,
    scoped_layer: Option<usize>,
}

impl ImportState {
    fn publish<C: Core>(self, rt: &mut Rt<H<C>>, index: usize) -> R<State> {
        let Self { entries, payload, scoped_layer } = self;
        // Borrow a prior fold from the import cache. Do not keep an otherwise
        // dead module view alive for a later publication.
        let previous = scoped_layer
            .and_then(|_| {
                if rt.host.exts.lane_mode {
                    rt.host.exts.lane_published_layer.get(&index).copied()
                        .or_else(|| rt.host.exts.scoped_imports[&index].published_layer)
                } else {
                    rt.host.exts.scoped_imports[&index].published_layer
                }
            })
            .and_then(|layer| rt.host.exts.dependency_state_get((layer, index)))
            .unwrap_or_else(|| bx(0));
        let published = realize::imported_state(rt, &payload, previous)?;
        if let Some(layer) = scoped_layer {
            if rt.host.exts.lane_mode {
                rt.host.exts.lane_published_layer.insert(index, layer);
            } else {
                rt.host.exts.scoped_imports.get_mut(&index).expect("scoped imports").published_layer = Some(layer);
            }
        }
        Ok(State(match entries {
            Some(entries) => mk(0, &[entries.into_object(), published], 0),
            None => published,
        }))
    }
}

impl OrderedEntries {
    fn in_view(fields: &[O], owned: Vec<O>, immutable: bool, empty: &mut Option<State>) -> Self {
        if !fields.iter().all(|&field| field == empty_array_literal()) {
            return Self::new(fields, owned, immutable);
        }
        debug_assert!(owned.is_empty() && immutable);
        if let Some(table) = empty && unsafe { array_size(table.0) } == fields.len() {
            return Self { array: table.clone(), owned, immutable };
        }
        let entries = Self::new(fields, owned, immutable);
        *empty = Some(entries.array.clone());
        entries
    }

    fn new(fields: &[O], owned: Vec<O>, immutable: bool) -> Self {
        for &field in &owned {
            inc(field);
        }
        Self { array: State(lean_rt::prims::array::mk_array(fields)), owned, immutable }
    }
}

impl Drop for OrderedEntries {
    fn drop(&mut self) {
        if unsafe { is_exclusive(self.array.0) } {
            // The array is about to die. Release its counted fields without faulting in immutable
            // image objects to decrement their zero reference counts. Other readers, if present,
            // take the complete ordinary Lean array and its field ownership with them.
            unsafe { set_array_size(self.array.0, 0); }
            for &field in &self.owned {
                dec(field);
            }
        }
    }
}

/// `importedEntries` of extension `name` in Lean's order for module `module`: per imported module, an image's
/// entries at the level imported (from `per_image`, by image; images outside `present` have none) or, imported without
/// data, its IR's; a build module's from `build`'s map (by name), or, imported without data, its IR's for the
/// declarations' entries (stock's `ImportedModule.mainModule?`), else none.
fn lean_entries<C: Core>(rt: &mut Rt<H<C>>, module: Name, extension: usize, source: EntrySource, name: &str, present: &[usize],
    mut per_image: impl FnMut(&mut Rt<H<C>>, usize) -> R<Option<O>>, build: impl FnOnce(&mut Rt<H<C>>) -> FxHashMap<String, O>) -> R<O> {
    let key = (module.0, extension, source);
    if let Some(entries) = rt.host.exts.ordered_entries.get(&key) {
        inc(entries.array.0);
        return Ok(entries.array.0);
    }
    let build = build(rt);
    // The positions that can have entries: the images in `present` imported with data, and the others.
    let has_ir_ext = rt.host.im.ir_entry_directory().is_ok_and(|d| d.contains_key(name));
    let view = imported(rt, module)?;
    let mut at: Vec<(usize, Src, bool)> = view.without_image_data.iter().filter_map(|&k| {
        let (src, data) = view.srcs[k];
        if matches!(src, Src::Image(_)) && !has_ir_ext {
            return None;
        }
        Some((k, src, data.is_some()))
    }).collect();
    for &i in present {
        if let Some(&k) = view.image_pos.get(&i) && view.srcs[k].1.is_some() {
            at.push((k, view.srcs[k].0, true));
        }
    }
    let empty = empty_array_literal();
    let mut out = vec![empty; view.srcs.len()];
    let mut owned = Vec::new();
    let mut immutable = true;
    for (k, src, has_data) in at {
        let es = match src {
            Src::Image(i) if has_data => per_image(rt, i as usize)?,
            Src::Image(i) => ir_entries(rt, i as usize, name),
            Src::Build(n) => {
                let t = rt.elab().m.st_ref().names.display(n);
                let entry = if !has_data && source == EntrySource::Declarations { module_ir_entries(rt, &t, name) } else { build.get(&t).copied() };
                if let Some(field) = entry && field != empty && !is_scalar(field) {
                    if !unsafe { is_persistent(field) } { owned.push(field); }
                    immutable &= rt.host.hs.immutable_image_contains(&rt.host.im, field as usize);
                }
                entry
            }
        };
        out[k] = es.unwrap_or(empty);
    }
    let entries = OrderedEntries::in_view(&out, owned, immutable, &mut rt.host.exts.empty_import_entries);
    let returned = entries.array.clone().into_object();
    rt.host.exts.ordered_entries.insert(key, entries);
    Ok(returned)
}

lean_rt::prim! {
    /// `Environment.getModuleIdx? (env) (moduleName)`: its position among the environment's imports.
    fn module_idx_of_name[C: Core](rt: H<C>, env: Ref, module_name: Ref) -> Obj {
        if !engine_environment(env.raw()) {
            return owned(rt.fallback(&[env.raw() as u64, module_name.raw() as u64]));
        }
        let _meter = super::meters::enter(super::meters::Kind::Environment);
        realize::with_environment(rt, env.raw(), |rt| {
            let _meter = super::meters::enter(super::meters::Kind::Environment);
            check_env(env.raw())?;
            let module = rt.elab().module;
            let name = native_name(&mut rt.host, module_name.raw());
            Ok(unsafe { Obj::from_raw(match imported(rt, module)?.by_native_module.get(&name) {
                Some(&k) => some(bx(k)),
                None => bx(0),
            }) })
        })
    }
}

fn nat(k: u32) -> O {
    bx(k as usize)
}
fn names<C: Core>(h: &mut H<C>, ns: &[Name]) -> O {
    let mut l = bx(0);
    for &n in ns.iter().rev() {
        l = mk(1, &[lean_name(h, n), l], 0);
    }
    l
}

/// A Lean `DefinitionVal` of the `ConstantVal` `cv` (consumed), with the mutual block `all` (consumed) and the
/// `DefinitionSafety` `safety` (unsafe 0, safe 1, partial 2).
fn definition_val(cv: O, value: O, hints: Hints, all: O, safety: u8) -> O {
    let hints = match hints {
        Hints::Opaque => bx(0),
        Hints::Abbrev => bx(1),
        Hints::Regular(k) => {
            let o = mk(2, &[], 4);
            unsafe { *(ctor_scalar(o, 0, 0) as *mut u32) = k };
            o
        }
    };
    let v = mk(0, &[cv, value, hints, all], 1);
    unsafe { *ctor_scalar(v, 4, 0) = safety };
    v
}

/// The `DefinitionSafety` of the definition `c` as [`definition_val`] takes it.
fn definition_safety(c: &crate::env::Const) -> u8 {
    match c.kind {
        _ if c.unsafe_ => 0,
        Kind::Def { partial: true, .. } => 2,
        _ => 1,
    }
}

/// The Lean `ConstantInfo` of an engine constant, borrowed from the cache, which holds a reference until the module changes.
/// The `ConstantInfo` of the module's constant `n` as the constant index has it. A Lean environment's view of the
/// module's constants is its own (its bindings), not the engine's for the native work running (`Meta::branch_view`).
fn constant_info<C: Core>(h: &mut H<C>, n: Name) -> Option<O> {
    constant_info_in::<C, false>(h, n)
}

fn constant_info_in<C: Core, const KERNEL: bool>(h: &mut H<C>, n: Name) -> Option<O> {
    let viewing = h.elab_held().m.suspend_branch_view();
    let o = indexed_constant_info::<C, KERNEL>(h, n);
    h.elab_held().m.resume_branch_view(viewing);
    o
}

fn indexed_constant_info<C: Core, const KERNEL: bool>(h: &mut H<C>, n: Name) -> Option<O> {
    // The engine's lookup decides visibility (the hidden target) on every access; the caches only keep objects. An
    // auxiliary declaration's version is its kind and terms.
    let resolve: fn(&C, Name) -> Option<Resolved<'_>> = if KERNEL { C::resolve_kernel } else { C::resolve };
    // The runtime stays held while the lookup reads the engine and the caches through shared borrows.
    h.elab_held();
    let aux = match resolve(&h.elab_ref().m, n)? {
        Resolved::Indexed { i, axiom } => {
            if let Some((c, _)) = h.exts.preliminary_consts.get(&i) {
                return Some(c.0);
            }
            return Some(indexed_info(h, i, axiom));
        }
        Resolved::Aux(c) => {
            let version = ConstVersion::of(c);
            if let Some(&(_, o)) = h.exts.consts.get(&n.0).filter(|(v, _)| *v == version) {
                return Some(o);
            }
            (version, c.clone())
        }
    };
    let (version, c) = aux;
    let o = encode_constant_info(h, &c);
    // Auxiliary constants may contain handles of the current declaration; their cache is released before those
    // handles are invalidated.
    if let Some((_, stale)) = h.exts.consts.insert(n.0, (version, o)) { dec(stale); }
    Some(o)
}

/// The `ConstantInfo` of the `i`-th constant, or of its axiom form, borrowed from the cache that every reader of that
/// version and form shares (`find?`, `moduleData.constants`): an index and form identify an immutable version.
fn indexed_info<C: Core>(h: &mut H<C>, i: usize, axiom: bool) -> O {
    if let Some(&o) = h.exts.imported_consts.get(&(i, axiom)) {
        return o;
    }
    h.elab_held();
    let o = match h.elab_ref().m.env().unmaterialized_source(i) {
        // Not decoded yet: the record with its type; a definition's or opaque's value decoded, an axiom form without its
        // value. (A theorem's proof stays a lazy root, [`super::lazy_value`].)
        Some(source) => {
            let (c, node) = { let e = &h.elab_ref().m; e.env().decode_typed_shell(e.st_ref(), source) };
            let c = if axiom { c.exported_axiom() } else { c };
            let ty = expr(h, c.ty).into_raw();
            let value = match node {
                _ if axiom => None,
                Some(_) => {
                    let c = h.elab_ref().m.materialize(Resolved::Indexed { i, axiom }).clone();
                    c.value_if_ready().map(|v| expr(h, v).into_raw())
                }
                None => c.value_if_ready().map(|v| expr(h, v).into_raw()),
            };
            encode_constant_terms(h, &c, ty, value)
        }
        None => {
            let c = h.elab_ref().m.materialize(Resolved::Indexed { i, axiom }).clone();
            encode_constant_info(h, &c)
        }
    };
    h.exts.imported_consts.insert((i, axiom), o);
    o
}

/// The version of a constant a cached `ConstantInfo` encodes: its kind, type and value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ConstVersion {
    kind: usize,
    ty: crate::expr::Expr,
    value: Option<(u32, u32)>,
}

impl ConstVersion {
    fn of(c: &crate::env::Const) -> Self {
        ConstVersion { kind: constant_kind(&c.kind), ty: c.ty, value: c.value_identity() }
    }
}

fn encode_constant_info<C: Core>(h: &mut H<C>, c: &Const) -> O {
    let ty = expr(h, c.ty).into_raw();
    let value = c.value_if_ready().map(|v| expr(h, v).into_raw());
    encode_constant_terms(h, c, ty, value)
}

pub(super) fn preliminary_constant<C: Core>(rt: &mut Rt<H<C>>, c: &Const) -> R<State> {
    let val = { let m = &rt.elab().m; m.env().value(m.st_ref(), c) };
    let (ty, value) = super::info::preliminary_terms(rt, c.ty, val)?;
    Ok(State(encode_constant_terms(&mut rt.host, c, ty.into_object(), value.map(State::into_object))))
}

pub(super) fn retain_preliminary<C: Core>(rt: &mut Rt<H<C>>, n: Name, info: State, exported: Exported) {
    let i = rt.elab().m.env().index_of(n).expect("installed preliminary constant");
    rt.host.exts.preliminary_consts.insert(i, (info, exported));
}

fn encode_constant_terms<C: Core>(h: &mut H<C>, c: &Const, ty: O, value: Option<O>) -> O {
    let name = lean_name(h, c.name);
    let lps = names(h, &c.lparams);
    let cv = mk(0, &[name, lps, ty], 0);
    let all1 = |h: &mut H<C>| names(h, c.all());
    let (tag, val) = match &c.kind {
        Kind::Axiom => {
            let v = mk(0, &[cv], 1);
            unsafe { *ctor_scalar(v, 1, 0) = c.unsafe_ as u8 };
            (0, v)
        }
        Kind::Def { hints, .. } => {
            let all = all1(h);
            (1, definition_val(cv, value.unwrap(), *hints, all, definition_safety(c)))
        }
        Kind::Thm { value: thm_val, .. } => match value {
            Some(v) => (2, mk(0, &[cv, v, all1(h)], 0)),
            // A lazy proof: a lazy value root in the real `TheoremVal`.
            None => {
                let source = thm_val.source().expect("lazy theorem proof source");
                let root = super::lazy_value::make(h, source, super::lazy_value::THEOREM).into_raw();
                (2, mk(0, &[cv, root, all1(h)], 0))
            }
        },
        Kind::Opaque { .. } => {
            let v = mk(0, &[cv, value.unwrap(), all1(h)], 1);
            unsafe { *ctor_scalar(v, 3, 0) = c.unsafe_ as u8 };
            (3, v)
        }
        Kind::Quot(k) => {
            let v = mk(0, &[cv], 1);
            unsafe { *ctor_scalar(v, 1, 0) = *k };
            (4, v)
        }
        Kind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested } => {
            let v = mk(0, &[cv, nat(*nparams), nat(*nindices), names(h, all), names(h, ctors), nat(*nnested)], 3);
            unsafe {
                *ctor_scalar(v, 6, 0) = *is_rec as u8;
                *ctor_scalar(v, 6, 1) = c.unsafe_ as u8;
                *ctor_scalar(v, 6, 2) = *reflexive as u8;
            }
            (5, v)
        }
        Kind::Ctor { induct, cidx, nparams, nfields } => {
            let v = mk(0, &[cv, lean_name(h, *induct), nat(*cidx), nat(*nparams), nat(*nfields)], 1);
            unsafe { *ctor_scalar(v, 5, 0) = c.unsafe_ as u8 };
            (6, v)
        }
        Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => {
            let mut rl = bx(0);
            for r in rules.iter().rev() {
                let rr = mk(0, &[lean_name(h, r.ctor), nat(r.nfields), expr(h, r.rhs).into_raw()], 0);
                rl = mk(1, &[rr, rl], 0);
            }
            let v = mk(0, &[cv, names(h, all), nat(*nparams), nat(*nindices), nat(*nmotives), nat(*nminors), rl], 2);
            unsafe {
                *ctor_scalar(v, 7, 0) = *k as u8;
                *ctor_scalar(v, 7, 1) = c.unsafe_ as u8;
            }
            (7, v)
        }
    };
    mk(tag, &[val], 0)
}

/// That `env` (borrowed) is an `Environment` (8 fields, a base of two kernel environments) or a
/// `Kernel.Environment` (6 fields): a primitive that hands Lean code something else where it expects an environment
/// (a `BaseIO` result wrapped in `EST.Out`, say) traps at the next lookup instead of corrupting later ones.
fn check_env(env: O) -> R<()> {
    unsafe {
        let shaped = |o: O, n: usize| !is_scalar(o) && tag(o) == 0 && ctor_num_objs(o) == n;
        if shaped(env, 6) {
            return Ok(());
        }
        if shaped(env, 8) {
            let b = ctor_get(env, 0);
            if shaped(b, 2) && shaped(ctor_get(b, 0), 6) && shaped(ctor_get(b, 1), 6) {
                return Ok(());
            }
        }
    }
    trap("an environment that is not an Environment object")
}

/// The extension states of environment `env` (borrowed).
fn env_exts(env: O) -> R<O> {
    check_env(env)?;
    unsafe {
        if ctor_num_objs(env) == 6 {
            return Ok(ctor_get(env, 3));
        }
        Ok(ctor_get(ctor_get(ctor_get(env, 0), 0), 3))
    }
}

fn checked_exts<C: Core>(rt: &mut Rt<H<C>>, env: O) -> R<O> {
    let task = unsafe { ctor_get(env, 2) };
    let ready = unsafe { *cell_val(task) };
    if !ready.is_null() {
        let exts = unsafe { ctor_get(ready, 3) };
        inc(exts);
        return Ok(exts);
    }
    let get = rt.find_str("Task.get").expect("Task.get");
    let kernel = rt.call_borrowing(get, &[bx(0) as u64, task as u64])? as O;
    let exts = unsafe { ctor_get(kernel, 3) };
    inc(exts);
    dec(kernel);
    Ok(exts)
}

pub(super) struct CompletedEnvironment(pub O);
impl Drop for CompletedEnvironment { fn drop(&mut self) { dec(self.0); } }

/// Carry completed synchronous and asynchronous extension changes across a native command boundary,
/// retaining the current branch's local extension states.
pub(super) fn completed_environment<C: Core>(rt: &mut Rt<H<C>>, env0: O, env: O) -> R<CompletedEnvironment> {
    let checked = checked_exts(rt, env)?;
    let cv = exts_version(checked)?;
    dec(checked);
    let v = exts_version(env_exts(env)?)?;
    if cv == v || cv == 0 { inc(env); return Ok(CompletedEnvironment(env)); }
    let checked0 = checked_exts(rt, env0)?;
    let cv0 = exts_version(checked0)?;
    dec(checked0);
    for version in [v, cv, cv0] { sync_version(rt, version)?; }
    let mut states = realize::version_states(rt, v);
    let mut changed = false;
    for (i, s) in realize::version_states(rt, cv) {
        if rt.host.exts.checked_extensions.contains(&i) && states.get(&i) != Some(&s)
            && realize::version_state(rt, cv0, i) != Some(s.0) {
            states.insert(i, s);
            changed = true;
        }
    }
    if !changed { inc(env); return Ok(CompletedEnvironment(env)); }
    let scope = realize::extension_scope(rt, v);
    let exts = rt.host.exts.push_version(states, scope);
    unsafe {
        let base = ctor_get(env, 0);
        let kernel = copy_ctor(ctor_get(base, 0));
        dec(ctor_get(kernel, 3)); ctor_set(kernel, 3, exts);
        let base = copy_ctor(base);
        dec(ctor_get(base, 0)); ctor_set(base, 0, kernel);
        let out = copy_ctor(env);
        dec(ctor_get(out, 0)); ctor_set(out, 0, base);
        Ok(CompletedEnvironment(out))
    }
}

/// The constants epoch environment `env` was made at: its kernel environment's constants object's.
fn env_constants(env: O) -> O {
    unsafe {
        let kenv = if ctor_num_objs(env) == 6 { env } else { ctor_get(ctor_get(env, 0), 0) };
        ctor_get(kenv, 0)
    }
}

/// Whether the environment's constants use the engine's map.
pub(super) fn engine_environment(env: O) -> bool {
    let constants = env_constants(env);
    !is_scalar(constants) && unsafe { tag(constants) == EXTERNAL && external_kind(constants) == K_CONSTS }
}

/// Whether Lean code's elaboration in `env` (borrowed) runs on the native elaborator: in an environment of the build's
/// own, not of an import root a running program's `importModules` made, which its own Lean frontend elaborates in.
pub(super) fn elaborates_natively<C: Core>(rt: &Rt<H<C>>, env: O) -> bool {
    engine_environment(env) && !realize::in_import_root(rt, realize::scope(env))
}

fn env_epoch(env: O) -> usize {
    realize::epoch(constants_data(env_constants(env)))
}

impl Exts {
    /// The view that hides nothing, shared: for an environment whose constants are not the engine's map, or one that
    /// sees every binding.
    pub(super) fn none_hidden(&self) -> crate::meta::BranchView {
        self.added_at.none_hidden.clone()
    }

    /// The newest constants epoch, of any branch: whether work made epochs, never the parent of one. Native work
    /// extends the current epoch (`current_epoch`), the one the environment it works in sees.
    pub fn newest_epoch(&self) -> usize {
        self.epochs.last()
    }

    /// The constants of the module bound at epochs that environments at `seen` do not see. From the latest answer for
    /// an epoch `seen` sees (an ancestor's, whose hidden constants are the candidates), and the bindings made since:
    /// what a branch binds is checked once, not again for each of its descendants.
    fn hidden_from(&mut self, seen: usize) -> crate::meta::BranchView {
        let len = self.added_at.log.len();
        let (by, made) = self.added_at.seen_by;
        // Lean code going on in the environment that saw every binding last, or in the one of the previous call.
        if seen == by && made == len {
            return self.added_at.none_hidden.clone();
        }
        if let Some((last, last_len, h)) = &self.added_at.last_hidden && *last == seen && *last_len == len {
            return h.clone();
        }
        let h = self.hidden_after_lookups(seen, len, by, made);
        self.added_at.last_hidden = Some((seen, len, h.clone()));
        h
    }

    fn hidden_after_lookups(&mut self, seen: usize, len: usize, by: usize, made: usize) -> crate::meta::BranchView {
        const KEPT: usize = 8;
        let sees_all_by = self.epochs.sees(seen, by);
        // Environments that see every binding: most of them, Lean code going on from where it was.
        if sees_all_by && made == len {
            return self.added_at.none_hidden.clone();
        }
        if let Some(h) = self.added_at.hidden.iter().find(|h| h.0 == seen && h.1 == len) {
            return h.2.clone();
        }
        let mut base = sees_all_by.then(|| (made, self.added_at.none_hidden.clone()));
        for h in &self.added_at.hidden {
            if h.1 <= len && base.as_ref().is_none_or(|b| h.1 > b.0) && self.epochs.sees(seen, h.0) {
                base = Some((h.1, h.2.clone()));
            }
        }
        // A name whose binding environments at `seen` do not see: not found, or found as the earlier installation of the
        // binding it supersedes that they see.
        let mut hidden = rustc_hash::FxHashMap::default();
        let view = |n: u32, exts: &Self| -> Option<Option<u32>> {
            let head = exts.added_at.get(&n)?;
            if exts.epochs.sees(seen, head.epoch) { return None; }
            match head.seen_by(&exts.epochs, seen) {
                Some(earlier) if earlier.installation == head.installation => None,
                Some(earlier) => Some(earlier.installation),
                None => Some(None),
            }
        };
        let from = match base {
            Some((from, candidates)) => {
                hidden.extend(candidates.keys().filter_map(|&n| view(n.0, self).map(|v| (n, v))));
                from
            }
            None => {
                hidden.extend(self.added_at.map.keys().filter_map(|&n| view(n, self).map(|v| (Name(n), v))));
                len
            }
        };
        for i in from..len {
            let n = self.added_at.log[i].1;
            if let Some(v) = view(n, self) { hidden.insert(Name(n), v); }
        }
        if hidden.is_empty() {
            self.added_at.seen_by = (seen, len);
            return self.added_at.none_hidden.clone();
        }
        let hidden = crate::meta::BranchView::new(hidden);
        if self.added_at.hidden.len() == KEPT { self.added_at.hidden.remove(0); }
        self.added_at.hidden.push((seen, len, hidden.clone()));
        hidden
    }

    /// Whether an environment at constants epoch `seen` sees what was added at epoch `added`.
    fn sees_epoch(&self, seen: usize, added: usize) -> bool {
        self.epochs.sees(seen, added)
    }

    fn hidden_at(&self, consts: O, n: Name) -> bool {
        let map = unsafe { &*(external_data(consts) as *const Constants) };
        let binding = map.bindings.get(&n.0).or_else(|| self.added_at.get(&n.0));
        binding.is_some_and(|b| b.seen_by(&self.epochs, realize::epoch(map.epoch_scope)).is_none())
    }

    /// A new epoch, child of `parent`, binding `names` with their native installations.
    fn enter_constants_epoch(&mut self, module: Name, parent: usize, names: &[(Name, Option<u32>)]) -> usize {
        self.enter_constants_epoch_with_ownership(module, parent, names.iter().map(|&(name, at)| (name, true, at)))
    }

    fn enter_constants_epoch_with_ownership(&mut self, module: Name, parent: usize, names: impl IntoIterator<Item = (Name, bool, Option<u32>)>) -> usize {
        let epoch = self.epochs.enter(parent);
        for (n, owns_installation, installation) in names {
            let binding = match self.added_at.get(&n.0) {
                Some(b) if b.epoch == epoch || self.sees_epoch(parent, b.epoch) => continue,
                // A forwarded command can publish a declaration already installed by a nested frame. Both branches
                // refer to that installation until it is retracted.
                Some(b) if b.installation == installation => b.on_branch(epoch),
                // A constant of a name another branch bound: its own installation, that branch's staying for it.
                Some(b) => b.superseded(epoch, owns_installation, installation),
                None => Binding { owns_installation, ..Binding::new(module, epoch, installation) },
            };
            self.added_at.insert(n.0, binding, epoch);
        }
        self.set_epoch(epoch);
        self.envs.clear();
        epoch
    }

    /// Make `epoch` the current constants epoch: native work runs and takes its records at it.
    fn set_epoch(&mut self, epoch: usize) {
        self.current_epoch = epoch;
        super::set_log_epoch(epoch);
    }

    /// Discard the bindings of module `module` after epoch `epoch0` that environments at `seen`, with constants
    /// `restored`, do not see, except those `keep` keeps: the installations that leave with them, by name, and the
    /// names kept. An earlier module's bindings stay: its constants are the module's imports, not its Lean code's.
    fn retract_unseen(&mut self, epoch0: usize, seen: usize, restored: &Constants, module: Name, keep: &dyn Fn(u32) -> bool) -> (Vec<(u32, Retracted)>, Vec<u32>) {
        let (changed, all_seen) = self.added_at.unseen(&self.epochs, epoch0, seen);
        if !changed.is_empty() {
            self.envs.clear();
        }
        let (kept, retract): (Vec<u32>, Vec<u32>) = changed.iter()
            .filter(|&&n| self.added_at.get(&n).is_none_or(|b| b.module == module))
            .partition(|&&n| keep(n));
        let retracted = retract.into_iter()
            .filter_map(|n| self.retract_binding(n, epoch0, restored).map(|b| (n, b))).collect();
        // A retracted binding gives way to the earlier one the environment has, or to one from `epoch0` or before.
        if all_seen && changed.iter().all(|n| self.added_at.get(n).is_none_or(|b| self.sees_epoch(seen, b.epoch))) {
            self.added_at.seen_by = (seen, self.added_at.log.len());
        }
        (retracted, kept)
    }

    /// Discard the binding introduced in this frame. Return the installation only when no
    /// earlier binding keeps it and the constants epoch machinery owns it.
    fn retract_binding(&mut self, n: u32, epoch0: usize, restored: &Constants) -> Option<Retracted> {
        let binding = self.added_at.remove(n).expect("a changed binding");
        let seen = realize::epoch(restored.epoch_scope);
        let kept = restored.bindings.get(&n).and_then(|b| b.seen_by(&self.epochs, seen))
            .or_else(|| binding.seen_by(&self.epochs, seen))
            .or_else(|| binding.before(epoch0)).cloned();
        if let Some(kept) = kept {
            self.added_at.insert(n, kept.clone(), self.newest_epoch());
            // The environment has an earlier installation of the name: the module's constant is that one again.
            return (kept.installation != binding.installation).then_some(Retracted::Superseded(binding, kept.installation));
        }
        binding.owns_installation.then_some(Retracted::Gone(binding))
    }
}

/// `names` with the native index positions of their constants (`Binding::installation`).
fn installed<C: Core>(rt: &mut Rt<H<C>>, names: impl IntoIterator<Item = Name>) -> Vec<(Name, Option<u32>)> {
    let env = rt.elab().m.env();
    names.into_iter().map(|n| (n, env.index_of(n).map(|i| i as u32))).collect()
}

/// A binding `retract_binding` discarded: its installation leaves the module, or the earlier installation the
/// environment keeps (its native index position, when it has one) is the module's constant of the name again.
enum Retracted {
    Gone(Binding),
    Superseded(Binding, Option<u32>),
}

/// Whether Lean code's environments have constant `n` of the module: an environment holds it when it sees its binding.
pub(super) fn bound<C: Core>(rt: &Rt<H<C>>, n: Name) -> bool {
    rt.host.exts.added_at.contains_key(&n.0)
}

/// Whether environment `env` does not see constant `n`: Lean code added it after `env` was made.
pub(super) fn hidden<C: Core>(rt: &mut Rt<H<C>>, env: O, n: Name) -> bool {
    rt.host.exts.hidden_at(env_constants(env), n)
}

/// `env` at constants epoch `epoch`: a copy whose kernel environment carries it.
fn with_epoch<C: Core>(rt: &mut Rt<H<C>>, env: O, epoch: usize) -> O {
    let extra = if engine_environment(env) { constants_ref(env_constants(env)).extra.clone() } else { None };
    let consts = constants_object_with_extra(&rt.host.exts, realize::with_epoch_data(env, epoch), &rt.host.exts.added_at, extra);
    with_env_constants(&mut rt.host.exts, rt.tasks.owner_id(), env, consts)
}

fn with_env_constants(exts: &mut Exts, owner: usize, env: O, consts: O) -> O {
    with_env_kernel(exts, owner, env, |kernel| replace_field(kernel, 0, consts))
}

fn replace_field(o: O, i: usize, value: O) -> O {
    unsafe {
        let copy = copy_ctor(o);
        dec(ctor_get(copy, i));
        ctor_set(copy, i, value);
        copy
    }
}

/// `env` with its kernel environment updated; new constants come with the collections of `asyncConstsMap` they make,
/// after those `env` had.
fn with_env_kernel(exts: &mut Exts, owner: usize, env: O, update: impl FnOnce(O) -> O) -> O {
    unsafe {
        if ctor_num_objs(env) == 6 {
            return update(env);
        }
        let kenv0 = ctor_get(ctor_get(env, 0), 0);
        let consts0 = ctor_get(kenv0, 0);
        let kenv = update(kenv0);
        inc(kenv);
        inc(kenv);
        let base = mk(0, &[kenv, kenv], 0);
        let checked = completed_task(kenv, owner);
        let e = replace_field(env, 0, base);
        dec(ctor_get(e, 2));
        ctor_set(e, 2, checked);
        let consts = ctor_get(kenv, 0);
        if consts != consts0 {
            let map = async_consts::async_consts_map(exts, consts, ctor_get(e, 3));
            dec(ctor_get(e, 3));
            ctor_set(e, 3, map);
        }
        e
    }
}

/// Lean code added the constants `names` (`addDecl`, `mkAuxTheorem`): a new constants epoch, the environment in the
/// Core state (`state_ref`) at it, as Lean's `addDecl` sets the environment it adds to; the epoch at which the
/// environment has them.
pub fn added_constants<C: Core>(rt: &mut Rt<H<C>>, names: &[Name], state_ref: O) -> Option<usize> {
    bind_constants(rt, names.iter().copied().map(|name| (name, true)), state_ref)
}

/// Replay the constants and records of a memoized realization into the Lean caller's environment.
pub fn replayed_constants<C: Core>(rt: &mut Rt<H<C>>, names: &[Name], state_ref: O) {
    if names.is_empty() { return; }
    let env = unsafe { ctor_get(*cell_val(state_ref), 0) };
    let replays: Vec<_> = names.iter().copied().filter(|&n| {
        rt.elab().realized_by.get(&n).is_some_and(|r| !r.records.is_empty())
            && (rt.elab().held_realizations.contains_key(&n) || hidden(rt, env, n))
    }).collect();
    bind_constants(rt, names.iter().copied().map(|name| (name, false)), state_ref);
    for &n in names {
        rt.elab().restore_realization(n);
    }
    if !replays.is_empty() {
        let layer = super::layers::enter(rt);
        for n in replays {
            rt.elab().replay_realization_records(n);
        }
        super::layers::leave_into(rt, layer, state_ref);
    }
}

/// The constants `names` of a memoized realization a native request found, in the Lean environment the native
/// elaborator works in: the Core state of the Lean code it runs for, else its current constants epoch, which a child
/// epoch binding the ones it does not see extends, as `realizeConst`'s replay binds them in its caller's.
pub(super) fn replayed_natively<C: Core>(rt: &mut Rt<H<C>>, names: &[Name]) {
    if let Some(state) = rt.host.core_state.get() {
        replayed_constants(rt, names, state);
        return;
    }
    let epoch = rt.host.exts.current_epoch;
    let exts = &rt.host.exts;
    let unseen: Vec<Name> = names.iter().copied()
        .filter(|n| exts.added_at.get(&n.0).is_some_and(|b| !exts.sees_epoch(epoch, b.epoch))).collect();
    for &n in names {
        rt.elab().restore_held_realization(n);
    }
    if unseen.is_empty() {
        return;
    }
    let module = rt.elab().module;
    let installations = installed(rt, unseen);
    rt.host.exts.enter_constants_epoch_with_ownership(module, epoch, installations.into_iter().map(|(n, at)| (n, false, at)));
}

fn bind_constants<C: Core>(rt: &mut Rt<H<C>>, names: impl ExactSizeIterator<Item = (Name, bool)>, state_ref: O) -> Option<usize> {
    if names.len() == 0 {
        return None;
    }
    let parent = unsafe { env_epoch(ctor_get(*cell_val(state_ref), 0)) };
    let names: Vec<(Name, bool)> = names.collect();
    // The environment has them already (the native elaborator put them there for the same Lean code), at the
    // epochs of their bindings.
    let exts = &rt.host.exts;
    let bound: Option<Vec<usize>> = names.iter()
        .map(|(n, _)| exts.added_at.get(&n.0).filter(|b| exts.sees_epoch(parent, b.epoch)).map(|b| b.epoch)).collect();
    if let Some(epochs) = bound {
        return epochs.into_iter().max();
    }
    let module = rt.elab().module;
    let installations = installed(rt, names.iter().map(|&(n, _)| n));
    let names = names.into_iter().zip(installations).map(|((n, owns), (_, at))| (n, owns, at));
    let epoch = rt.host.exts.enter_constants_epoch_with_ownership(module, parent, names);
    set_state_epoch(rt, state_ref, epoch);
    // The native elaborator goes on in the environment of the Core state it runs in, and so do the frames it enters.
    if rt.host.core_state.get() == Some(state_ref) {
        select_constants_epoch(rt, unsafe { ctor_get(*cell_val(state_ref), 0) });
    }
    Some(epoch)
}

/// The environment in the Core state reference `state_ref` at constants epoch `epoch`.
fn set_state_epoch<C: Core>(rt: &mut Rt<H<C>>, state_ref: O, epoch: usize) {
    update_state_environment(state_ref, |env| with_epoch(rt, env, epoch));
}

/// The argument kinds of the congruence theorem `name` the native elaborator realized for Lean code, in `congrKindsExt`
/// of the Core state `state`'s environment.
pub(super) fn publish_congr_kinds<C: Core>(rt: &mut Rt<H<C>>, state: O, name: Name, kinds: &[crate::info::CongrArgKind]) -> R<()> {
    let n = State(lean_name(&mut rt.host, name));
    let strings: Vec<O> = kinds.iter().map(|k| mk_string(k.as_str())).collect();
    let strings = State(lean_rt::prims::array::mk_array(&strings));
    let env = unsafe { ctor_get(*cell_val(state), 0) };
    let f = super::fun(rt, "Leap.publishCongrKinds");
    let out = rt.call_borrowing(f, &[env as u64, n.0 as u64, strings.0 as u64, bx(0) as u64])? as O;
    let env = est_value(rt, out, "Leap.publishCongrKinds")?;
    update_state_environment(state, |_| env);
    Ok(())
}

fn update_state_environment(state_ref: O, update: impl FnOnce(O) -> O) {
    unsafe {
        let st = *cell_val(state_ref);
        let st2 = if is_exclusive(st) { st } else { copy_ctor(st) };
        if st2 != st {
            dec(st);
        }
        let env = ctor_get(st2, 0);
        let env2 = update(env);
        dec(env);
        ctor_set(st2, 0, env2);
        *cell_val(state_ref) = st2;
    }
}

/// A Lean frame the native elaborator ran ended with environment `env` (borrowed, its `Out.env`).
pub(super) fn frame_ended<C: Core>(rt: &mut Rt<H<C>>, env: O) {
    let seen = select_constants_epoch(rt, env);
    if seen > rt.host.exts.frames_epoch {
        rt.host.exts.frames_epoch = seen;
    }
    // The Lean code the native elaborator runs the frame for shares its Core state: what the frame keeps is in that
    // state's environment from now on, which what the native elaborator adds next extends.
    if let Some(state) = rt.host.core_state.get() {
        adopt_constants(rt, state, env);
    }
}

/// The Core state reference `state_ref` with the constants of environment `env` (borrowed) when they extend its own:
/// the state shares the environment's constants, as Lean's environments are values.
fn adopt_constants<C: Core>(rt: &mut Rt<H<C>>, state_ref: O, env: O) {
    let own = unsafe { ctor_get(*cell_val(state_ref), 0) };
    let (epoch, seen) = (env_epoch(env), env_epoch(own));
    if !(epoch > seen && rt.host.exts.sees_epoch(epoch, seen)) {
        return;
    }
    if realize::scope(env) != realize::scope(own) {
        return set_state_epoch(rt, state_ref, epoch);
    }
    let consts = env_constants(env);
    inc(consts);
    let owner = rt.tasks.owner_id();
    update_state_environment(state_ref, |own| with_env_constants(&mut rt.host.exts, owner, own, consts));
}

/// The Lean caller with the Core state reference `state_ref` sees the constants the Lean code of the frames the native
/// elaborator ran for it added, as the one `Core.State` they share in Lean (a `term_elab` adding a matcher, for
/// instance).
pub(super) fn adopt_frames_epoch<C: Core>(rt: &mut Rt<H<C>>, state_ref: O) {
    adopt_epoch(rt, state_ref, rt.host.exts.frames_epoch);
}

/// The Core state reference `state_ref` at constants epoch `epoch` when that extends its environment's.
fn adopt_epoch<C: Core>(rt: &mut Rt<H<C>>, state_ref: O, epoch: usize) {
    let seen = unsafe { env_epoch(ctor_get(*cell_val(state_ref), 0)) };
    if epoch > seen && rt.host.exts.sees_epoch(epoch, seen) {
        set_state_epoch(rt, state_ref, epoch);
    }
}

/// Select the constants branch of `env` for native work and any Lean frames it enters.
pub(super) fn select_constants_epoch<C: Core>(rt: &mut Rt<H<C>>, env: O) -> usize {
    let seen = env_epoch(env);
    if rt.host.exts.current_epoch != seen {
        rt.host.exts.set_epoch(seen);
        rt.host.exts.envs.clear();
    }
    seen
}

/// The constants of the module that environment `env` (borrowed) does not see, but realizations: bound in
/// environments Lean code went back from, or in other branches.
pub(super) fn hidden_constants<C: Core>(rt: &mut Rt<H<C>>, env: O) -> crate::meta::BranchView {
    let seen = env_epoch(env);
    let hidden = rt.host.exts.hidden_from(seen);
    if hidden.is_empty() {
        return hidden;
    }
    // A realization lives in the context of the constant it was realized for: Lean memoizes it for every branch that
    // has that constant, and a request replays it into the caller's environment (`realize_const_in`). What the
    // realization paths register (equations, splitters, unfolding theorems) follows the installation of the
    // constant they are for.
    let realized = {
        let e = rt.elab();
        (e.realized_consts.len(), e.branch_realized.len(), e.async_realized.len(), e.realization_owners_generation, e.m.env().revision())
    };
    if let Some((of, count, view)) = &rt.host.exts.realized_view && std::sync::Arc::ptr_eq(of, &hidden) && *count == realized {
        return view.clone();
    }
    let e = rt.elab();
    let realization = |n: &Name| e.realized_consts.contains(n) || e.branch_realized.contains(n) || e.async_realized.contains(n);
    let installation = |n: Name| hidden.get(&n).copied().flatten().map(|i| i as usize).or_else(|| e.m.env().index_of(n));
    let owner_hidden = |n: &Name| e.realization_owner(*n, installation(*n)).is_some_and(|o| {
        let selected = hidden.get(&o.name).copied().unwrap_or_else(|| e.m.env().index_of(o.name).map(|i| i as u32));
        match o.installation {
            Some(i) => selected != Some(i),
            None => hidden.get(&o.name) == Some(&None),
        }
    });
    let of_hidden = hidden.keys()
        .flat_map(|o| e.realizations_of.get(o).map(|v| v.as_slice()).unwrap_or_default().iter().copied())
        .filter(|r| owner_hidden(r));
    let mut hidden_realizations = of_hidden.peekable();
    let view = if hidden.iter().any(|(n, v)| v.is_none() && realization(n) && !owner_hidden(n)) || hidden_realizations.peek().is_some() {
        let mut view: rustc_hash::FxHashMap<Name, Option<u32>> = hidden.iter()
            .filter(|(n, v)| v.is_some() || !realization(n) || owner_hidden(n)).map(|(&n, &v)| (n, v)).collect();
        for r in hidden_realizations { view.insert(r, None); }
        crate::meta::BranchView::new(view)
    } else {
        hidden.clone()
    };
    rt.host.exts.realized_view = Some((hidden, realized, view.clone()));
    view
}

/// The bindings of `names`, whose constants leave the module with the constants they were realized for: they leave the
/// meta layer's caches, environments that hold them keeping their constants.
pub fn retract_bindings<C: Core>(rt: &mut Rt<H<C>>, names: &[Name]) -> R<()> {
    for &n in names {
        let Some(binding) = rt.host.exts.added_at.remove(n.0) else { continue };
        rt.host.exts.envs.clear();
        retire_binding(rt, n, &binding)?;
    }
    Ok(())
}

/// The bindings of `names`, whose constants a branch that does not see them adds again: the meta layer's caches give
/// them up for the new installations, environments that hold the bindings keeping their constants. The bindings
/// stay, superseded where the new ones are bound (`Binding::superseded`).
pub fn supersede_bindings<C: Core>(rt: &mut Rt<H<C>>, names: &[Name]) -> R<()> {
    for &n in names {
        let Some(binding) = rt.host.exts.added_at.get(&n.0).cloned() else { continue };
        rt.host.exts.envs.clear();
        retire_binding(rt, n, &binding)?;
    }
    Ok(())
}

/// The installation of `n`, whose binding `binding` left: the environments that hold the binding keep its constant.
fn retire_binding<C: Core>(rt: &mut Rt<H<C>>, n: Name, binding: &Binding) -> R<()> {
    if std::rc::Rc::strong_count(&binding.retired) > 1 && binding.retired.get().is_none() {
        let [private, public] = match binding.installation {
            Some(i) => retain_installed_constant(rt, i as usize),
            None => [constant_info(&mut rt.host, n).map(State::retain), public_constant(&mut rt.host, n).map(State::retain)],
        };
        if let Some(ci) = &private { super::handles::make_lasting(&mut rt.host, unsafe { Ref::from_raw(ci.0) }, Ref::scalar(0))?; }
        if let Some(ci) = &public { super::handles::make_lasting(&mut rt.host, unsafe { Ref::from_raw(ci.0) }, private.as_ref().map_or(Ref::scalar(0), |p| unsafe { Ref::from_raw(p.0) }))?; }
        let _ = binding.retired.set([private, public]);
    }
    if let Some(o) = rt.host.exts.public_axioms.remove(&n.0) { dec(o); }
    if let Some((_, o)) = rt.host.exts.consts.remove(&n.0) { dec(o); }
    Ok(())
}

/// Capture the forms of the binding's installation, independent of provisional auxiliaries of the same name.
fn retain_installed_constant<C: Core>(rt: &mut Rt<H<C>>, i: usize) -> [Option<State>; 2] {
    let (constant, export) = {
        let m = rt.elab().m.engine();
        let c = m.env.at(&m.st, i).clone();
        let export = m.modules.as_ref().and_then(|modules| {
            modules.current.and_then(|module| modules.exported_form(module, i))
        }).unwrap_or(if m.st.names.is_private(c.name) { Exported::Absent } else { Exported::AsIs });
        (c, export)
    };
    let preliminary = rt.host.exts.preliminary_consts.get(&i);
    let private = preliminary.map(|(info, _)| info.clone())
        .unwrap_or_else(|| State(encode_constant_info(&mut rt.host, &constant)));
    let public = match export {
        Exported::Absent => None,
        Exported::AsIs => Some(private.clone()),
        Exported::Axiom => {
            let axiom = constant.exported_axiom();
            Some(State(encode_constant_info(&mut rt.host, &axiom)))
        }
    };
    [Some(private), public]
}

/// The constants Lean code added after constants epoch `epoch0` that environment `env` (borrowed), the one a command
/// ends with, does not see: the command dropped them with the environment it added them to (`withoutModifyingEnv`,
/// as `#eval` does with its `_eval`). They leave the meta layer's caches. Also the realizations among them, which
/// stay: Lean memoizes a realization for every branch, which replays it on demand.
pub fn dropped_constants<C: Core>(rt: &mut Rt<H<C>>, epoch0: usize, env: O) -> R<Dropped> {
    let seen = select_constants_epoch(rt, env);
    if rt.host.exts.newest_epoch() == epoch0 {
        return Ok(Dropped::default());
    }
    let restored = constants_ref(env_constants(env));
    let realized = std::mem::take(&mut rt.elab().realized_consts);
    let module = rt.elab().module;
    let (retracted, held) = rt.host.exts.retract_unseen(epoch0, seen, restored, module, &|n| realized.contains(&Name(n)));
    rt.elab().realized_consts = realized;
    let mut dropped = Vec::new();
    let mut superseded = Vec::new();
    for (n, retracted) in retracted {
        match retracted {
            Retracted::Gone(binding) => {
                dropped.push(n);
                retire_binding(rt, Name(n), &binding)?;
            }
            Retracted::Superseded(binding, kept) => {
                retire_binding(rt, Name(n), &binding)?;
                superseded.push((Name(n), kept));
            }
        }
    }
    if !dropped.is_empty() && rt.trace_frames {
        let epoch = rt.host.exts.newest_epoch();
        let names = &rt.elab().m.st_ref().names;
        eprintln!("[env] dropped (epochs {epoch0}..{epoch} seen {seen}): {:?}", dropped.iter().map(|&n| names.display(Name(n))).collect::<Vec<_>>());
    }
    Ok(Dropped { gone: dropped.into_iter().map(Name).collect(), held: held.into_iter().map(Name).collect(), superseded })
}

/// What `dropped_constants` found Lean code dropped: constants that leave the module, realizations it holds, and names
/// whose constant is an earlier installation again (with its native index position, when it has one).
#[derive(Default)]
pub struct Dropped {
    pub gone: Vec<Name>,
    pub held: Vec<Name>,
    pub superseded: Vec<(Name, Option<u32>)>,
}

/// A nested native command shares its declaration environment with every Lean frame it enters.
/// Record the prefix at entry so a frame retains precisely the declarations published by then.
pub(super) fn with_forwarded_declarations<C: Core, T>(
    rt: &mut Rt<H<C>>, start: usize, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>,
) -> R<T> {
    let outer = rt.host.exts.forwarded_prefix.replace(start);
    let result = f(rt);
    if result.is_ok() { sync_forwarded_declarations(rt); }
    rt.host.exts.forwarded_prefix = outer;
    result
}

fn sync_forwarded_declarations<C: Core>(rt: &mut Rt<H<C>>) {
    let Some(from) = rt.host.exts.forwarded_prefix else { return };
    let elab = rt.elab();
    let module = elab.module;
    let end = elab.effects.consts.len();
    if from == end { return; }
    let names: Vec<_> = elab.effects.consts[from.min(end)..].iter().map(|c| c.name).collect();
    rt.host.exts.forwarded_prefix = Some(end);
    let current = rt.host.exts.current_epoch;
    if names.iter().any(|n| rt.host.exts.added_at.get(&n.0).is_none_or(|b| !rt.host.exts.sees_epoch(current, b.epoch))) {
        let names = installed(rt, names);
        rt.host.exts.enter_constants_epoch(module, current, &names);
    }
}

/// A command Lean code elaborated natively (the Lean caller's Command state reference `state_ref`) added constants
/// `names`, starting from the module's extension states `before`: a new constants epoch, at which the caller's
/// environment sees them, what Lean code added under the command and the extension states it left; an earlier
/// environment sees none of it ([`end_forwarded`]).
pub fn forwarded_effects<C: Core>(rt: &mut Rt<H<C>>, before: ForwardedStart, names: &[Name], states: State, state_ref: O) -> usize {
    let parent = unsafe { env_epoch(ctor_get(*cell_val(state_ref), 0)) };
    let module = rt.elab().module;
    let current = rt.host.exts.current_epoch;
    let parent = if rt.host.exts.sees_epoch(current, parent) { current } else { parent };
    let names = installed(rt, names.iter().copied());
    let epoch = rt.host.exts.enter_constants_epoch(module, parent, &names);
    update_state_environment(state_ref, |env| {
        let consts = constants_object(&rt.host.exts, realize::with_epoch_data(env, epoch), &rt.host.exts.added_at);
        with_env_kernel(&mut rt.host.exts, rt.tasks.owner_id(), env, |kernel| {
            let kernel = replace_field(kernel, 0, consts);
            unsafe {
                dec(ctor_get(kernel, 3));
                ctor_set(kernel, 3, states.into_object());
            }
            kernel
        })
    });
    rt.host.exts.forwarded.push(Forwarded { epoch, start: before });
    epoch
}

/// Use the caller's explicit extension states when a forwarded command runs Lean code.
pub(super) fn with_forwarded_extensions<C: Core, T>(
    rt: &mut Rt<H<C>>, env: O, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>,
) -> R<(T, State)> {
    let states = State::retain(env_exts(env)?);
    let outer = rt.host.exts.forwarded_exts.replace(states);
    rt.host.exts.envs.clear();
    let result = f(rt);
    let states = std::mem::replace(&mut rt.host.exts.forwarded_exts, outer).expect("forwarded extension states");
    rt.host.exts.envs.clear();
    result.map(|value| (value, states))
}

/// Run native elaboration in the caller's Core state reference `state_ref`. Nested Lean code reads the caller's
/// extension states, and its changes go back to that same environment. The enclosing command decides which
/// environment it keeps, so changes made inside a discarded environment do not enter the module.
pub(super) fn with_caller_extensions<C: Core, T>(
    rt: &mut Rt<H<C>>, state_ref: O, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>,
) -> R<T> {
    let env = unsafe { ctor_get(*cell_val(state_ref), 0) };
    let (value, states) = with_forwarded_extensions(rt, env, f)?;
    let env = unsafe { ctor_get(*cell_val(state_ref), 0) };
    if env_exts(env)? != states.0 {
        let owner = rt.tasks.owner_id();
        update_state_environment(state_ref, |env| with_env_kernel(&mut rt.host.exts, owner, env, |kernel| replace_field(kernel, 3, states.into_object())));
    }
    Ok(value)
}

/// A command Lean code elaborated natively: its constants epoch and the module's extension states before it.
struct Forwarded {
    epoch: usize,
    start: ForwardedStart,
}

/// The module's extension states before a command Lean code elaborates natively, with the scope changes they had
/// applied (the length of the scope log then, and how much of it each state had applied) and the states before the
/// record layers they had taken up.
pub struct ForwardedStart {
    base: ExtensionStates,
    applied: Shared<realize::Retained<(O, usize)>>,
    carried: Shared<rustc_hash::FxHashSet<usize>>,
    scope_log: usize,
    scope_seen: Shared<FxHashMap<usize, usize>>,
    layered_bases: Shared<FxHashMap<usize, (State, usize, usize)>>,
}

pub fn forwarded_start<C: Core>(rt: &Rt<H<C>>) -> ForwardedStart {
    let exts = &rt.host.exts;
    ForwardedStart { base: exts.base.clone(), applied: exts.applied.clone(), carried: exts.carried.clone(),
        scope_log: exts.scope_log.len(), scope_seen: exts.scope_seen.clone(),
        layered_bases: exts.layered_bases.clone() }
}

/// How many commands Lean code elaborated natively in the running Lean commands.
pub fn forwarded_mark<C: Core>(rt: &Rt<H<C>>) -> usize {
    rt.host.exts.forwarded.len()
}

/// A Lean command that started at `mark` ends with environment `env` (borrowed): the module's extension states go
/// back to those before the first command Lean code elaborated natively in it that `env` does not see (it went back
/// to an earlier environment: `withoutModifyingEnv`, a docstring's examples), and so do the scope changes, which
/// Lean's scoped extensions keep in the environment (`activateScoped` of an `open` the command elaborated).
pub fn end_forwarded<C: Core>(rt: &mut Rt<H<C>>, mark: usize, env: O) {
    let seen = env_epoch(env);
    let exts = &mut rt.host.exts;
    let ended: Vec<Forwarded> = exts.forwarded.drain(mark..).collect();
    if let Some(f) = ended.into_iter().find(|f| !exts.sees_epoch(seen, f.epoch)) {
        let start = f.start;
        exts.base = start.base;
        exts.applied = start.applied;
        exts.carried = start.carried;
        if exts.scope_log.len() > start.scope_log {
            exts.scope_log.truncate(start.scope_log);
        }
        exts.scope_seen = start.scope_seen;
        // A state saved before a layer the command's work took up has that work's scope changes and records.
        exts.layered_bases = start.layered_bases;
        exts.envs.clear();
    }
}

/// A layer of its own for the records of native work Lean code entered.
pub(super) fn new_record_layer<C: Core>(rt: &mut Rt<H<C>>) -> RecordLayer {
    rt.host.exts.last_record_layer += 1;
    rt.host.exts.last_record_layer
}

/// The records of `layer` are in the Lean environments at constants epoch `epoch`.
pub(super) fn bind_record_layer_at<C: Core>(rt: &mut Rt<H<C>>, layer: RecordLayer, epoch: usize) {
    rt.host.exts.record_layers.push(BoundRecordLayer { layer, epoch, caller: None, visible: true });
}

/// A committed record layer and the Core state that can replace its environment while a frame is running.
#[derive(Clone)]
struct BoundRecordLayer {
    layer: RecordLayer,
    epoch: usize,
    caller: Option<State>,
    visible: bool,
}

/// Native work for the Lean caller with the Core state reference `state_ref` took records in `layer`: a new constants
/// epoch, at which the caller's environment holds them, as Lean code that adds entries makes a new environment.
pub(super) fn bind_record_layer<C: Core>(rt: &mut Rt<H<C>>, layer: RecordLayer, state_ref: O) {
    let parent = unsafe { env_epoch(ctor_get(*cell_val(state_ref), 0)) };
    let module = rt.elab().module;
    let epoch = rt.host.exts.enter_constants_epoch(module, parent, &[]);
    set_state_epoch(rt, state_ref, epoch);
    rt.host.exts.record_layers.push(BoundRecordLayer { layer, epoch, caller: Some(State::retain(state_ref)), visible: true });
}

/// Changes in which record layers the selected environment sees, with the epochs that own them.
pub(super) fn select_record_layers<C: Core>(rt: &mut Rt<H<C>>, env: O, scope: super::layers::Selection) -> Vec<(RecordLayer, usize, bool)> {
    if rt.host.exts.record_layers.is_empty() { return Vec::new(); }
    let seen = env_epoch(env);
    let exts = &mut rt.host.exts;
    let selected = |b: &BoundRecordLayer| match scope {
        super::layers::Selection::After(epoch) => b.epoch > epoch,
        super::layers::Selection::Caller(state) => b.caller.as_ref().is_some_and(|caller| caller.0 == state),
    };
    let changed: Vec<_> = exts.record_layers.iter().filter(|b| selected(b))
        .filter_map(|b| {
            let visible = exts.epochs.sees(seen, b.epoch);
            (visible != b.visible).then_some((b.layer, b.epoch, visible))
        }).collect();
    if !changed.is_empty() {
        for b in exts.record_layers.iter_mut().filter(|b| selected(b)) {
            b.visible = exts.epochs.sees(seen, b.epoch);
        }
    }
    changed
}

/// Rewind module extension states that have passed records whose layer selection changed.
pub(super) fn restore_layered_states<C: Core>(rt: &mut Rt<H<C>>, removed: &[std::rc::Rc<super::Logged>], resumed: &[std::rc::Rc<super::Logged>]) {
    if removed.is_empty() && resumed.is_empty() { return; }
    for c in rt.host.exts.pinned_catch_ups.values_mut() { c.with_records = None; }
    let exts = &mut rt.host.exts;
    if exts.layered_bases.is_empty() { return; }
    // A state can have passed a suspended record without ever encoding it.
    let earliest_resumed = resumed.iter().map(|r| r.id as usize).min();
    let mut names = FxHashSet::default();
    for rec in removed {
        let Some(es) = cached_record_entries(exts, rec) else { continue; };
        for k in 0..unsafe { array_size(es) } {
            names.insert(NameKey(unsafe { ctor_get(array_get(es, k), 0) }));
        }
    }
    let restored: Vec<_> = exts.layered_bases.iter()
        .filter(|(i, _)| exts.applied.get(i).is_some_and(|&(p, taken)| {
            earliest_resumed.is_some_and(|id| id <= taken) || names.contains(&NameKey(unsafe { ctor_get(p, 1) }))
        }))
        .map(|(&i, (s, n, seen))| (i, s.clone(), *n, *seen)).collect();
    if restored.is_empty() { return; }
    for (i, s, n, seen) in restored {
        let &(p, _) = exts.applied.get(&i).expect("an extension taking the module's records");
        inc(p);
        if let Some((old, _)) = exts.applied.insert(i, (p, n)) { dec(old); }
        exts.base.insert(i, s);
        exts.scope_seen.insert(i, seen);
    }
    exts.envs.clear();
}

/// The records of the layers made so far are the module's: no Lean code drops them any more.
pub(super) fn settle_record_layers<C: Core>(rt: &mut Rt<H<C>>) -> bool {
    let exts = &mut rt.host.exts;
    exts.settled_record_layer = exts.last_record_layer;
    let suspended = exts.record_layers.iter().any(|b| !b.visible);
    if !exts.record_layers.is_empty() { exts.record_layers = Default::default(); }
    if !exts.layered_bases.is_empty() { exts.layered_bases = Default::default(); }
    exts.version_undo.clear();
    exts.purge_retired();
    suspended
}

/// A record that left the module's log, kept for environments that see its ownership epoch.
pub(super) struct Retired {
    record: std::rc::Rc<super::Logged>,
    epoch: usize,
    bound_to_layer: bool,
}

/// Keep the records `removed` for environments that see the epoch that owns each record.
fn retire_records(exts: &mut Exts, removed: impl IntoIterator<Item = Retired>) {
    for retired in removed {
        exts.retired.push(retired);
        exts.retired_revision += 1;
    }
    exts.purge_retired();
}

/// The records of layers the selected environment sees again.
pub(super) fn resume_retired_layers<C: Core>(rt: &mut Rt<H<C>>, selected: &[(RecordLayer, usize, bool)]) -> Vec<std::rc::Rc<super::Logged>> {
    let exts = &mut rt.host.exts;
    let restored: Vec<_> = exts.retired.extract_if(.., |r| {
        r.bound_to_layer && selected.contains(&(r.record.layer, r.epoch, true))
    }).map(|r| r.record).collect();
    if !restored.is_empty() {
        exts.retired_revision += 1;
        exts.retired_views.clear();
    }
    restored
}

/// A callback's records belong to the epoch at which it published its layer to Lean. Environments saved before
/// that publication see their own state.
pub(super) fn retire_dropped<C: Core>(rt: &mut Rt<H<C>>, removed: Vec<std::rc::Rc<super::Logged>>, layers: &[(RecordLayer, usize, bool)]) {
    let retired = removed.into_iter().map(|record| {
        let epoch = layers.iter().find(|&&(layer, _, visible)| layer == record.layer && !visible)
            .map(|&(_, epoch, _)| epoch).expect("a dropped layer's record");
        Retired { record, epoch, bound_to_layer: true }
    });
    retire_records(&mut rt.host.exts, retired);
}

/// A constants epoch of the module after the current one, for native work on a branch of its own.
pub(super) fn enter_branch<C: Core>(rt: &mut Rt<H<C>>) -> usize {
    let module = rt.elab().module;
    let current = rt.host.exts.current_epoch;
    rt.host.exts.enter_constants_epoch(module, current, &[])
}

/// The records `removed` that left the module's log as the native elaborator went back to a checkpoint, whose constants
/// epoch is the current one again: the environments at the epoch a record was taken at keep it, unless the current
/// epoch sees that epoch (it was taken before the epoch changed, where no environment tells the branches apart).
pub(super) fn retire_rolled_back(exts: &mut Exts, removed: Vec<std::rc::Rc<super::Logged>>) {
    let restored = exts.current_epoch;
    let retired: Vec<_> = removed.into_iter().filter(|r| !exts.sees_epoch(restored, r.epoch))
        .map(|record| Retired { epoch: record.epoch, record, bound_to_layer: false }).collect();
    retire_records(exts, retired);
}

impl Exts {
    /// Release the retired records and discarded constants no live constants object sees.
    fn purge_retired(&mut self) {
        if self.retired.is_empty() && self.discarded.is_empty() { return; }
        let live: Vec<usize> = self.live_epochs.borrow().keys().copied().collect();
        let epochs = &self.epochs;
        let seen = |e: usize| live.iter().any(|&l| epochs.sees(l, e));
        self.discarded.retain(|_, forms| {
            forms.retain(|&(e, _)| seen(e));
            !forms.is_empty()
        });
        let before = self.retired.len();
        self.retired.retain(|r| seen(r.epoch));
        if self.retired.len() != before {
            self.retired_revision += 1;
            self.retired_views.clear();
        }
    }
}

/// The state `s` the module's states give extension `i`, with the retired records an environment at constants epoch
/// `seen` sees added (each entry as `PersistentEnvExtension.addEntry` adds it): that environment keeps what it saw
/// when the records left the module's log. Shared by the environments at `seen` and made again only when `s` or the
/// retired records change.
fn retired_view<C: Core>(rt: &mut Rt<H<C>>, i: usize, s: State, seen: usize) -> R<State> {
    if rt.host.exts.retired.is_empty() { return Ok(s); }
    let Some(&(p, _)) = rt.host.exts.applied.get(&i) else { return Ok(s) };
    let exts = &rt.host.exts;
    let revision = exts.retired_revision;
    if let Some((from, made, view)) = exts.retired_views.get(&(i, seen)) && from.0 == s.0 && *made == revision {
        return Ok(view.clone());
    }
    let mut visible: Vec<std::rc::Rc<super::Logged>> = exts.retired.iter()
        .filter(|r| exts.sees_epoch(seen, r.epoch)).map(|r| r.record.clone()).collect();
    if visible.is_empty() {
        rt.host.exts.retired_views.insert((i, seen), (s.clone(), revision, s.clone()));
        return Ok(s);
    }
    visible.sort_by_key(|r| r.id);
    let module = rt.elab().module;
    let env_root = environment(rt, module)?;
    let add = unsafe { ctor_get(p, 3) };
    let imported = unsafe { ctor_get(s.0, 0) };
    let mut st = unsafe { ctor_get(s.0, 1) };
    inc(st);
    for rec in &visible {
        let es = State(record_entries(rt, env_root.0, rec)?);
        for e in entries_of(es.0, unsafe { ctor_get(p, 1) }) {
            inc(e);
            inc(add);
            st = rt.apply(add, &[st, e])?;
        }
    }
    let view = if st == unsafe { ctor_get(s.0, 1) } {
        dec(st);
        s.clone()
    } else {
        inc(imported);
        State(mk(0, &[imported, st], 0))
    };
    rt.host.exts.retired_views.insert((i, seen), (s.clone(), revision, view.clone()));
    Ok(view)
}

/// The state of extension `ext` (borrowed) at extension version `v` of environment `env` (borrowed): one the version
/// does not hold a state of its own for is the module's, with the retired records the environment's epoch sees.
fn env_state<C: Core>(rt: &mut Rt<H<C>>, ext: O, v: usize, env: O) -> R<State> {
    let (s, own) = state_of(rt, ext, v)?;
    if own || !engine_environment(env) { return Ok(s); }
    retired_view(rt, ext_idx(ext), s, env_epoch(env))
}

pub(super) fn some(o: O) -> O {
    mk(1, &[o], 0)
}

/// A constant retained across an isolated environment's temporary cache lifetime.
pub(super) struct Constant(pub O);

impl Constant {
    fn retain(o: O) -> Self { inc(o); Self(o) }
    /// Another reference to `o`.
    fn of(o: Ref<'_>) -> Self { Self(o.to_owned().into_raw()) }
    /// The constant, borrowed.
    fn ref_handle(&self) -> Ref<'_> {
        // SAFETY: the reference the constant holds.
        unsafe { Ref::from_raw(self.0) }
    }
    pub(super) fn into_object(self) -> O { let o = self.0; std::mem::forget(self); o }
    /// The constant's `ConstantInfo`, owned.
    pub(super) fn into_info(self) -> Obj<lean_rt::views::ConstantInfo> { unsafe { Obj::from_raw(self.into_object()).cast() } }
}

impl Drop for Constant {
    fn drop(&mut self) { dec(self.0); }
}

/// The version removed from the native index while this constants map was still alive.
fn retired_constant<C: Core>(rt: &mut Rt<H<C>>, consts: O, n: Name, public: bool) -> Option<Option<O>> {
    let map = constants_ref(consts);
    if let Some(ci) = map.extra.as_ref().and_then(|e| e.get(&n.0)) {
        return Some(Some(ci.0));
    }
    let seen = realize::epoch(map.epoch_scope);
    if !map.bindings.ptr_eq(&rt.host.exts.added_at)
        && let Some(binding) = map.bindings.get(&n.0).and_then(|b| b.seen_by(&rt.host.exts.epochs, seen))
        && let Some(forms) = binding.retired.get()
    {
        let m = &rt.elab().m;
        if m.is_hidden(n) && m.find_kernel(n).is_none() { return Some(None); }
        return Some(forms[public as usize].as_ref().map(|s| s.0));
    }
    // A constant of a discarded branch the environment saw.
    let exts = &rt.host.exts;
    let (_, forms) = exts.discarded.get(&n.0)?.iter().rev().find(|&&(e, _)| exts.sees_epoch(seen, e))?;
    Some(forms[public as usize].as_ref().map(|s| s.0))
}

/// A saved environment can see an earlier installation of this name. Check that installation's visibility.
fn kernel_only_binding<C: Core>(rt: &Rt<H<C>>, consts: O, n: Name) -> bool {
    let m = &rt.host.elab_ref().m;
    if !m.env().has_kernel_only() {
        return false;
    }
    let map = constants_ref(consts);
    let binding = map.bindings.get(&n.0).or_else(|| rt.host.exts.added_at.get(&n.0));
    binding.and_then(|b| b.seen_by(&rt.host.exts.epochs, realize::epoch(map.epoch_scope)))
        .and_then(|b| b.installation).is_some_and(|i| m.is_kernel_only(i as usize))
}

/// The constants `names` of a native branch at constants epoch `epoch` that the native elaborator discards (an
/// `example`'s, which Lean elaborates without modifying the environment): the environments that saw the branch keep
/// them, as they keep its records (`retire_rolled_back`). Runs while the branch's constants are still there.
pub(super) fn retire_discarded<C: Core>(rt: &mut Rt<H<C>>, names: &[Name], epoch: usize) -> R<()> {
    for &n in names {
        let private = constant_info_in::<C, true>(&mut rt.host, n).map(State::retain);
        let public = public_constant(&mut rt.host, n).map(State::retain);
        if let Some(ci) = &private { super::handles::make_lasting(&mut rt.host, unsafe { Ref::from_raw(ci.0) }, Ref::scalar(0))?; }
        if let Some(ci) = &public { super::handles::make_lasting(&mut rt.host, unsafe { Ref::from_raw(ci.0) }, private.as_ref().map_or(Ref::scalar(0), |p| unsafe { Ref::from_raw(p.0) }))?; }
        if private.is_some() || public.is_some() {
            rt.host.exts.discarded.entry(n.0).or_default().push((epoch, [private, public]));
        }
    }
    rt.host.exts.purge_retired();
    Ok(())
}

/// Whether native type inference can use the installed declaration in this Core environment.
pub(super) fn has_current_type_binding<C: Core>(rt: &mut Rt<H<C>>, env: O, name: O) -> bool {
    in_environments_view(rt, |rt| current_type_binding(rt, env, name))
}

fn current_type_binding<C: Core>(rt: &mut Rt<H<C>>, env: O, name: O) -> bool {
    let scope = realize::scope(env);
    if scope != 0 && scope != rt.host.exts.realizations.active() { return false; }
    let n = native_name(&mut rt.host, name);
    let consts = env_constants(env);
    let public = exporting(env);
    retired_constant(rt, consts, n, public).is_none()
        && !rt.host.exts.hidden_at(consts, n)
        && (!public || rt.elab().m.contains_public(n))
}

/// The generation of `FindMemo`'s entries made under the engine's current lookup state.
fn memo_generation<C: Core>(h: &mut H<C>) -> u64 {
    let (found, revision) = h.elab_ref().m.find_revision();
    if h.exts.find_memo.stamped(found, revision, &h.exts.added_at) {
        return h.exts.find_memo.generation;
    }
    let found = found.clone();
    let added_at = h.exts.added_at.map.clone();
    h.exts.find_memo.restamp(found, revision, added_at)
}

/// A retained constant, after this environment's visibility and hidden-target checks.
pub(super) fn lookup_constant<C: Core>(rt: &mut Rt<H<C>>, env: O, name: O) -> R<Option<Constant>> {
    Ok(lookup_entry(rt, env, name)?.0)
}

/// Look up a constant in the caller's environment, retaining its typed view.
pub(super) fn lookup_constant_info<C: Core>(rt: &mut Rt<H<C>>, env: Ref, name: Ref<lean_rt::views::Name>) -> R<Option<Obj<lean_rt::views::ConstantInfo>>> {
    Ok(lookup_constant(rt, env.raw(), name.raw())?.map(Constant::into_info))
}

fn read_grind_constant<C: Core>(rt: &mut Rt<H<C>>, name: O, value: Option<O>) {
    let name = unsafe { Ref::from_raw(name).cast::<lean_rt::views::Name>() };
    let value = value.map(|v| unsafe { Ref::from_raw(v).cast::<lean_rt::views::ConstantInfo>() });
    rt.host.grind_simprocs.read_constant(name, value);
}

/// `lookup_constant`, with the slot of the `FindMemo` entry that holds the constant now, if one does.
fn lookup_entry<C: Core>(rt: &mut Rt<H<C>>, env: O, name: O) -> R<(Option<Constant>, Option<usize>)> {
    in_environments_view(rt, |rt| environment_entry(rt, env, name))
}

/// `f`, a lookup Lean code makes in an environment: the environment's bindings decide what of the module it sees, not
/// the engine's view for the native work running (`Meta::branch_view`).
fn in_environments_view<C: Core, T>(rt: &mut Rt<H<C>>, f: impl FnOnce(&mut Rt<H<C>>) -> T) -> T {
    let viewing = rt.elab().m.suspend_branch_view();
    let r = f(rt);
    rt.elab().m.resume_branch_view(viewing);
    r
}

fn environment_entry<C: Core>(rt: &mut Rt<H<C>>, env: O, name: O) -> R<(Option<Constant>, Option<usize>)> {
    check_env(env)?;
    if !engine_environment(env) {
        let args = [env as u64, name as u64, 0];
        let (function, arity) = if unsafe { ctor_num_objs(env) } == 6 {
            ("Lean.Kernel.Environment.find?", 2)
        } else {
            ("Lean.Environment.find?", 3)
        };
        let f = super::fun(rt, function);
        let found = owned(rt.call_borrowing(f, &args[..arity]))?;
        return Ok(((!found.borrow().is_scalar()).then(|| Constant::retain(found.borrow().field(0).raw())), None));
    }
    let id = realize::scope(env);
    let consts = env_constants(env);
    if unsafe { ctor_num_objs(env) } == 6 {
        let value = constants_find(rt, consts, name)?;
        read_grind_constant(rt, name, value.as_ref().map(|v| v.0));
        return Ok((value, None));
    }
    if constants_ref(consts).extra.is_some() {
        let n = native_name(&mut rt.host, name);
        if let Some(ci) = extra_constant(consts, n) {
            read_grind_constant(rt, name, Some(ci));
            return Ok((Some(Constant::retain(ci)), None));
        }
    }
    let public = exporting(env);
    let current = id == 0 || rt.host.exts.realizations.active() == id;
    let memo = (current && !is_scalar(name)).then(|| {
        let generation = memo_generation(&mut rt.host);
        let bindings = &constants_ref(consts).bindings;
        (generation, rt.host.exts.find_memo.get(name, bindings, public, generation))
    });
    if let Some((_, Some(i))) = memo {
        let value = rt.host.exts.find_memo.slots[i].value;
        read_grind_constant(rt, name, Some(value));
        return Ok((Some(Constant::retain(value)), Some(i)));
    }
    let n = native_name(&mut rt.host, name);
    // A frozen context other than the running one answers from its kept lookups, without forking its elaborator.
    let key = (!current).then(|| (id, env_epoch(env), public, n.0));
    let kept = key.and_then(|k| rt.host.exts.realizations.lookup(k));
    let value = match kept {
        Some(v) => v.map(Constant::retain),
        None => {
            let value = realize::with_environment(rt, env, |rt| {
                let value = if kernel_only_binding(rt, consts, n) { None }
                    else if let Some(value) = retired_constant(rt, consts, n, public) { value }
                    else if hidden(rt, env, n) { None }
                    else if public { public_constant(&mut rt.host, n) }
                    else { constant_info(&mut rt.host, n) };
                Ok(value.map(Constant::retain))
            })?;
            if let Some(k) = key {
                rt.host.exts.realizations.keep_lookup(k, value.as_ref().map(|c| c.0));
            }
            value
        }
    };
    let mut slot = None;
    if let (Some((generation, None)), Some(c)) = (memo, &value) {
        let bindings = &constants_ref(consts).bindings;
        if !bindings.contains_key(&n.0) && !rt.host.exts.added_at.contains_key(&n.0) && rt.host.elab_ref().m.finds_imported(n)
            && memo_generation(&mut rt.host) == generation
        {
            slot = Some(rt.host.exts.find_memo.insert(name, bindings, public, generation, c.0));
        }
    }
    read_grind_constant(rt, name, value.as_ref().map(|c| c.0));
    Ok((value, slot))
}

/// The object `form` of the constant `name` of `env` (both borrowed), or `none`: the one kept with the constant's
/// `FindMemo` entry, made first when missing.
fn find_form<C: Core>(rt: &mut Rt<H<C>>, env: O, name: O, form: Form) -> R<O> {
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    let (Some(constant), slot) = lookup_entry(rt, env, name)? else { return Ok(bx(0)) };
    if let Some(i) = slot {
        let o = rt.host.exts.find_memo.slots[i].forms[form as usize];
        if !o.is_null() {
            inc(o);
            return Ok(o);
        }
    }
    let o = match form {
        Form::Info => some(constant.into_object()),
        Form::Val => {
            inc(constant_val(constant.0));
            some(constant_val(constant.0))
        }
        Form::Async => some(async_constant_info(rt.tasks.owner_id(), &constant)),
    };
    if let Some(i) = slot {
        inc(o);
        rt.host.exts.find_memo.slots[i].forms[form as usize] = o;
    }
    Ok(o)
}

/// `SMap.map₂` of the constants map at `epoch` (borrowed): the module's constants that Lean code at that epoch sees,
/// in the constants' own context (an environment after import, or a program's import root, has its own module), a
/// `PersistentHashMap` from name to `ConstantInfo`.
pub(super) fn module_constant_map<C: Core>(rt: &mut Rt<H<C>>, consts: O) -> R<O> {
    realize::with_constants(rt, consts, |rt| module_constant_map_in(rt, consts))
}

fn module_constant_map_in<C: Core>(rt: &mut Rt<H<C>>, consts: O) -> R<O> {
    let constants = constants_ref(consts);
    let revision = rt.elab().m.env().revision();
    let (made_at, existing) = constants.materialized.get();
    if !existing.is_null() && made_at == revision { return Ok(existing); }
    if !existing.is_null() { constants.retired.borrow_mut().push(existing); }
    let epoch = constants.epoch_scope;
    // Captured readers can carry distinct bindings at the same epoch.
    let cacheable = constants.bindings.ptr_eq(&rt.host.exts.added_at);
    let module = rt.elab().module;
    if cacheable && let Some((m, e, r, o)) = &rt.host.exts.module_constant_map
        && *m == module.0 && *e == epoch && *r == revision
    {
        inc(o.0);
        constants.materialized.set((revision, o.0));
        return Ok(o.0);
    }
    let mut names = rt.elab().m.module_constants(module, true);
    // The native module index contains committed declarations. Lean's local map
    // also contains declarations retained by this snapshot of the command.
    let mut indexed: FxHashSet<_> = names.iter().copied().collect();
    names.extend(constants.bindings.iter().filter_map(|(&n, binding)| {
        let name = Name(n);
        (binding.module == module && indexed.insert(name)).then_some(name)
    }));
    if let Some(extra) = &constants.extra {
        names.extend(extra.keys().filter_map(|&n| {
            let name = Name(n);
            indexed.insert(name).then_some(name)
        }));
    }
    let find = |rt: &Rt<H<C>>, n: &str| rt.find_str(n).unwrap_or_else(|| panic!("{n}"));
    let (beq, hashable) = (rt.call(find(rt, "Lean.Name.instBEq"), &[])? as O, rt.call(find(rt, "Lean.instHashableName"), &[])? as O);
    let insert = find(rt, "Lean.PersistentHashMap.insert._redArg");
    let mut map = rt.call(rt.host.fns.phm_empty, &[bx(0) as u64, bx(0) as u64, beq as u64, hashable as u64])? as O;
    for n in names {
        let Some(ci) = constant_at(rt, consts, n) else { continue };
        let key = lean_name(&mut rt.host, n);
        for o in [beq, hashable, key, ci] {
            inc(o);
        }
        map = rt.call(insert, &[beq as u64, hashable as u64, map as u64, key as u64, ci as u64])? as O;
    }
    constants.materialized.set((revision, map));
    if cacheable {
        rt.host.exts.module_constant_map = Some((module.0, epoch, revision, State::retain(map)));
    }
    Ok(map)
}

/// `SMap.map₁` of the constants map `consts` (borrowed; the map it returns is borrowed from it): the module's imported
/// constants as Lean's `finalizeImport` maps them at the private level (`Leap.importedConstantMap` of its header's
/// `moduleData`), which the engine's environments have for both levels, as they have one constants map.
pub(super) fn imported_constant_map<C: Core>(rt: &mut Rt<H<C>>, consts: O) -> R<O> {
    let constants = constants_ref(consts);
    let existing = constants.imported.get();
    if !existing.is_null() { return Ok(existing); }
    let module = rt.elab().module;
    let map = match &rt.host.exts.imported_constant_map {
        Some((m, map)) if *m == module.0 => map.clone(),
        _ => {
            // Import work, as Lean's `finalizeImport` builds the map.
            let map = import_work(rt, |rt| -> R<State> {
                let header = header(rt, module)?;
                // `EnvironmentHeader.moduleData`, its seventh field.
                let data = unsafe { ctor_get(header.0, 6) };
                let f = rt.find_str("Leap.importedConstantMap").expect("Leap.importedConstantMap");
                Ok(State(rt.call_borrowing(f, &[data as u64])? as O))
            })?;
            rt.host.exts.imported_constant_map = Some((module.0, map.clone()));
            map
        }
    };
    let map = map.into_object();
    constants.imported.set(map);
    Ok(map)
}

/// Names `contains` found: persistent ones by address, those Lean code built by their structure (retained), and the
/// latest found objects by address in a direct-mapped table (Lean code asks for the same name objects again and again).
#[derive(Default)]
pub struct Found {
    persistent: FxHashSet<usize>,
    built: FxHashSet<NameKey>,
    recent: RecentNames,
}

/// Addresses of found names, one per slot of their address bits: each a persistent name or one `built` retains.
struct RecentNames(Box<[std::cell::Cell<usize>; 256]>);

impl Default for RecentNames {
    fn default() -> Self {
        RecentNames(Box::new(std::array::from_fn(|_| std::cell::Cell::new(0))))
    }
}

impl RecentNames {
    #[inline]
    fn slot(&self, name: O) -> &std::cell::Cell<usize> {
        &self.0[(name as usize >> 4) & 255]
    }
    fn clear(&self) {
        for c in self.0.iter() {
            c.set(0);
        }
    }
}

impl Found {
    pub(super) fn is_empty(&self) -> bool {
        self.persistent.is_empty() && self.built.is_empty()
    }
    /// Whether `name` (borrowed) was found.
    #[inline]
    pub(super) fn contains(&self, name: O) -> bool {
        let slot = self.recent.slot(name);
        if slot.get() == name as usize {
            return true;
        }
        let found = if unsafe { ref_count(name) } == 0 { self.persistent.contains(&(name as usize)) } else { self.built.contains(&NameKey(name)) };
        // A built name equal to a retained one is another object: only the retained ones' addresses stay valid.
        if found && (unsafe { ref_count(name) } == 0 || self.built.get(&NameKey(name)).is_some_and(|k| k.0 == name)) {
            slot.set(name as usize);
        }
        found
    }
    /// Note `name` (borrowed) found.
    pub(super) fn insert(&mut self, name: O) {
        if unsafe { ref_count(name) } == 0 {
            self.persistent.insert(name as usize);
            self.recent.slot(name).set(name as usize);
        } else if !self.built.contains(&NameKey(name)) {
            inc(name);
            self.built.insert(NameKey(name));
            self.recent.slot(name).set(name as usize);
        }
    }
    pub fn clear(&mut self) {
        self.persistent.clear();
        self.recent.clear();
        for k in self.built.drain() {
            dec(k.0);
        }
    }
}

impl Clone for Found {
    fn clone(&self) -> Self {
        for k in &self.built {
            inc(k.0);
        }
        let recent = RecentNames::default();
        for (a, b) in recent.0.iter().zip(self.recent.0.iter()) {
            a.set(b.get());
        }
        Found { persistent: self.persistent.clone(), built: self.built.clone(), recent }
    }
}

impl Drop for Found {
    fn drop(&mut self) {
        self.clear();
    }
}

/// Whether `env` (borrowed) is an `Environment` in its public scope (`isExporting`).
pub(super) fn exporting(env: O) -> bool {
    unsafe { ctor_num_objs(env) == 8 && *ctor_scalar(env, 8, 0) != 0 }
}

/// Constant `n` in the public environment (Lean's `addDecl` exports): absent when private, an axiom when its value is
/// not exposed (a theorem, or a definition elaborated outside the public scope).
fn public_constant<C: Core>(h: &mut H<C>, n: Name) -> Option<O> {
    let viewing = h.elab_held().m.suspend_branch_view();
    let o = indexed_public_constant(h, n);
    h.elab_held().m.resume_branch_view(viewing);
    o
}

/// `public_constant` as the constant index has it (`constant_info`).
fn indexed_public_constant<C: Core>(h: &mut H<C>, n: Name) -> Option<O> {
    let m = &h.elab_ref().m;
    if !m.contains_public(n) {
        return None;
    }
    if !h.exts.preliminary_consts.is_empty()
        && let Some(i) = m.env().index_of(n)
        && let Some((c, export)) = h.exts.preliminary_consts.get(&i)
    {
        if matches!(export, Exported::AsIs) { return Some(c.0); }
        if let Some(&o) = h.exts.public_axioms.get(&n.0) { return Some(o); }
        let c = m.find(n)?.exported_axiom();
        let o = encode_constant_info(h, &c);
        h.exts.public_axioms.insert(n.0, o);
        return Some(o);
    }
    if !m.find(n)?.has_value() || m.has_exposed_body(n) {
        return constant_info(h, n);
    }
    if let Some(&o) = h.exts.public_axioms.get(&n.0) {
        return Some(o);
    }
    let c = h.elab_held().m.find(n)?.exported_axiom();
    let o = encode_constant_info(h, &c);
    h.exts.public_axioms.insert(n.0, o);
    Some(o)
}

/// The constant `name` of `env` (both borrowed), an `Option ConstantInfo`.
fn find_constant<C: Core>(rt: &mut Rt<H<C>>, env: O, name: O) -> R<O> {
    find_form(rt, env, name, Form::Info)
}
lean_rt::prim! {
    /// `Environment.find? (env) (n) (skipRealize)`.
    fn find[C: Core](rt: H<C>, env: Obj, name: Obj, skip_realize: u8) -> Obj {
        if !engine_environment(env.borrow().raw()) {
            return owned(rt.fallback(&[env.borrow().raw() as u64, name.borrow().raw() as u64, skip_realize as u64]));
        }
        Ok(unsafe { Obj::from_raw(find_constant(rt, env.borrow().raw(), name.borrow().raw())?) })
    }
}
lean_rt::prim! {
    /// `Kernel.Environment.find? (env) (n)`.
    fn kernel_find[C: Core](rt: H<C>, env: Obj, name: Obj) -> Obj {
        if !engine_environment(env.borrow().raw()) {
            return owned(rt.fallback(&[env.borrow().raw() as u64, name.borrow().raw() as u64]));
        }
        let env = env.borrow().raw();
        let name = name.borrow().raw();
        let n = native_name(&mut rt.host, name);
        let has_extra = extra_constant(env_constants(env), n).is_some();
        let checked = if has_extra {
            None
        } else {
            in_environments_view(rt, |rt| realize::with_environment(rt, env, |rt| {
                if hidden(rt, env, n) || rt.elab().m.find_kernel(n).is_none() { return Ok(None); }
                let replacement = rt.elab().m.checked_kernel_replacement(n).map_err(|e| lean_rt::interp::Trap(format!("{e:?}")))?;
                if let Some(c) = replacement {
                    return Ok(Some(c.map_or_else(|| bx(0), |c| some(encode_constant_info(&mut rt.host, &c)))));
                }
                let Some(i) = rt.elab().m.env().index_of(n) else { return Ok(None) };
                if !rt.host.exts.preliminary_consts.contains_key(&i) { return Ok(None); }
                let c = rt.elab().m.find_kernel(n).unwrap().clone();
                Ok(Some(some(encode_constant_info(&mut rt.host, &c))))
            }))?
        };
        if let Some(checked) = checked { return Ok(unsafe { Obj::from_raw(checked) }); }
        Ok(unsafe { Obj::from_raw(find_constant(rt, env, name)?) })
    }
}
/// The `ConstantVal` of a `ConstantInfo` (borrowed).
fn constant_val(ci: O) -> O {
    unsafe {
        let val = ctor_get(ci, 0);
        if !is_scalar(val) && tag(val) == EXTERNAL {
            *((val as *const u8).add(lean_rt::layout::EXTERNAL_FIELDS as usize) as *const O)
        } else {
            ctor_get(val, 0)
        }
    }
}
/// `findConstVal? (env) (n)` (both borrowed): an `Option ConstantVal`.
pub(super) fn find_const_val_in<C: Core>(rt: &mut Rt<H<C>>, env: O, name: O) -> R<O> {
    find_form(rt, env, name, Form::Val)
}
lean_rt::prim! {
    fn find_const_val[C: Core](rt: H<C>, env: Obj, name: Obj, skip_realize: u8) -> Obj {
        if !engine_environment(env.borrow().raw()) {
            return owned(rt.fallback(&[env.borrow().raw() as u64, name.borrow().raw() as u64, skip_realize as u64]));
        }
        Ok(unsafe { Obj::from_raw(find_const_val_in(rt, env.borrow().raw(), name.borrow().raw())?) })
    }
}
lean_rt::prim! {
    fn find_task[C: Core](rt: H<C>, env: Obj, name: Obj, skip_realize: u8) -> Obj {
        if !engine_environment(env.borrow().raw()) {
            return owned(rt.fallback(&[env.borrow().raw() as u64, name.borrow().raw() as u64, skip_realize as u64]));
        }
        let _meter = super::meters::enter(super::meters::Kind::Environment);
        let r = find_constant(rt, env.borrow().raw(), name.borrow().raw())?;
        Ok(unsafe { Obj::from_raw(completed_task(r, rt.tasks.owner_id())) })
    }
}
lean_rt::prim! {
    /// `findAsync?`: an `AsyncConstantInfo` { name, sig, constInfo; kind } with finished tasks.
    fn find_async[C: Core](rt: H<C>, env: Obj, name: Obj, skip_realize: u8) -> Obj {
        if !engine_environment(env.borrow().raw()) {
            return owned(rt.fallback(&[env.borrow().raw() as u64, name.borrow().raw() as u64, skip_realize as u64]));
        }
        Ok(unsafe { Obj::from_raw(find_form(rt, env.borrow().raw(), name.borrow().raw(), Form::Async)?) })
    }
}
/// The `AsyncConstantInfo` of `constant`, with finished tasks.
fn async_constant_info(owner: usize, constant: &Constant) -> O {
    let c = constant.0;
    let kind = info_kind(c);
    let name = unsafe { ctor_get(constant_val(c), 0) };
    for x in [constant_val(c), c, name] {
        inc(x);
    }
    let (sig, ci) = unsafe { (completed_task(constant_val(c), owner), completed_task(c, owner)) };
    let o = mk(0, &[name, sig, ci], 1);
    unsafe { *ctor_scalar(o, 3, 0) = kind as u8 };
    o
}

/// Lean's `ConstantKind` of a `ConstantInfo` constructor.
fn info_kind(c: O) -> usize {
    match unsafe { tag(c) } {
        1 => 0,
        2 => 1,
        0 => 2,
        3 => 3,
        4 => 4,
        5 => 5,
        6 => 6,
        _ => 7,
    }
}

/// Lean's `ConstantKind` tags, independently of a constant's exported form.
fn constant_kind(kind: &Kind) -> usize {
    match kind {
        Kind::Def { .. } => 0,
        Kind::Thm { .. } => 1,
        Kind::Axiom => 2,
        Kind::Opaque { .. } => 3,
        Kind::Quot(_) => 4,
        Kind::Induct { .. } => 5,
        Kind::Ctor { .. } => 6,
        Kind::Rec { .. } => 7,
    }
}

lean_rt::prim! {
    /// `getOriginalConstKind?`: source imports retain their original declarations in the engine, even when their
    /// visible form is an axiom. Other declarations use Lean's extension lookup and asynchronous-kind query.
    fn original_kind[C: Core](rt: H<C>, env: Obj, name: Obj) -> Obj {
        if !engine_environment(env.borrow().raw()) {
            return owned(rt.fallback(&[env.borrow().raw() as u64, name.borrow().raw() as u64]));
        }
        let e = env.borrow().raw();
        owned(realize::with_environment(rt, e, |rt| original_kind_active(rt, env, name)))
    }
}

fn original_kind_active<C: Core>(rt: &mut Rt<H<C>>, env_arg: Obj, name: Obj) -> R<u64> {
    let env = env_arg.borrow().raw();
    check_env(env)?;
    let n = native_name(&mut rt.host, name.borrow().raw());
    let consts = env_constants(env);
    if let Some(visible) = retired_constant(rt, consts, n, exporting(env)) {
        let original = visible.and_then(|_| retired_constant(rt, consts, n, false).flatten());
        return Ok(original.map_or(bx(0), |c| some(bx(info_kind(c)))) as u64);
    }
    if hidden(rt, env, n) {
        return Ok(bx(0) as u64);
    }
    let m = &rt.elab().m;
    let Some(visible) = m.find(n) else { return Ok(bx(0) as u64) };
    let visible_kind = constant_kind(&visible.kind);
    // A current auxiliary can shadow the hidden stock target; its kind comes only from the auxiliary.
    if m.is_hidden(n) {
        return Ok(some(bx(visible_kind)) as u64);
    }
    if matches!(visible.kind, Kind::Axiom)
        && let Some(original) = m.env().get(m.st_ref(), n)
    {
        let kind = constant_kind(&original.kind);
        if kind != visible_kind {
            return Ok(some(bx(kind)) as u64);
        }
    }
    // Lean's own query, which consumes both arguments.
    rt.call_ir(rt.host.fns.original_kind, &[env_arg.into_raw() as u64, name.into_raw() as u64])
}
#[inline]
fn arg_obj(x: u64) -> O { x as O }

/// The index of the engine's constant map (`Kernel.Environment.constants`, borrowed) among the arguments `a`
/// of a specialization of an `SMap` function: `None` for another map.
fn constants_arg_index<C: Core>(rt: &Rt<H<C>>, a: &[u64]) -> Option<usize> {
    let h = rt.fns[rt.current() as usize].head.as_ref()?;
    h.params.iter().zip(a).position(|(p, &x)| {
        let o = arg_obj(x);
        p.ty.is_obj() && !is_scalar(o) && unsafe { tag(o) == EXTERNAL && external_kind(o) == K_CONSTS }
    })
}
/// The engine's constant map (`Kernel.Environment.constants`, borrowed) among the arguments `a` of a specialization
/// of an `SMap` function, with the argument after it, the key: `None` for another map.
fn constants_arg<C: Core>(rt: &Rt<H<C>>, a: &[u64]) -> Option<(O, O)> {
    let i = constants_arg_index(rt, a)?;
    Some((arg_obj(a[i]), arg_obj(*a.get(i + 1)?)))
}
/// The constant `key` (a Lean name, borrowed) in the constant map `consts`: none that Lean code added after the map.
fn constants_find<C: Core>(rt: &mut Rt<H<C>>, consts: O, key: O) -> R<Option<Constant>> {
    realize::with_constants(rt, consts, |rt| Ok(constants_find_active(rt, consts, key).map(Constant::retain)))
}

fn constants_find_active<C: Core>(rt: &mut Rt<H<C>>, consts: O, key: O) -> Option<O> {
    let n = native_name(&mut rt.host, key);
    constant_at(rt, consts, n)
}

fn constant_at<C: Core>(rt: &mut Rt<H<C>>, consts: O, n: Name) -> Option<O> {
    if let Some(ci) = retired_constant(rt, consts, n, false) { return ci; }
    if rt.host.exts.hidden_at(consts, n) {
        return None;
    }
    constant_info_in::<C, true>(&mut rt.host, n)
}
// `SMap.find? (m) (k)` and `SMap.find?' (m) (k)`, each specialization, on the engine's constant map.
fn smap_find<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    let Some((consts, key)) = constants_arg(rt, a) else { return rt.fallback(a) };
    Ok(match constants_find(rt, consts, key)? {
        Some(c) => {
            some(c.into_object()) as u64
        }
        None => bx(0) as u64,
    })
}
// `SMap.contains (m) (k)`, each specialization, on the engine's constant map.
fn smap_contains<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    let Some((consts, key)) = constants_arg(rt, a) else { return rt.fallback(a) };
    Ok(constants_find(rt, consts, key)?.is_some() as u64)
}
// `SMap.insert (m) (k) (v)` and `SMap.insert' (m) (k) (v)`, each specialization, on the engine's constant map:
// inserts into the handle's `extra` overlay without materializing `SMap.map₁` (`imported_constant_map`). It takes
// its arguments as the declaration does, so that another map's insert, which runs the IR, gets the map it owns.
fn smap_insert<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    let Some(i) = constants_arg_index(rt, a) else { return rt.fallback_given(a) };
    let (Some(&key), Some(&val)) = (a.get(i + 1), a.get(i + 2)) else { return rt.fallback_given(a) };
    let next = constants_insert(rt, arg_obj(a[i]), arg_obj(key), arg_obj(val));
    rt.release_given(a);
    Ok(next as u64)
}
// `_private.Lean.Environment.0.Lean.Kernel.Environment.add (env) (cinfo)` (`@[export lean_environment_add]`):
// inserts `cinfo` into `env.constants` lazily even when Lean inlines `SMap.insert`.
fn kernel_env_add<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    let (env, cinfo) = (arg_obj(a[0]), arg_obj(a[1]));
    if !engine_environment(env) {
        return rt.fallback(a);
    }
    let cv = constant_val(cinfo);
    let name = unsafe { ctor_get(cv, 0) };
    let next = constants_insert(rt, env_constants(env), name, cinfo);
    Ok(replace_field(env, 0, next) as u64)
}
lean_rt::prim! {
    /// `containsOnBranch (env) (n)`.
    fn is_imported[C: Core](rt: H<C>, env: Ref, name: Ref) -> u8 {
        if !engine_environment(env.raw()) {
            return Ok(rt.fallback(&[env.raw() as u64, name.raw() as u64])? as u8);
        }
        realize::with_environment(rt, env.raw(), |rt| Ok(contains_in(rt, env.raw(), name.raw())? as u8))
    }
}

lean_rt::prim! {
    fn is_imported_const[C: Core](rt: H<C>, env: Ref, name: Ref) -> u8 {
        if !engine_environment(env.raw()) {
            return Ok(rt.fallback(&[env.raw() as u64, name.raw() as u64])? as u8);
        }
        realize::with_environment(rt, env.raw(), |rt| Ok(lean_module_idx(rt, name.raw())?.is_some() as u8))
    }
}
lean_rt::prim! {
    /// `contains (env) (n) (skipRealize)`: with `skipRealize`, a constant realized on another branch is not contained.
    fn contains[C: Core](rt: H<C>, env: Obj, name: Obj, skip_realize: u8) -> u8 {
        if !engine_environment(env.borrow().raw()) {
            return Ok(rt.fallback(&[env.borrow().raw() as u64, name.borrow().raw() as u64, skip_realize as u64])? as u8);
        }
        Ok(environment_contains(rt, env.borrow().raw(), name.borrow().raw(), skip_realize & 1 != 0)? as u8)
    }
}

/// `Environment.contains` of `env` and `name` (both borrowed).
fn environment_contains<C: Core>(rt: &mut Rt<H<C>>, env: O, name: O, skip_realize: bool) -> R<u64> {
    in_environments_view(rt, |rt| environment_contains_in(rt, env, name, skip_realize))
}

fn environment_contains_in<C: Core>(rt: &mut Rt<H<C>>, env: O, name: O, skip_realize: bool) -> R<u64> {
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    if let Some(checked) = &rt.host.exts.checked_env
        && checked.object.0 == env && !checked.exporting
        && (checked.scope == 0 || checked.scope == rt.host.exts.realizations.active())
        && (!skip_realize || rt.elab().async_realized.is_empty())
        && !is_scalar(name)
        && rt.host.exts.found.contains(name)
    {
        return Ok(1);
    }
    realize::with_environment(rt, env, |rt| {
        let _meter = super::meters::enter(super::meters::Kind::Environment);
        if !skip_realize {
            if contains_any(rt, env, name)? == 1 { return Ok(1); }
            // `findAsyncConst?`'s `allRealizations`: a reserved name the module realized, on whichever branch and
            // whatever the environment exports, keyed on it or made by the realization of another key.
            let n = native_name(&mut rt.host, name);
            let e = rt.elab();
            return Ok((e.realization_of(n).is_some() && e.reserved_name(n).is_some()) as u64);
        }
        contains_in(rt, env, name)
    })
}
/// Whether the current branch has constant `name` (borrowed): not one an earlier declaration's asynchronous proof
/// realized and this branch did not realize again.
fn contains_in<C: Core>(rt: &mut Rt<H<C>>, env: O, name: O) -> R<u64> {
    let e = rt.elab();
    if !e.async_realized.is_empty() {
        let n = native_name(&mut rt.host, name);
        let e = rt.elab();
        if e.async_realized.contains(&n) && !e.branch_realized.contains(&n) {
            return Ok(0);
        }
    }
    contains_any(rt, env, name)
}
fn contains_any<C: Core>(rt: &mut Rt<H<C>>, env: O, name: O) -> R<u64> {
    // Holding the checked object prevents its address from being reused and keeps its shape immutable.
    if rt.host.exts.checked_env.as_ref().is_none_or(|checked| checked.object.0 != env) {
        check_env(env)?;
        rt.host.exts.checked_env = Some(CheckedEnvironment { object: State::retain(env),
            scope: realize::scope(env), exporting: exporting(env) });
    }
    let n = native_name(&mut rt.host, name);
    let consts = env_constants(env);
    if kernel_only_binding(rt, consts, n) {
        return Ok(0);
    }
    if let Some(value) = retired_constant(rt, consts, n, exporting(env)) {
        return Ok(value.is_some() as u64);
    }
    if exporting(env) {
        return Ok((!hidden(rt, env, n) && rt.elab().m.contains_public(n)) as u64);
    }
    if !is_scalar(name) && rt.host.exts.found.contains(name) { return Ok(1); }
    if rt.host.exts.added_at.contains_key(&n.0) {
        return Ok((!hidden(rt, env, n) && rt.elab().m.contains(n)) as u64);
    }
    // Only what is found is kept: `find` notes a miss of the hidden target, and an auxiliary declaration can make
    // a miss a hit.
    let found = rt.elab().m.contains(n);
    if found && !is_scalar(name) {
        rt.host.exts.found.insert(name);
    }
    Ok(found as u64)
}
// `getModuleIdxFor? (env) (declName)`: the module that declares a constant, by which Lean code finds the constant's
// entries in an extension's `importedEntries` (reducibility, `@[simp]`, equation lemmas...).
lean_rt::prim! {
    fn module_idx[C: Core](rt: H<C>, env: Ref, decl_name: Ref) -> Obj {
        if !engine_environment(env.raw()) {
            return owned(rt.fallback(&[env.raw() as u64, decl_name.raw() as u64]));
        }
        let _meter = super::meters::enter(super::meters::Kind::Environment);
        // In another branch of the module being elaborated, an imported constant's module is the module's answer.
        let id = realize::scope(env.raw());
        if id != 0 && rt.host.exts.realizations.active() != id && realize::context_module(rt, id) == rt.elab().module {
            check_env(env.raw())?;
            if let Some(k) = lean_module_idx(rt, decl_name.raw())? {
                return Ok(unsafe { Obj::from_raw(some(bx(k))) });
            }
        }
        realize::with_environment(rt, env.raw(), |rt| {
            let _meter = super::meters::enter(super::meters::Kind::Environment);
            check_env(env.raw())?;
            Ok(unsafe { Obj::from_raw(match lean_module_idx(rt, decl_name.raw())? {
                Some(k) => some(bx(k)),
                None => bx(0),
            }) })
        })
    }
}

/// The `ModuleIdx` of the module that declares constant `n` (a Lean name, borrowed) among the current module's
/// imports, as Lean's `getModuleIdxFor?` gives it: `None` for one of the current module.
/// What `lean_module_idx`'s answers depend on besides the name: the current module (its header and imports), the view's
/// build modules and the build modules' IR owners.
struct ModuleIdxMemo {
    module: Name,
    project: crate::shared::Shared<Vec<(ModuleId, bool)>>,
    owners_revision: usize,
    answers: FxHashMap<u32, Option<usize>>,
}

fn lean_module_idx<C: Core>(rt: &mut Rt<H<C>>, n: O) -> R<Option<usize>> {
    let module = rt.elab().module;
    let c = native_name(&mut rt.host, n);
    let exts = &mut rt.host.exts;
    if exts.module_idx_memo.as_ref().is_none_or(|m| m.module != module || m.owners_revision != exts.owners_revision
        || !crate::shared::Shared::ptr_eq(&m.project, &exts.project))
    {
        exts.module_idx_memo = Some(ModuleIdxMemo { module, project: exts.project.clone(), owners_revision: exts.owners_revision,
            answers: FxHashMap::default() });
    }
    if let Some(&r) = exts.module_idx_memo.as_ref().expect("the memo").answers.get(&c.0) { return Ok(r); }
    let r = module_idx_of(rt, module, n, c)?;
    rt.host.exts.module_idx_memo.as_mut().expect("the memo").answers.insert(c.0, r);
    Ok(r)
}

fn module_idx_of<C: Core>(rt: &mut Rt<H<C>>, module: Name, n: O, c: Name) -> R<Option<usize>> {
    imported(rt, module)?;
    // A constant: the position of the first of the module's imports, in its import order, that holds it
    // (`finalizeImport`'s `const2ModIdx.insertIfNew` over the imports' constants), which for a constant several
    // imports realized independently need not be the module that declared it first in the build.
    if rt.elab().m.module_of(c).is_some() {
        let holders = rt.elab().m.module_holders(c);
        let positions = &rt.host.exts.headers[&module.0].by_native_module;
        if let Some(p) = holders.iter().filter_map(|m| positions.get(m).copied()).min() { return Ok(Some(p)); }
    }
    // A name no import whose data the module loads has: the module whose IR declares it (`extraConstNames`), an
    // auxiliary declaration of the compiler, or a declaration of an import loaded for its IR only, whose IR data names
    // every declaration it compiled.
    match extra_owner(rt, n) {
        Some(i) => Ok(rt.host.exts.headers[&module.0].image_pos.get(&i).copied()),
        None => Ok(build_ir_owner(rt, module, n)),
    }
}

/// Where module `module`'s imports define function `f`, which compiled code of the module may call: the import whose
/// compiled code it is, as `getModuleIdxFor?` answers ([`module_idx_of`]: the holder of a declaration, the module
/// whose IR declares a function a compiler made); none when no import has `f`.
pub(crate) fn ir_definer<C: Core>(rt: &mut Rt<H<C>>, module: Name, f: Name) -> R<Option<Name>> {
    let n = lean_name(&mut rt.host, f);
    let Some(p) = module_idx_of(rt, module, n, f)? else { return Ok(None) };
    Ok(rt.host.exts.headers[&module.0].by_native_module.iter().find_map(|(&m, &k)| (k == p).then_some(m)))
}

/// The interface of leap's compiled code of function `f` of module `definer`, from that module's own IR (its `.ir`'s
/// counterpart, every declaration with its body), not an importer's view of it, which of a `module` imported at the
/// exported level holds bodiless externs: LeapMeta's `irSig`, and with `via` its `irVia`; none when it has no IR of `f`.
/// A module of this build's has its IR among the build's; one of the dependency set, in its image.
pub(crate) fn ir_head<C: Core>(rt: &mut Rt<H<C>>, definer: Name, f: Name, via: bool) -> R<Option<(String, Option<String>)>> {
    let name = lean_name(&mut rt.host, f);
    if let Some(d) = build_ir_decl(rt, name).map(State::retain) {
        let d = d.ref_handle().downcast::<lean_rt::views::IrDecl>().map_err(lean_rt::interp::Trap)?;
        let sig = lean_rt::calls::ir_sig(rt, d)?.borrow().as_str().to_owned();
        let via = if via { lean_rt::calls::ir_via(rt, d.to_owned())?.borrow().get().map(|v| v.as_str().to_owned()) } else { None };
        return Ok(Some((sig, via)));
    }
    let text = rt.elab().m.st_ref().names.display(definer).to_string();
    let Some(&i) = module_indices(rt).get(&text) else { return Ok(None) };
    let root = State::retain(rt.host.im.modules()[i].ir.root);
    let data = root.ref_handle().downcast::<lean_rt::views::ModuleData>().map_err(|e| Trap(format!("{text}'s IR: {e}")))?;
    let head = super::stock::ir_heads_at(rt, data, &[f])?.pop().flatten();
    Ok(head.map(|(sig, v)| (sig, if via { v } else { None })))
}

/// Whether `n` (a Lean name, borrowed) is a constant of one of the build's modules: one the elaborator has that no
/// image declares.
pub fn is_build_constant<C: Core>(rt: &mut Rt<H<C>>, n: O) -> bool {
    let c = native_name(&mut rt.host, n);
    match rt.elab().m.module_of(c) {
        Some(m) => {
            let m = rt.elab().m.st_ref().names.display(m);
            !module_indices(rt).contains_key(&m)
        }
        None => rt.elab().m.find(c).is_some(),
    }
}

/// Whether a native `Name` has a string component that makes dotted-string flattening ambiguous
/// (empty, containing `.`, or all ASCII digits).
fn has_ambiguous_dotted_component(names: &crate::name::Names, mut n: Name) -> bool {
    while !n.is_anon() {
        if let crate::name::Part::Str(sym) = names.part(n) {
            let s = names.sym_str(sym);
            if s.is_empty() || s.contains('.') || s.bytes().all(|b| b.is_ascii_digit()) {
                return true;
            }
        }
        n = names.prefix(n);
    }
    false
}

/// The position among module `module`'s imports of the first build module whose IR declares `n` (a Lean name,
/// borrowed).
fn build_ir_owner<C: Core>(rt: &mut Rt<H<C>>, module: Name, n: O) -> Option<usize> {
    if rt.host.exts.ir_owners.is_empty() && !rt.host.exts.has_unresolved_ir_unknown() {
        return None;
    }
    let key = ir_name_key_str(&lean_rt::name::name_string(n));
    if rt.host.exts.ir_owners.get(key).is_none() && rt.host.exts.has_unresolved_ir_unknown() {
        ensure_ir_for_name(rt, n, key, Some(module));
    }
    let owner_ids: Vec<ModuleId> = rt.host.exts.ir_owners.get(key)?.as_slice().to_vec();
    let mut candidates: Vec<(ModuleId, usize)> = Vec::with_capacity(owner_ids.len());
    for id in owner_ids {
        let m = rt.host.exts.module_name(id).to_string();
        let native = crate::meta::discr::parse_name(&mut rt.elab().m.st().names, &m);
        if let Some(&idx) = rt.host.exts.headers[&module.0].by_native_module.get(&native) {
            candidates.push((id, idx));
        }
    }
    if candidates.is_empty() {
        return None;
    }
    candidates.sort_unstable_by_key(|&(_, idx)| idx);
    let native_n = super::syntax::native_name(&mut rt.host, n);
    let ambiguous = has_ambiguous_dotted_component(&rt.elab().m.st_ref().names, native_n);
    for (id, idx) in candidates {
        if ambiguous {
            ensure_module_ir_by_id(rt, id);
        }
        if rt.host.exts.module_ir_entries.get(&id).is_some() {
            if find_ir_decl_in_module(rt, id, n).is_some() {
                return Some(idx);
            }
        } else {
            return Some(idx);
        }
    }
    None
}

/// Build the import caches that depend only on the images: by name, the image entry table of each
/// extension the images hold entries of. The build's zygote builds them before it forks, so that
/// the processes it forks for the modules inherit them instead of each building its own. Per-module
/// IR entries (`ir_entries`) stay lazy so unused IR sections are never faulted into the page cache.
pub fn build_image_caches<C: Core>(rt: &mut Rt<H<C>>) -> R<()> {
    // By name, for every extension the images hold entries of: one a module's header registers is registered only
    // in the lane that builds the module, at an index of its own.
    let names: Vec<String> = rt.host.im.entry_directory().map_err(|e| Trap(e.to_string()))?.keys().map(|n| n.to_string()).collect();
    for name in names {
        image_entry_table(rt, &name)?;
    }
    Ok(())
}

/// External objects standing for an artifact image's `ModuleData` at a level ([`artifact_module_data`]).
pub const K_MODULE_DATA: usize = 13;

/// A `ModuleData` at a level: its module, whether the level is the private one, its root (an artifact image's part,
/// or a build module's fields but its constants) and the fields made so far (null until made).
struct ModuleDataView {
    source: ModuleDataSource,
    private: bool,
    root: O,
    fields: [O; 5],
}

/// Where a `ModuleData`'s module comes from: an artifact image, by its index, or the build, by the module's name.
#[derive(Clone, Copy)]
enum ModuleDataSource { Image(usize), Build(Name) }

/// The `ModuleData` Lean code gets for artifact image `i` at the level imported (private or exported), `root` its
/// part: an external object whose fields are made on first projection ([`module_data_field`]), so that a module whose
/// Lean code reads no import's constants pays nothing for them. One per image and level, persistent.
fn artifact_module_data<C: Core>(rt: &mut Rt<H<C>>, i: usize, private: bool, root: O) -> O {
    if let Some(&o) = rt.host.exts.module_data_objects.get(&(i, private)) { return o; }
    let o = module_data_external(rt, ModuleDataSource::Image(i), private, root);
    rt.host.exts.module_data_objects.insert((i, private), o);
    o
}

/// A persistent `ModuleData` external object of `source` at level `private`, `root` its part.
fn module_data_external<C: Core>(rt: &mut Rt<H<C>>, source: ModuleDataSource, private: bool, root: O) -> O {
    let k = rt.host.exts.module_data_views.len();
    rt.host.exts.module_data_views.push(ModuleDataView { source, private, root, fields: [std::ptr::null_mut(); 5] });
    let o = unsafe { alloc_external_fields(K_MODULE_DATA, k, 0) };
    mark_persistent(o);
    o
}

/// Field `i` of the `ModuleData` external `o` (borrowed; [`artifact_module_data`]), made on first projection, as Lean's
/// `.olean` part has it, whichever module's Lean code reads it: its imports and entries, the names of the module's
/// constants at the part's level (those the part exports, in their exported form, every one at the private level) in
/// `mkModuleData`'s order (`Leap.moduleDataOrder`) with their `ConstantInfo`s, and its IR's auxiliary declarations
/// (`extraConstNames`).
pub(super) fn module_data_field<C: Core>(rt: &mut Rt<H<C>>, o: O, i: usize) -> R<O> {
    let k = unsafe { external_data(o) };
    let field = rt.host.exts.module_data_views[k].fields.get(i).copied().ok_or_else(|| Trap(format!("ModuleData field {i}")))?;
    if !field.is_null() { return Ok(field); }
    let ModuleDataView { source, private, root, .. } = rt.host.exts.module_data_views[k];
    let arr = lean_rt::prims::array::mk_array;
    let image = match source {
        ModuleDataSource::Image(image) => image,
        ModuleDataSource::Build(m) => {
            let field = match i {
                lean_rt::region::module_data::IMPORTS => {
                    let (_, imports) = rt.elab().m.module_imports(m).expect("a build module's imports");
                    let imports: Vec<O> = imports.iter().map(|&(i, public, all, meta)| {
                        let i = lean_name(&mut rt.host, i);
                        import_obj(i, all, public, meta)
                    }).collect();
                    arr(&imports)
                }
                lean_rt::region::module_data::CONST_NAMES => part_constant_names(rt, m, private)?,
                lean_rt::region::module_data::CONSTANTS => {
                    let names = module_data_field(rt, o, lean_rt::region::module_data::CONST_NAMES)?;
                    part_constant_infos(rt, m, private, names)
                }
                lean_rt::region::module_data::EXTRA_CONST_NAMES => empty_array_literal(),
                lean_rt::region::module_data::ENTRIES => {
                    let text = rt.elab().m.st_ref().names.display(m);
                    let mut entries = Vec::new();
                    if let Some(id) = rt.host.exts.module_names.ids.get(text.as_str()).copied() {
                        ensure_module_entries_by_id(rt, id);
                        ensure_module_cold_entries_by_id(rt, id);
                        let level = OLeanLevel::declaration(private) as usize;
                        let mut exts: Vec<(&str, O)> = Vec::new();
                        if let Some(parts) = rt.host.exts.module_entries.get(&id) {
                            exts.extend(parts[level].iter().map(|&(ext_id, es)| (rt.host.exts.ext_names.name(ext_id), es)));
                        }
                        if let Some(parts) = rt.host.exts.module_cold_entries.get(&id) {
                            exts.extend(parts[level].iter().map(|&(ext_id, es)| (rt.host.exts.ext_names.name(ext_id), es)));
                        }
                        exts.sort_unstable_by(|a, b| a.0.cmp(b.0));
                        for (ext, es) in exts {
                            inc(es);
                            entries.push(mk(0, &[lean_rt::images::mk_name(ext), es], 0));
                        }
                    }
                    arr(&entries)
                }
                _ => return Err(Trap(format!("ModuleData field {i}"))),
            };
            mark_persistent(field);
            rt.host.exts.module_data_views[k].fields[i] = field;
            unsafe { set_external_field(o, i, field) };
            return Ok(field);
        }
    };
    let field = match i {
        lean_rt::region::module_data::IMPORTS | lean_rt::region::module_data::ENTRIES => unsafe { ctor_get(root, i) },
        lean_rt::region::module_data::CONST_NAMES => {
            let module = image_module(rt, image);
            part_constant_names(rt, module, private)?
        }
        lean_rt::region::module_data::CONSTANTS => {
            let names = module_data_field(rt, o, lean_rt::region::module_data::CONST_NAMES)?;
            let module = image_module(rt, image);
            part_constant_infos(rt, module, private, names)
        }
        lean_rt::region::module_data::EXTRA_CONST_NAMES => {
            let extra = image_extra_names(rt, image);
            for &n in &extra { inc(n); }
            arr(&extra)
        }
        _ => return Err(Trap(format!("ModuleData field {i}"))),
    };
    mark_persistent(field);
    rt.host.exts.module_data_views[k].fields[i] = field;
    unsafe { set_external_field(o, i, field) };
    Ok(field)
}

/// Artifact image `image`'s module's constants as its part of level `private` holds them.
fn image_module<C: Core>(rt: &mut Rt<H<C>>, image: usize) -> Name {
    let text = lean_rt::name::name_string(rt.host.im.modules()[image].name);
    crate::meta::discr::parse_name(&mut rt.elab().m.st().names, &text)
}

/// `ModuleData.constNames` of module `m`'s part of level `private`: its constants as the part holds them, whoever
/// reads it ([`Core::module_part_constant_names`]), in `mkModuleData`'s order (`Leap.moduleDataOrder`), without
/// decoding any constant bodies or types. Owned.
fn part_constant_names<C: Core>(rt: &mut Rt<H<C>>, m: Name, private: bool) -> R<O> {
    let names: Vec<O> = rt.elab().m.module_part_constant_names(m, private).into_iter().map(|n| lean_name(&mut rt.host, n)).collect();
    let f = rt.find_str("Leap.moduleDataOrder").expect("Leap.moduleDataOrder");
    Ok(rt.call(f, &[lean_rt::prims::array::mk_array(&names) as u64, private as u64])? as O)
}

/// `ModuleData.constants` of module `m`'s part of level `private`, in the order of its names `names` (borrowed). Owned.
fn part_constant_infos<C: Core>(rt: &mut Rt<H<C>>, m: Name, private: bool, names: O) -> O {
    let forms: FxHashMap<Name, (usize, bool)> = {
        let e = &rt.elab().m;
        e.module_part_forms(m, private).into_iter().map(|(i, axiom)| (e.env().name_at(i), (i, axiom))).collect()
    };
    let objects: Vec<O> = (0..unsafe { array_size(names) }).map(|k| {
        let n = native_name(&mut rt.host, unsafe { array_get(names, k) });
        let (i, axiom) = forms[&n];
        State::retain(indexed_info(&mut rt.host, i, axiom)).into_object()
    }).collect();
    lean_rt::prims::array::mk_array(&objects)
}

/// `ModuleData.isModule` of the `ModuleData` external `o` (borrowed; [`artifact_module_data`]): its part's.
pub(super) fn module_data_is_module<C: Core>(rt: &mut Rt<H<C>>, o: O) -> u64 {
    let k = unsafe { external_data(o) };
    unsafe { *ctor_scalar(rt.host.exts.module_data_views[k].root, 5, 0) as u64 }
}

/// The image whose IR declares `n` (a Lean name, borrowed), an auxiliary declaration of the compiler, when it is not
/// a build module: the first in the images' order, as the runtime's directory of imported functions keeps a name's
/// first declaration. The directory and the declaration's address answer it, so that no image's IR is read for it.
fn extra_owner<C: Core>(rt: &mut Rt<H<C>>, n: O) -> Option<usize> {
    if let Some(&i) = rt.host.exts.extra_owners.get(&NameKey(n)) { return Some(i); }
    let id = rt.find(n)? as usize;
    let fun = &rt.fns[id];
    let (name, declaration) = (fun.name, fun.head.as_ref()?.source() as usize);
    if rt.host.exts.ir_regions.is_empty() {
        let mut regions: Vec<_> = rt.host.im.modules().iter().enumerate()
            .flat_map(|(i, m)| [Some(m.ir), m.ir_sig].into_iter().flatten().map(move |r| (r.begin, r.begin + r.size, i)))
            .collect();
        regions.sort_unstable();
        rt.host.exts.ir_regions = regions;
    }
    let regions = &rt.host.exts.ir_regions;
    let &(_, end, i) = regions.get(regions.partition_point(|r| r.0 <= declaration).checked_sub(1)?)?;
    if declaration >= end || super::is_build_module(&lean_rt::name::name_string(rt.host.im.modules()[i].name)) { return None; }
    // The function's name is the image's, persistent: the record outlives the borrowed `n`.
    rt.host.exts.extra_owners.insert(NameKey(name.raw()), i);
    Some(i)
}

/// The auxiliary declarations of the compiler image `i`'s IR has (`ModuleData.extraConstNames`), in order, borrowed. An
/// artifact's IR has no `extraConstNames`: its declarations without a constant of the environment are those.
fn image_extra_names<C: Core>(rt: &mut Rt<H<C>>, i: usize) -> Vec<O> {
    if super::artifact_ir(&lean_rt::name::name_string(rt.host.im.modules()[i].name)) {
        let Some(decls) = rt.host.im.ir_extension_entry("Lean.IR.declMapExt", i).ok().flatten() else { return Vec::new() };
        return auxiliary_ir_names(rt, decls);
    }
    let ir = rt.host.im.modules()[i].ir.root;
    let names = unsafe { ctor_get(ir, lean_rt::region::module_data::EXTRA_CONST_NAMES) };
    (0..unsafe { array_size(names) }).map(|k| unsafe { array_get(names, k) }).collect()
}

/// The names of the IR declarations `decls` (`declMapExt` entries, borrowed) without a constant of the environment, in
/// order, borrowed. A name the native name table lacks has no constant, so the test adds none of them to the table.
fn auxiliary_ir_names<C: Core>(rt: &mut Rt<H<C>>, decls: O) -> Vec<O> {
    (0..unsafe { array_size(decls) }).map(|k| unsafe { ctor_get(array_get(decls, k), 0) })
        .filter(|&n| {
            super::syntax::known_native_name(&mut rt.host, n).is_none_or(|native| rt.elab().m.env().index_of(native).is_none())
        })
        .collect()
}

/// `Environment.const2ModIdx` of module `module`'s imports (owned by the cache), as Lean's `finalizeImport` builds it,
/// for Lean code that reads the map itself rather than asking it about a name (`modules_contains`).
pub(super) fn imported_const2modidx<C: Core>(rt: &mut Rt<H<C>>) -> R<O> {
    let module = rt.elab().module;
    if let Some((m, map)) = &rt.host.exts.imported_const2modidx && *m == module.0 {
        return Ok(map.0);
    }
    let map = module_const2modidx(rt)?;
    let o = map.0;
    rt.host.exts.imported_const2modidx = Some((module.0, map));
    Ok(o)
}

/// `Kernel.Environment.const2ModIdx` of the environment whose module handle is `modules` (borrowed, `K_MODULES`): an
/// import root's from its context, which keeps it, wherever Lean code projects it; the build module's otherwise.
pub(super) fn handle_const2modidx<C: Core>(rt: &mut Rt<H<C>>, modules: O) -> R<O> {
    match realize::modules_scope(modules) {
        0 => imported_const2modidx(rt),
        id => realize::context_const2modidx(rt, id),
    }
}

/// `Environment.const2ModIdx` of the current module's imports, as Lean's `finalizeImport` builds it.
pub(super) fn module_const2modidx<C: Core>(rt: &mut Rt<H<C>>) -> R<State> {
    let module = rt.elab().module;
    import_work(rt, |rt| -> R<State> {
        let header = header(rt, module)?;
        // `EnvironmentHeader.moduleData`, its seventh field.
        let data = unsafe { ctor_get(header.0, 6) };
        // Each module's `extraConstNames`, at its position.
        let srcs: Vec<Src> = imported(rt, module)?.srcs.iter().map(|s| s.0).collect();
        let extra: Vec<O> = srcs.into_iter().map(|src| {
            let names = match src {
                Src::Image(i) => image_extra_names(rt, i as usize),
                Src::Build(m) => {
                    let m = rt.elab().m.st_ref().names.display(m).to_string();
                    match module_ir_entries(rt, &m, "Lean.IR.declMapExt") {
                        Some(decls) => auxiliary_ir_names(rt, decls),
                        None => Vec::new(),
                    }
                }
            };
            for &n in &names { inc(n); }
            lean_rt::prims::array::mk_array(&names)
        }).collect();
        let extra = State(lean_rt::prims::array::mk_array(&extra));
        let f = rt.find_str("Leap.importedConst2ModIdx").expect("Leap.importedConst2ModIdx");
        Ok(State(rt.call_borrowing(f, &[data as u64, extra.0 as u64])? as O))
    })
}

/// Build the indexed public/private views of an extension from its immutable sparse directory.
fn image_entry_table<C: Core>(rt: &mut Rt<H<C>>, name: &str) -> R<ImageEntryTable> {
    let slot = rt.host.exts.image_entry_tables.entry(name.to_string());
    match slot {
        std::collections::hash_map::Entry::Occupied(e) => Ok(e.get().clone()),
        std::collections::hash_map::Entry::Vacant(e) => {
            let mut table = vec![[std::ptr::null_mut(); 2]; rt.host.im.modules().len()];
            let mut present = Vec::new();
            for &(module, arrays) in rt.host.im.extension_entries(name).map_err(|e| lean_rt::interp::Trap(e.to_string()))? {
                table[module] = arrays;
                present.push(module);
            }
            Ok(e.insert(ImageEntryTable(table.into(), present.into())).clone())
        }
    }
}

/// An image's declarations at the level visible in the current environment.
fn visible_image_entries<C: Core>(rt: &Rt<H<C>>, module: usize, table: &ImageEntryTable) -> Option<O> {
    let private = match &rt.host.exts.visible {
        None => true,
        Some(v) => *v.get(&module)?,
    };
    table.get(module, private)
}

/// An IR image's imported entries are indexed in `Images::ir_entry_directory()` (cached in
/// `olean-entries.bin`) so querying extensions absent from `Section::Ir` faults zero IR pages.
fn ir_entries<C: Core>(rt: &Rt<H<C>>, module: usize, name: &str) -> Option<O> {
    rt.host.im.ir_extension_entry(name, module).ok().flatten()
}

/// The identity of the records log of module `module`: its length and the revision that made it.
fn record_key(module: &str) -> super::RecordKey {
    super::RECORDS.with(|records| records.borrow().get(module).map_or_else(Default::default, |log| log.key))
}

fn ensure_import_layers<C: Core>(rt: &mut Rt<H<C>>) {
    if rt.host.exts.layers_ready {
        return;
    }
    let mut layer = 0;
    for i in 0..rt.host.im.modules().len() {
        let private = match &rt.host.exts.visible {
            Some(v) => match v.get(&i) { Some(&p) => p, None => continue },
            None => true,
        };
        layer = rt.host.exts.imports.extend(layer, ImportSource::Image(i, private));
    }
    rt.host.exts.dependency_layer = layer;
    rt.host.exts.layers_ready = true;
    // The build's modules the current one imports, by the entries each exported when it ended.
    let mut layer = rt.host.exts.dependency_layer;
    for (module, private) in imported_project(rt) {
        layer = rt.host.exts.imports.extend(layer, ImportSource::Entries(module, private));
    }
    rt.host.exts.entries_layer = layer;
    // Without a module view every image is imported, in the images' order.
    if rt.host.exts.order.is_empty() {
        (rt.host.exts.scoped_dependency_layer, rt.host.exts.scoped_entries_layer) =
            (rt.host.exts.dependency_layer, rt.host.exts.entries_layer);
        return;
    }
    let current = rt.host.exts.main_module;
    let (mut dependency, mut entries) = (0, 0);
    for (module, private) in rt.host.exts.order.clone().iter().copied() {
        let ls = &mut rt.host.exts.imports;
        if let Some(&i) = rt.host.exts.module_names.images[module.0 as usize].as_ref() {
            let source = ImportSource::Image(i, private);
            let d = dependency;
            dependency = ls.extend(d, source);
            entries = if entries == d { dependency } else { ls.extend(entries, source) };
            continue;
        }
        if Some(&module) != current.as_ref() { entries = rt.host.exts.imports.extend(entries, ImportSource::Entries(module, private)); }
    }
    (rt.host.exts.scoped_dependency_layer, rt.host.exts.scoped_entries_layer) = (dependency, entries);
}

/// The entries build module `module` exports to extension `name` at the private level or the exported one
/// (borrowed).
fn module_entries<C: Core>(rt: &mut Rt<H<C>>, module: ModuleId, private: bool, name: &str) -> O {
    let level = OLeanLevel::declaration(private);
    if is_cold_entry_ext(name)
        && let Some(es) = module_cold_entries_opt(rt, module, level, name)
    {
        return es.unwrap_or_else(empty_array_literal);
    }
    ensure_module_entries_by_id(rt, module);
    if let Some(ext_id) = rt.host.exts.ext_names.get(name)
        && let Some(es) = rt.host.exts.module_entries.get(&module)
            .and_then(|parts| lookup_entry_part(&parts[level as usize], ext_id))
    {
        return es;
    }
    if name == "Lean.IR.declMapExt" {
        let text = rt.host.exts.module_name(module).to_string();
        if let Some(es) = module_ir_entries(rt, &text, name) {
            return es;
        }
    }
    empty_array_literal()
}

/// The build modules of the view the current module imports, in the view's order, with whether it sees their
/// private parts.
fn imported_project<C: Core>(rt: &Rt<H<C>>) -> Vec<(ModuleId, bool)> {
    let current = rt.host.exts.main_module;
    rt.host.exts.project.iter().filter(|(m, _)| Some(m) != current.as_ref()).cloned().collect()
}
lean_rt::prim! {
    /// `false`: kernel diagnostics are off.
    fn kernel_diag[C: Core](rt: H<C>, _env: Ref) -> u8 {
        Ok(0)
    }
}

lean_rt::prim! {
    /// Lean's `Kernel.whnf (env) (lctx) (e)` (`lean_kernel_whnf`): the kernel's weak head normal form of `e` in the
    /// local context `lctx`, or its exception.
    pub(super) fn kernel_whnf[C: Core](rt: H<C>, env: Obj, lctx: Obj, e: Obj) -> Obj {
        owned(kernel_query(rt, &[env.borrow().raw() as u64, lctx.borrow().raw() as u64, e.borrow().raw() as u64], crate::kernel::Op::Whnf))
    }
}

lean_rt::prim! {
    /// Lean's `Kernel.isDefEq (env) (lctx) (a) (b)` (`lean_kernel_is_def_eq`): whether the kernel finds `a` and `b`
    /// definitionally equal in the local context `lctx`, or its exception.
    pub(super) fn kernel_is_def_eq[C: Core](rt: H<C>, env: Obj, lctx: Obj, a: Obj, b: Obj) -> Obj {
        owned(kernel_query(rt, &[env.borrow().raw() as u64, lctx.borrow().raw() as u64, a.borrow().raw() as u64, b.borrow().raw() as u64], crate::kernel::Op::IsDefEq))
    }
}

enum KernelRefusal {
    Engine(crate::meta::Ex),
    WideProjection(crate::expr::Expr),
}

fn kernel_refusal<C: Core>(rt: &mut Rt<H<C>>, lctx: O, refusal: KernelRefusal) -> R<u64> {
    let ex = match refusal {
        KernelRefusal::Engine(e) => {
            let text = super::messages::ex_text(rt, &e);
            let report = rt.elab().m.take_kernel_report();
            super::kernel_exception::exception_object(rt, report.as_ref(), &text)?
        }
        KernelRefusal::WideProjection(e) => {
            let projection = expr(&mut rt.host, e);
            super::kernel_exception::invalid_projection(rt, lctx, projection.borrow().raw())?
        }
    };
    Ok(mk(0, &[ex], 0) as u64)
}

/// Expose a projection under head beta/zeta and annotations without evaluating its operand.
fn expose_query_head<C: Core>(m: &mut C, mut e: crate::expr::Expr) -> crate::meta::R<crate::expr::Expr> {
    use crate::expr::E;
    loop {
        if !m.tick() {
            return Err(m.limit_error("type checker: whnf"));
        }
        let (head, args) = m.st_ref().app_args(e);
        let next = if args.is_empty() {
            match m.st_ref().get(head) {
                E::Let(_, _, value, body, _) => m.st().instantiate1(body, value),
                E::MData(_, body) => body,
                _ => e,
            }
        } else {
            m.st().beta_zeta(head, &args)
        };
        if next == e {
            return Ok(e);
        }
        e = next;
    }
}

/// Indices outside the kernel's field-index type cannot reduce or typecheck. Handle
/// syntactically stuck heads and structural equality before sending queries to the kernel.
fn query_projection<C: Core>(m: &mut C, terms: &mut [crate::expr::Expr], op: crate::kernel::Op) -> Option<Result<crate::kernel::Answer, KernelRefusal>> {
    use crate::expr::{E, ProjIndex};
    use crate::kernel::{Answer, Op};
    if !terms.iter().any(|&e| m.st_ref().ex.has_wide_projection(e)) {
        return None;
    }
    let same = |m: &C, terms: &[crate::expr::Expr]| {
        matches!(terms, &[a, b] if crate::meta::alpha_eq(m.st_ref(), a, b, &mut FxHashSet::default()))
    };
    if matches!(op, Op::IsDefEq) && same(m, terms) {
        return Some(Ok(Answer::IsDefEq(true)));
    }
    for term in terms.iter_mut() {
        match expose_query_head(m, *term) {
            Ok(e) => *term = e,
            Err(e) => return Some(Err(KernelRefusal::Engine(e))),
        }
    }
    let first = terms.iter().find_map(|&e| m.st_ref().wide_projection(e))?;
    Some(match op {
        Op::Whnf if matches!(m.st_ref().get(m.st_ref().app_fn(terms[0])), E::Proj(_, ProjIndex::Big(_), _)) => {
            Ok(Answer::Whnf(terms[0]))
        }
        Op::Whnf if matches!(m.st_ref().get(terms[0]), E::Lam(..) | E::Pi(..)) => Ok(Answer::Whnf(terms[0])),
        Op::IsDefEq if same(m, terms) => Ok(Answer::IsDefEq(true)),
        _ => Err(KernelRefusal::WideProjection(first)),
    })
}

fn kernel_query<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], op: crate::kernel::Op) -> R<u64> {
    check_env(a[0] as O)?;
    drop(rt.elab().m.take_kernel_report());
    let n = op.arity();
    let saved = rt.elab().m.lctx();
    let result = (|| {
        let ctx = super::state::to_ctx(rt, unsafe { Ref::from_raw(a[1] as O) })?;
        rt.elab().m.set_lctx(ctx);
        let terms = (0..n).map(|i| super::handles::to_expr(&mut rt.host, unsafe { Ref::from_raw(a[2 + i] as O) })).collect::<R<Vec<_>>>()?;
        let mut terms: Vec<_> = terms.into_iter().map(|e| super::boundary::in_context(rt, e)).collect();
        if let Some(result) = query_projection(&mut rt.elab().m, &mut terms, op) {
            return Ok(result);
        }
        Ok(rt.elab().m.kernel_query(&terms, op).map_err(KernelRefusal::Engine))
    })();
    rt.elab().m.set_lctx(saved);
    Ok(match result? {
        Ok(crate::kernel::Answer::Whnf(e)) => mk(1, &[expr(&mut rt.host, e).into_raw()], 0) as u64,
        Ok(crate::kernel::Answer::IsDefEq(b)) => mk(1, &[bx(usize::from(b))], 0) as u64,
        Ok(crate::kernel::Answer::Checked) => return trap("kernel query: `Kernel.check` is `kernel_check`"),
        Err(e) => return kernel_refusal(rt, a[1] as O, e),
    })
}

lean_rt::prim! {
    /// `Kernel.check (env) (lctx) (e)`: the kernel's full check of `e`, with its type or the kernel's exception as a pure
    /// `Except` result.
    pub(super) fn kernel_check[C: Core](rt: H<C>, env: Obj, lctx: Obj, e: Obj) -> Obj {
        owned(kernel_check_in(rt, env.borrow().raw(), lctx.borrow().raw(), e.borrow().raw()))
    }
}

fn kernel_check_in<C: Core>(rt: &mut Rt<H<C>>, env: O, lctx: O, term: O) -> R<u64> {
    check_env(env)?;
    drop(rt.elab().m.take_kernel_report());
    let saved = rt.elab().m.lctx();
    let result = (|| {
        let ctx = super::state::to_ctx(rt, unsafe { Ref::from_raw(lctx) })?;
        rt.elab().m.set_lctx(ctx);
        let e = super::handles::to_expr(&mut rt.host, unsafe { Ref::from_raw(term) })?;
        // The term's free variable names, as the local context's declarations (`boundary::in_context`).
        let e = super::boundary::in_context(rt, e);
        let xs = rt.elab().m.ctx_fvars(ctx);
        let mut roots = vec![e];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(x) = roots.pop() {
            if !seen.insert(x) { continue }
            use crate::expr::E;
            match rt.elab().m.st_ref().get(x) {
                E::Const(n, _) | E::Proj(n, _, _) if hidden(rt, env, n) => return trap("kernel check: constant outside the supplied environment"),
                E::Proj(_, crate::expr::ProjIndex::Big(_), _) => return Ok(Err(KernelRefusal::WideProjection(x))),
                E::App(f, a) => roots.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => roots.extend([t, b]),
                E::Let(_, t, v, b, _) => roots.extend([t, v, b]),
                E::Proj(_, _, x) | E::MData(_, x) => roots.push(x),
                E::FVar(i) if xs.contains(&i) => {
                    let d = rt.elab().m.fdecl(i).clone();
                    roots.push(d.ty);
                    roots.extend(d.val);
                }
                _ => {}
            }
        }
        Ok(rt.elab().m.check_with_kernel(e).map_err(KernelRefusal::Engine))
    })();
    rt.elab().m.set_lctx(saved);
    if rt.trace_frames {
        eprintln!("[kernel] check {}", if result.is_ok() { "passed" } else { "rejected" });
    }
    Ok(match result? {
        Ok(ty) => mk(1, &[expr(&mut rt.host, ty).into_raw()], 0) as u64,
        Err(e) => return kernel_refusal(rt, lctx, e),
    })
}

// `replayConsts (dest oldEnv newEnv) (skipExisting) (world) : BaseIO Environment` (a `BaseIO` result, so not an
// `EST.Out`): `dest` at a new constants epoch that sees what `newEnv` sees and `oldEnv` does not, as Aesop's proof
// extraction carries the constants a rule application added (a realization among them) to the final environment.
lean_rt::prim! {
    fn replay_consts[C: Core](rt: H<C>, dest: Obj, old_env: Obj, new_env: Obj, _skip_existing: u8, _w: Erased) -> Obj {
        let (dest_raw, old, new) = (dest.borrow().raw(), old_env.borrow().raw(), new_env.borrow().raw());
        let exts = &rt.host.exts;
        let (dest_epoch, old_epoch, new_epoch) = (env_epoch(dest_raw), env_epoch(old), env_epoch(new));
        // An environment sees what its ancestors see.
        if exts.sees_epoch(old_epoch, new_epoch) || exts.sees_epoch(dest_epoch, new_epoch) {
            return Ok(dest);
        }
        let (old, new) = (env_constants(old), env_constants(new));
        let bindings = unsafe { &(*(external_data(new) as *const Constants)).bindings };
        let mut names: Vec<(usize, Name)> = bindings.iter()
            .filter(|&(&n, _)| exts.hidden_at(old, Name(n)))
            .filter_map(|(&n, b)| b.seen_by(&exts.epochs, new_epoch).map(|b| (b.epoch, Name(n)))).collect();
        if names.is_empty() {
            return Ok(dest);
        }
        names.sort_unstable();
        let names: Vec<Name> = names.into_iter().map(|(_, n)| n).collect();
        let module = rt.elab().module;
        let installations = installed(rt, names.iter().copied());
        let epoch = rt.host.exts.enter_constants_epoch(module, dest_epoch, &installations);
        // `replayKernel` runs each extension's `replay?` on the copied constants: the records of the realizations
        // among them are the result's (a map declaration extension's entries for those names, `congrKindsExt`'s
        // among them), at its epoch, which sees none of the layers holding them (`dest` does not see `new_env`).
        let realized: Vec<Name> = names.into_iter()
            .filter(|n| rt.elab().realized_by.get(n).is_some_and(|r| !r.records.is_empty())).collect();
        if !realized.is_empty() {
            let entered = super::layers::enter(rt);
            for n in realized {
                rt.elab().copy_realization_records(n);
            }
            if let Some(layer) = super::layers::leave(rt, entered) {
                bind_record_layer_at(rt, layer, epoch);
            }
        }
        Ok(unsafe { Obj::from_raw(with_epoch(rt, dest_raw, epoch)) })
    }
}

/// The index of an `EnvExtension` (borrowed).
fn ext_idx(ext: O) -> usize {
    unbx(unsafe { ctor_get(ext, 0) })
}

fn exts_version(exts: O) -> R<usize> {
    unsafe {
        if is_scalar(exts) || tag(exts) != EXTERNAL || external_kind(exts) != K_EXTS {
            return trap("extension states that are not the engine's");
        }
        Ok((*(external_data(exts) as *const Version)).index)
    }
}

/// The extensions of `indices` whose states environments `env0` and `env` (both borrowed) may read differently, decided
/// without building any (`state_of`'s cases). Both read one state when they read the same version at the same epoch,
/// or, for ordinary versions over the module's live states, when the versions hold the same state of the extension or
/// neither holds one of its own. Lean's own states, a frozen or checked version, the language server's frozen
/// versions, a realization's scope and retired records seen at another epoch count as different.
pub(super) fn differing_extension_states<C: Core>(rt: &mut Rt<H<C>>, env0: O, env: O, indices: &[usize]) -> R<Vec<usize>> {
    let (exts0, exts) = (env_exts(env0)?, env_exts(env)?);
    if lean_states(exts0) || lean_states(exts) { return Ok(indices.to_vec()); }
    let (v0, v) = (exts_version(exts0)?, exts_version(exts)?);
    let same_epoch = rt.host.exts.retired.is_empty() || env_epoch(env0) == env_epoch(env);
    if v == v0 && same_epoch { return Ok(Vec::new()); }
    sync_version(rt, v0)?;
    sync_version(rt, v)?;
    let special = |rt: &Rt<H<C>>, version: usize| version & (1 << 63) != 0
        || rt.host.exts.checked_views.contains_key(&version)
        || rt.host.exts.frozen_lsp_versions.contains(&version)
        || realize::extension_scope(rt, version) != 0;
    if !same_epoch || special(rt, v0) || special(rt, v) { return Ok(indices.to_vec()); }
    // A version holds the states set in it; one it does not hold, it reads from the module's live states (version 0).
    let at = |rt: &Rt<H<C>>, version: usize, index: usize| realize::version_state(rt, version, index)
        .or_else(|| rt.host.exts.base.get(&index).map(|state| state.0));
    Ok(indices.iter().copied().filter(|&i| at(rt, v, i) != at(rt, v0, i)).collect())
}

/// The persistent extensions (their names, as strings and owned Lean names) whose states environment `env` has
/// changed from those of `env0` (both borrowed).
pub(in crate::elab) fn changed_extensions<C: Core>(rt: &mut Rt<H<C>>, env0: O, env: O) -> R<Vec<(String, State, usize)>> {
    changed_extensions_with(rt, env0, env, realize::version_state)
}

/// The overlay compares the states a native callback reads, including the module's live roots.
pub(super) fn changed_overlay_extensions<C: Core>(rt: &mut Rt<H<C>>, env0: O, env: O) -> R<Vec<(String, State, usize)>> {
    changed_extensions_with(rt, env0, env, |rt, version, index| {
        if version == 0 {
            rt.host.exts.base.get(&index).map(|state| state.0)
        } else {
            realize::version_state(rt, version, index)
        }
    })
}

fn changed_extensions_with<C: Core>(
    rt: &mut Rt<H<C>>, env0: O, env: O, at: impl Fn(&Rt<H<C>>, usize, usize) -> Option<O>,
) -> R<Vec<(String, State, usize)>> {
    let (v0, v) = (exts_version(env_exts(env0)?)?, exts_version(env_exts(env)?)?);
    if v == v0 || v == 0 || v & (1 << 63) != 0 {
        return Ok(Vec::new());
    }
    let idxs: Vec<usize> = rt.host.exts.versions[v - 1].keys().copied().filter(|&i| at(rt, v, i) != at(rt, v0, i)).collect();
    if idxs.is_empty() { return Ok(Vec::new()); }
    let r = rt.call(rt.host.fns.pexts_ref, &[])? as O;
    let pexts = State::reference_value(r);
    let mut out = Vec::new();
    for k in 0..unsafe { array_size(pexts.0) } {
        let p = unsafe { array_get(pexts.0, k) };
        let i = ext_idx(unsafe { ctor_get(p, 0) });
        if idxs.contains(&i) {
            let n = unsafe { ctor_get(p, 1) };
            out.push((lean_rt::name::name_string(n), State::retain(n), i));
        }
    }
    Ok(out)
}

/// The extensions without a persistent part whose states differ between environments `env0` and `env` (borrowed).
pub fn changed_plain_extensions<C: Core>(rt: &mut Rt<H<C>>, env0: O, env: O) -> R<Vec<usize>> {
    let (v0, v) = (exts_version(env_exts(env0)?)?, exts_version(env_exts(env)?)?);
    if v == v0 || v == 0 || v & (1 << 63) != 0 {
        return Ok(Vec::new());
    }
    let at = |rt: &Rt<H<C>>, v: usize, i: usize| realize::version_state(rt, v, i);
    let idxs: Vec<usize> = rt.host.exts.versions[v - 1].keys().copied().filter(|&i| at(rt, v, i) != at(rt, v0, i)).collect();
    let mut out = Vec::new();
    for i in idxs {
        if persistent_ext(rt, i)?.is_none() {
            out.push(i);
        }
    }
    Ok(out)
}

/// The index of Lean's `auxLemmasExt`.
fn aux_lemmas_ext_index<C: Core>(rt: &mut Rt<H<C>>) -> R<usize> {
    let ext = State(rt.call(rt.host.fns.aux_lemma_cache[0], &[])? as O);
    Ok(ext_idx(ext.0))
}

/// `auxLemmasExt`'s module state at the start of a forked proof body ([`crate::elab::Elab::aux_lemma_cache_mark`]).
pub(crate) struct AuxLemmaMark {
    index: usize,
    state: Option<State>,
}

impl<C: Core> crate::elab::Elab<C> {
    /// The module's `auxLemmasExt` state as a forked proof body starts, which the body's end restores
    /// ([`Self::restore_aux_lemma_cache`]).
    pub(in crate::elab) fn aux_lemma_cache_mark(&mut self) -> Option<AuxLemmaMark> {
        if !super::Meta::<C>::loaded() { return None; }
        let mut meta = super::Meta::enter(self)?;
        let rt = &mut meta.rt;
        let index = aux_lemmas_ext_index(rt).unwrap_or_else(|e| panic!("meta layer: auxLemmasExt: {e:?}"));
        Some(AuxLemmaMark { index, state: rt.host.exts.base.get(&index).cloned() })
    }
    /// Lean's `auxLemmasExt` as it was at `mark`: what Lean code added to it in a forked proof body stays on the
    /// body's branch (`asyncMode := .local`), as the native elaborator's own auxiliary lemmas do.
    pub(in crate::elab) fn restore_aux_lemma_cache(&mut self, mark: AuxLemmaMark) {
        let Some(mut meta) = super::Meta::enter(self) else { return };
        let rt = &mut meta.rt;
        let result = match mark.state {
            Some(state) => install_state(rt, mark.index, state, "proof branch").map(drop),
            None => {
                rt.host.exts.base.remove(&mark.index);
                Ok(())
            }
        };
        drop(meta);
        result.unwrap_or_else(|e| panic!("meta layer: restoring auxLemmasExt: {e:?}"))
    }
    /// Enter the auxiliary lemma `name` the native elaborator made into the `auxLemmasExt` of the environment Lean
    /// code sees (the caller's in a Lean callback), so that Lean's `mkAuxLemma` finds it as it finds its own.
    pub(in crate::elab) fn share_aux_lemma(&mut self, name: Name, lparams: &[Name], ty: crate::expr::Expr, private: bool, defeq: bool) {
        if !super::Meta::<C>::loaded() { return; }
        let Some(mut meta) = super::Meta::enter(self) else { return };
        let rt = &mut meta.rt;
        let result = (|| -> R<()> {
            let module = rt.elab().module;
            let env = match rt.host.core_state.get() {
                Some(cell) => State::retain(unsafe { ctor_get(*cell_val(cell), 0) }),
                None => environment(rt, module)?,
            };
            let idx = aux_lemmas_ext_index(rt)?;
            let f = super::fun(rt, "Leap.addCachedAuxLemma");
            // `lean_name` lends a name the host keeps.
            let n = lean_name(&mut rt.host, name);
            let ps = State(lparams.iter().rev().fold(bx(0), |tail, &p| {
                let head = lean_name(&mut rt.host, p);
                inc(head);
                mk(1, &[head, tail], 0)
            }));
            let ty = State(expr(&mut rt.host, ty).into_raw());
            let env1 = State(rt.call_borrowing(f, &[env.0 as u64, n as u64, ps.0 as u64, ty.0 as u64, private as u64, defeq as u64])? as O);
            carry(rt, env1.0, &[idx])
        })();
        drop(meta);
        result.unwrap_or_else(|e| panic!("meta layer: auxLemmasExt entry: {e:?}"))
    }

    /// Look up a lemma created by Lean code in its current environment's `auxLemmasExt`.
    pub(in crate::elab) fn interpreted_aux_lemma(&mut self, ty: crate::expr::Expr, private: bool, defeq: bool) -> Option<Name> {
        if !super::Meta::<C>::loaded() { return None; }
        let mut meta = super::Meta::enter(self)?;
        let rt = &mut meta.rt;
        let result = (|| -> R<Option<Name>> {
            let [ext, lookup] = rt.host.fns.aux_lemma_cache;
            let ext = State(rt.call(ext, &[])? as O);
            let module = rt.elab().module;
            let env = environment(rt, module)?;
            let Some(state) = built_state(rt, ext.0, env.0)? else { return Ok(None) };
            let ty = State(expr(&mut rt.host, ty).into_raw());
            let name = State(rt.call_borrowing(lookup, &[state.0 as u64, ty.0 as u64, private as u64, defeq as u64])? as O);
            let n = native_name(&mut rt.host, name.0);
            Ok((n != Name::ANON).then_some(n))
        })();
        drop(meta);
        result.unwrap_or_else(|e| panic!("meta layer: lookup in auxLemmasExt: {e:?}"))
    }
}

/// The state of extension `ext` (an `EnvExtension`, borrowed) in environment `env`, when it has been built.
pub(super) fn built_state<C: Core>(rt: &mut Rt<H<C>>, ext: O, env: O) -> R<Option<State>> {
    let version = exts_version(env_exts(env)?)?;
    if !rt.host.exts.frozen_lsp_versions.is_empty() && rt.host.exts.frozen_lsp_versions.contains(&version) {
        let i = ext_idx(ext);
        if let Some(s) = rt.host.exts.versions[version - 1].get(&i) {
            return Ok(Some(s.clone()));
        }
        if record_taker(rt, i)?.is_none() {
            return Ok(rt.host.exts.import_states.get(&i).cloned());
        }
    }
    sync_version(rt, version)?;
    if version != 0 && let Some(s) = realize::version_state(rt, version, ext_idx(ext)) {
        return Ok(Some(State::retain(s)));
    }
    realize::with_environment(rt, env, |rt| built_state_active(rt, ext, env).map(|s| s.map(State::retain)))
}

/// The owned state of an environment extension in the caller's environment.
pub(super) fn built_state_view<C: Core>(rt: &mut Rt<H<C>>, ext: Ref, env: Ref) -> R<Option<Obj>> {
    Ok(built_state(rt, ext.raw(), env.raw())?.map(State::into_obj))
}

/// The built state of a `PersistentEnvExtension` in the caller's environment.
pub(super) fn built_persistent_state_view<C: Core>(rt: &mut Rt<H<C>>, ext: Ref, env: Ref) -> R<Option<Obj>> {
    let embedded = unsafe { Ref::from_raw(ctor_get(ext.raw(), 0)) };
    built_state_view(rt, embedded, env)
}

fn built_state_active<C: Core>(rt: &mut Rt<H<C>>, ext: O, env: O) -> R<Option<O>> {
    let exts = env_exts(env)?;
    let v = exts_version(exts)?;
    let i = ext_idx(ext);
    if let Some(s) = realize::version_state(rt, v, i)
    {
        return Ok(Some(s));
    }
    match rt.host.exts.base.get(&i).map(|s| s.0) {
        Some(s) => {
            let s = if pending_records(rt, i) {
                import_work(rt, |rt| catch_up(rt, i, s))?
            } else { s };
            scope_catch_up(rt, i, s).map(Some)
        }
        None => Ok(None),
    }
}

/// Imported states need updating only when this module has appended source records.
fn pending_records<C: Core>(rt: &mut Rt<H<C>>, i: usize) -> bool {
    let Some(&(_, taken)) = rt.host.exts.applied.get(&i) else { return false };
    let module = rt.elab().module;
    if rt.host.exts.record_module.as_ref().is_none_or(|(name, _)| *name != module) {
        let name = rt.elab().m.st_ref().names.display(module);
        rt.host.exts.record_module = Some((module, name));
    }
    super::last_record(&rt.host.exts.record_module.as_ref().expect("current module").1) > taken
}

/// Cross the declaration-lifetime boundary when a state enters the module map.
fn install_state<C: Core>(rt: &mut Rt<H<C>>, index: usize, input: State, path: &'static str) -> R<O> {
    if rt.host.exts.base.get(&index).is_some_and(|s| s.0 == input.0) {
        return Ok(input.0);
    }
    let prior = rt.host.exts.base.get(&index).cloned();
    let previous = prior.as_ref().map_or(bx(0), |s| s.0);
    let state = super::meters::publication(index, path, || realize::updated_state(rt, input.0, previous),
        |r| r.as_ref().is_ok_and(|(o, _)| *o == input.0))?.0;
    rt.host.exts.base.insert(index, State(state));
    Ok(state)
}

/// The cached state `s` of extension `i` with the records the current module has added since it was built, each
/// entry added as Lean's `PersistentEnvExtension.addEntry` adds it. Runs after `pending_records`, which names the
/// current module's record log.
fn catch_up<C: Core>(rt: &mut Rt<H<C>>, i: usize, s: O) -> R<O> {
    let Some(&(p, taken)) = rt.host.exts.applied.get(&i) else { return Ok(s) };
    let recs = super::records_after(&rt.host.exts.record_module.as_ref().expect("current module").1, taken);
    let Some(last) = recs.last().map(|r| r.id as usize) else { return Ok(s) };
    let module = rt.elab().module;
    let env_root = environment(rt, module)?;
    let env = env_root.0;
    // The state before the first record of a layer Lean code can still drop.
    let settled = rt.host.exts.settled_record_layer;
    if !rt.host.exts.layered_bases.contains_key(&i) && recs.iter().any(|r| r.layer > settled) {
        let seen = rt.host.exts.scope_seen.get(&i).copied().unwrap_or(0);
        rt.host.exts.layered_bases.insert(i, (State::retain(s), taken, seen));
    }
    let imported = unsafe { ctor_get(s, 0) };
    let mut st = unsafe { ctor_get(s, 1) };
    inc(st);
    let add = unsafe { ctor_get(p, 3) };
    for rec in &recs {
        let es = record_entries(rt, env, rec)?;
        for e in entries_of(es, unsafe { ctor_get(p, 1) }) {
            inc(e);
            inc(add);
            st = rt.apply(add, &[st, e])?;
        }
        dec(es);
    }
    let out = if st == unsafe { ctor_get(s, 1) } {
        dec(st);
        s
    } else {
        inc(imported);
        install_state(rt, i, State(mk(0, &[imported, st], 0)), "catch_up")?
    };
    rt.host.exts.applied.insert(i, (p, last));
    Ok(out)
}

/// Version `v`, an environment whose Lean code changed the states of some extensions, with the module's records logged
/// since it last took them: its own states of the extensions that take the module's records add their entries in
/// place, as the module's states do (`catch_up`). Native work that Lean code runs adds its records to the environment
/// the Lean code goes on with, as Lean's `modifyEnv` does. Every read of a version's states and every version made
/// from one takes them first, so a version holds each record once; a version takes only its own context's records.
fn sync_version<C: Core>(rt: &mut Rt<H<C>>, v: usize) -> R<()> {
    if v == 0 || v & (1 << 63) != 0 { return Ok(()); }
    let now = super::record_revision();
    let since = rt.host.exts.version_records[v - 1].earliest;
    if since >= now || rt.host.exts.version_scopes[v - 1] != rt.host.exts.realizations.active() { return Ok(()); }
    // The entries' constructors may read this version again.
    let marks = std::mem::replace(&mut rt.host.exts.version_records[v - 1], Marks::through(now));
    let mut undo = VersionUndo { version: v, marks: marks.clone(), states: Vec::new(), through: now };
    // The states of the extensions that take the module's records, each from the revision it holds them through.
    let indices: Vec<usize> = rt.host.exts.versions[v - 1].keys().copied().filter(|&i| marks.of(i) < now).collect();
    let mut held = Vec::new();
    let mut scoped = Vec::new();
    for i in indices {
        let Some((p, _)) = record_taker(rt, i)? else { continue };
        let mut through = marks.of(i);
        // A pinned state that is still the module's takes the records as the module's state: once, for every
        // diagnostic that pins it.
        let s = rt.host.exts.versions[v - 1][&i].0;
        if marks.is_behind(i) && rt.host.exts.base.get(&i).is_some_and(|b| b.0 == s)
            && rt.host.exts.applied.get(&i).is_some_and(|&(_, taken)| taken == through) && pending_records(rt, i) {
            let caught_up = State::retain(import_work(rt, |rt| catch_up(rt, i, s))?);
            undo.replaced(&rt.host.exts.versions[v - 1], i);
            rt.host.exts.versions[v - 1].insert(i, caught_up);
            through = rt.host.exts.applied[&i].1;
        } else if marks.is_behind(i) && let Some(c) = rt.host.exts.pinned_catch_ups.get(&i)
            && c.caught_up.0 == s && c.applied == Some(through) {
            // A pinned state with the scope changes it lacked, as the module's states took them: once, for every
            // diagnostic that pins it.
            if let Some((with_records, last)) = c.with_records.clone() {
                undo.replaced(&rt.host.exts.versions[v - 1], i);
                rt.host.exts.versions[v - 1].insert(i, with_records);
                through = last;
            }
            scoped.push((i, s));
        }
        if through < now { held.push((i, p, through)); }
    }
    let keep_scoped = |rt: &mut Rt<H<C>>, scoped: Vec<(usize, O)>| for (i, s) in scoped {
        let caught_up = rt.host.exts.versions[v - 1][&i].clone();
        if let Some(c) = rt.host.exts.pinned_catch_ups.get_mut(&i) && c.caught_up.0 == s { c.with_records = Some((caught_up, now)); }
    };
    if held.is_empty() {
        keep_scoped(rt, scoped);
        undo.keep(&mut rt.host.exts);
        return Ok(());
    }
    let module = rt.elab().module;
    let from = held.iter().map(|h| h.2).min().expect("an extension behind");
    let recs = super::records_after(&rt.elab().m.st_ref().names.display(module), from);
    let env_root = environment(rt, module)?;
    for rec in &recs {
        let es = State(record_entries(rt, env_root.0, rec)?);
        for (i, p, through) in &held {
            if rec.id as usize <= *through { continue; }
            let entries = entries_of(es.0, unsafe { ctor_get(*p, 1) });
            if entries.is_empty() { continue; }
            let s = rt.host.exts.versions[v - 1][i].clone();
            let add = unsafe { ctor_get(*p, 3) };
            let imported = unsafe { ctor_get(s.0, 0) };
            let mut st = unsafe { ctor_get(s.0, 1) };
            inc(st);
            for e in entries {
                inc(e);
                inc(add);
                st = rt.apply(add, &[st, e])?;
            }
            inc(imported);
            let s = realize::version_state_value(rt, v, mk(0, &[imported, st], 0))?;
            undo.replaced(&rt.host.exts.versions[v - 1], *i);
            rt.host.exts.versions[v - 1].insert(*i, State(s));
        }
    }
    keep_scoped(rt, scoped);
    undo.keep(&mut rt.host.exts);
    Ok(())
}

impl VersionUndo {
    /// Keep extension `i`'s state in `states` before its first replacement.
    fn replaced(&mut self, states: &ExtensionStates, i: usize) {
        if !self.states.iter().any(|&(j, _)| j == i) {
            self.states.push((i, states[&i].clone()));
        }
    }

    fn keep(self, exts: &mut Exts) {
        if !self.states.is_empty() { exts.version_undo.push(self); }
    }
}

/// Native backtracking removed the module's records from `from_id` on: the versions that took them in place go back to
/// their states before, and take the records still logged again when next read.
pub(super) fn rewind_versions(exts: &mut Exts, from_id: usize) {
    while exts.version_undo.last().is_some_and(|u| u.through >= from_id) {
        let u = exts.version_undo.pop().expect("an undo entry");
        for (i, s) in u.states {
            exts.versions[u.version - 1].insert(i, s);
        }
        exts.version_records[u.version - 1] = u.marks;
    }
}

/// Extension `i`'s `PersistentEnvExtension` and name when its states take the module's records (`decoded`).
/// The descriptor (borrowed) lives as long as the cache, which holds it: the registry of persistent extensions can
/// replace and release it.
fn record_taker<C: Core>(rt: &mut Rt<H<C>>, i: usize) -> R<Option<(O, std::rc::Rc<str>)>> {
    if let Some(known) = rt.host.exts.record_takers.get(&i) { return Ok(known.as_ref().map(|(p, name)| (p.0, name.clone()))); }
    let taker = match persistent_ext(rt, i)? {
        Some(p) => {
            let name = lean_rt::name::name_string(unsafe { ctor_get(p, 1) });
            (super::file_build() && decoded(rt, &name)?).then(|| (State::retain(p), std::rc::Rc::<str>::from(name)))
        }
        None => None,
    };
    let out = taker.as_ref().map(|(p, name)| (p.0, name.clone()));
    rt.host.exts.record_takers.insert(i, taker);
    Ok(out)
}

/// The entries (borrowed) of the extension named `name` (borrowed) among the `RecordEntry`s `es` (borrowed; an
/// extension's name and its entry), as the extension's state adds them.
fn entries_of(es: O, name: O) -> Vec<O> {
    let name = unsafe { Ref::from_raw(name) };
    (0..unsafe { array_size(es) }).map(|k| unsafe { array_get(es, k) })
        .filter(|&r| lean_rt::name::name_eq(unsafe { Ref::from_raw(ctor_get(r, 0)) }, name))
        .map(|r| unsafe { ctor_get(r, 1) })
        .collect()
}

/// The logged record's encoded entries, borrowed from the journal or the module's cache.
fn cached_record_entries(exts: &Exts, rec: &super::Logged) -> Option<O> {
    rec.lean_entries.get().map(|entries| entries.0).or_else(|| exts.record_entries.get(&rec.id).copied())
}

/// The logged record's entries (owned), encoding them in `env` when the cache has none.
fn record_entries<C: Core>(rt: &mut Rt<H<C>>, env: O, rec: &super::Logged) -> R<O> {
    if let Some(es) = cached_record_entries(&rt.host.exts, rec) {
        inc(es);
        return Ok(es);
    }
    let (es, made) = super::records::native(rt, super::boundary::lent(env), &rec.record)?;
    let es = es.into_raw();
    if made {
        inc(es);
        rt.host.exts.record_entries.insert(rec.id, es);
    }
    Ok(es)
}

/// The extension versions of environment `env` (borrowed), its own and its checked one, with the module's records
/// logged so far (`sync_version`).
pub(super) fn synced_versions<C: Core>(rt: &mut Rt<H<C>>, env: O) -> R<Vec<usize>> {
    let checked = State(checked_exts(rt, env)?);
    let mut versions = vec![exts_version(env_exts(env)?)?, exts_version(checked.0)?];
    versions.retain(|&v| v != 0 && v & (1 << 63) == 0);
    versions.dedup();
    for &v in &versions { sync_version(rt, v)?; }
    Ok(versions)
}

/// The versions `synced_versions` gave hold the records logged since: their entries are the Lean code's own, which
/// it made in them before its records were logged (`take_up_before_native`).
pub(super) fn hold_logged<C: Core>(rt: &mut Rt<H<C>>, versions: &[usize]) {
    let now = super::record_revision();
    for &v in versions { rt.host.exts.version_records[v - 1] = Marks::through(now); }
}

/// The `RecordEntry`s of the current module's records logged after revision `since` that the module's environment
/// holds, in order, and those of them whose records environment `env` (borrowed) holds (`holds_records`).
pub(super) fn recent_entries<C: Core>(rt: &mut Rt<H<C>>, since: usize, env: O) -> R<(State, State)> {
    let module = rt.elab().module;
    let name = rt.elab().m.st_ref().names.display(module).to_string();
    let env_root = environment(rt, module)?;
    // The records logged since that the module's environment holds: the log's, and the retired ones its epoch still
    // sees, which its states hold after the log's (`retired_view`).
    let seen = env_epoch(env_root.0);
    let exts = &rt.host.exts;
    let retired = exts.retired.iter()
        .filter(|r| r.record.id as usize > since && exts.sees_epoch(seen, r.epoch))
        .map(|r| r.record.clone());
    let recs: Vec<std::rc::Rc<super::Logged>> = super::records_after(&name, since).into_iter().chain(retired).collect();
    let (mut all, mut held) = (Vec::new(), Vec::new());
    if !recs.is_empty() {
        let holds = holds_records(rt, env, &name, since)?;
        for rec in &recs {
            let es = State(record_entries(rt, env_root.0, rec)?);
            for k in 0..unsafe { array_size(es.0) } {
                let e = unsafe { array_get(es.0, k) };
                inc(e);
                all.push(e);
                if holds(rec.id, e) {
                    inc(e);
                    held.push(e);
                }
            }
        }
    }
    let array = lean_rt::prims::array::mk_array;
    Ok((State(array(&all)), State(array(&held))))
}

/// Which `RecordEntry`s of module `module`'s records logged after revision `since` environment `env` (borrowed) holds,
/// by record id and entry (borrowed): a version of the running context holds those through the revisions of its
/// states (`sync_version`), and a frozen environment of another context (a message's, a saved branch's) those of that
/// context's log when it was frozen.
fn holds_records<C: Core>(rt: &mut Rt<H<C>>, env: O, module: &str, since: usize) -> R<impl Fn(u64, O) -> bool + use<C>> {
    let v = exts_version(env_exts(env)?)?;
    let frozen = v & realize::FROZEN != 0 && v & !realize::FROZEN != rt.host.exts.realizations.active();
    let ids: Option<rustc_hash::FxHashSet<u64>> = frozen.then(|| realize::context_record_ids(rt, v & !realize::FROZEN, module, since));
    let marks = if v == 0 || v & realize::FROZEN != 0 { Marks::through(usize::MAX) } else {
        sync_version(rt, v)?;
        rt.host.exts.version_records[v - 1].clone()
    };
    // The extensions whose states hold the module's records through a revision of their own, by name.
    let mut behind = FxHashMap::default();
    for (&i, &through) in marks.behind.iter().flat_map(|b| b.iter()) {
        if let Some((_, name)) = record_taker(rt, i)? { behind.insert(name, through); }
    }
    Ok(move |id: u64, e: O| match &ids {
        Some(ids) => ids.contains(&id),
        None if behind.is_empty() => id as usize <= marks.all,
        None => id as usize <= behind.get(lean_rt::name::name_string(unsafe { ctor_get(e, 0) }).as_str()).copied().unwrap_or(marks.all),
    })
}

/// A saved journal owns the Lean objects that cannot be reconstructed from a native record.
pub(super) fn retain_record_entries<C: Core>(rt: &mut Rt<H<C>>, record: &super::Logged, entries: super::frame::Owned) -> R<()> {
    let lasting = State(realize::owned(rt, unsafe { Ref::from_raw(entries.0) })?.into_raw());
    assert!(record.lean_entries.set(lasting).is_ok(), "a journal entry owns one Lean payload");
    Ok(())
}

/// Forget the cached entries of the records of the modules that ended.
fn forget_record_entries<C: Core>(rt: &mut Rt<H<C>>) {
    for (_, es) in rt.host.exts.record_entries.drain() {
        dec(es);
    }
}

/// Whether the entries of extension `name` come from records for the build's own modules.
pub(super) fn decoded<C: Core>(rt: &mut Rt<H<C>>, name: &str) -> R<bool> {
    if rt.host.exts.decoded.is_none() {
        let out = rt.call(rt.host.fns.decoded_extensions, &[bx(0) as u64])? as O;
        let arr = est_value(rt, out, "the decoded extensions")?;
        let names = (0..unsafe { array_size(arr) }).map(|k| lean_rt::name::name_string(unsafe { array_get(arr, k) })).collect();
        dec(arr);
        rt.host.exts.decoded = Some(names);
    }
    Ok(rt.host.exts.decoded.as_ref().expect("the decoded extensions").contains(name))
}

fn state<C: Core>(rt: &mut Rt<H<C>>, ext: O, version: usize) -> R<State> {
    state_of(rt, ext, version).map(|(s, _)| s)
}

/// [`state`], with whether the version holds a state of its own for the extension (a frozen version holds all of its
/// context's) rather than the module's.
fn state_of<C: Core>(rt: &mut Rt<H<C>>, ext: O, version: usize) -> R<(State, bool)> {
    let _meter = super::meters::enter(super::meters::Kind::ExtensionBuild);
    if !rt.host.exts.checked_views.is_empty() && let Some(&viewed) = rt.host.exts.checked_views.get(&version) {
        let i = ext_idx(ext);
        if rt.host.exts.checked_extensions.contains(&i) {
            return state_of(rt, ext, viewed);
        }
        return import_state(rt, ext).map(|s| (s, true));
    }
    if !rt.host.exts.frozen_lsp_versions.is_empty() && rt.host.exts.frozen_lsp_versions.contains(&version) {
        let i = ext_idx(ext);
        if let Some(s) = rt.host.exts.versions[version - 1].get(&i) {
            return Ok((s.clone(), true));
        }
        if record_taker(rt, i)?.is_none() {
            return import_state(rt, ext).map(|s| (s, true));
        }
    }
    sync_version(rt, version)?;
    let scope = realize::extension_scope(rt, version);
    let frozen = version & (1 << 63) != 0;
    // Saved state roots are immutable and already own their handles. Reading one needs no fresh meta state.
    if version != 0 && (!frozen || rt.host.exts.realizations.active() != scope)
        && let Some(s) = realize::version_state(rt, version, ext_idx(ext)) {
        return Ok((State::retain(s), true));
    }
    let i = ext_idx(ext);
    // A frozen version, or a version of another context without its own state of the extension: the context's.
    if scope != 0 && (frozen || rt.host.exts.realizations.active() != scope) {
        return realize::context_state(rt, scope, i, |rt| state(rt, ext, 0)).map(|s| (s, frozen));
    }
    let s = match rt.host.exts.base.get(&i) {
        Some(s) => s.0,
        None => {
            // The cache holds a reference: Lean code sees the state shared, so it never updates it in place.
            let state = import_built(rt, ext, i)?;
            let s = state.0;
            rt.host.exts.base.insert(i, state);
            s
        }
    };
    // The current module's records made since the state was built, or all of them for a state built now.
    let s = if pending_records(rt, i) {
        import_work(rt, |rt| catch_up(rt, i, s))?
    } else { s };
    scope_catch_up(rt, i, s).map(|s| (State::retain(s), frozen))
}

/// What a persistent extension's imported state depends on besides the extension: the module, the modules it sees and
/// imports, and the import layers its entries fold over.
struct ImportView {
    module: Name,
    project: crate::shared::Shared<Vec<(ModuleId, bool)>>,
    order: crate::shared::Shared<Vec<(ModuleId, bool)>>,
    visible: Option<crate::shared::Shared<FxHashMap<usize, bool>>>,
    main_module: Option<ModuleId>,
    layers: [usize; 4],
}

impl ImportView {
    fn current<C: Core>(rt: &mut Rt<H<C>>) -> Self {
        ensure_import_layers(rt);
        let module = rt.elab().module;
        let exts = &rt.host.exts;
        Self { module, project: exts.project.clone(), order: exts.order.clone(), visible: exts.visible.clone(), main_module: exts.main_module,
            layers: [exts.dependency_layer, exts.entries_layer, exts.scoped_dependency_layer, exts.scoped_entries_layer] }
    }

    fn same(&self, other: &Self) -> bool {
        let visible = match (&self.visible, &other.visible) {
            (Some(a), Some(b)) => crate::shared::Shared::ptr_eq(a, b),
            (a, b) => a.is_none() && b.is_none(),
        };
        self.module == other.module && crate::shared::Shared::ptr_eq(&self.project, &other.project)
            && crate::shared::Shared::ptr_eq(&self.order, &other.order) && visible && self.main_module == other.main_module
            && self.layers == other.layers
    }
}

/// The published imported states of [`ImportView`] `view`, by extension, with the extension's descriptor when the
/// extension takes the module's records.
struct ImportBuilt {
    view: ImportView,
    states: FxHashMap<usize, (State, Option<State>)>,
}

/// Extension `ext` (index `i`)'s imported state, published ([`build_state`]), for the active context to take the
/// module's records and scope changes into. A file build's persistent extension's is a function of the import view, so
/// the module's realization contexts with the same view share it: each still takes the records from the first, as
/// `build_state` marks them.
fn import_built<C: Core>(rt: &mut Rt<H<C>>, ext: O, i: usize) -> R<State> {
    let shared = super::file_build() && realize::extensions_loaded(rt);
    let view = shared.then(|| ImportView::current(rt));
    if let Some(view) = &view && let Some(built) = &rt.host.exts.import_built && built.view.same(view)
        && let Some((state, taker)) = built.states.get(&i) {
        let state = state.clone();
        if let Some(p) = taker.clone() && let Some((old, _)) = rt.host.exts.applied.insert(i, (p.into_object(), 0)) { dec(old); }
        return Ok(state);
    }
    let built = super::meters::publication(i, "import", || import_work(rt, |rt| build_state(rt, ext)), |_| false)?;
    let state = super::meters::publication(i, "build", || built.publish(rt, i), |_| false)?;
    let Some(view) = view else { return Ok(state) };
    let Some(p) = persistent_ext(rt, i)? else { return Ok(state) };
    let taker = rt.host.exts.applied.get(&i).filter(|&&(q, taken)| q == p && taken == 0).map(|_| State::retain(p));
    let exts = &mut rt.host.exts;
    if !exts.import_built.as_ref().is_some_and(|built| built.view.same(&view)) {
        exts.import_built = Some(ImportBuilt { view, states: FxHashMap::default() });
    }
    exts.import_built.as_mut().expect("the shared imported states").states.insert(i, (state.clone(), taker));
    Ok(state)
}

/// Extension `ext`'s state at import, before the module changed it.
fn import_state<C: Core>(rt: &mut Rt<H<C>>, ext: O) -> R<State> {
    let i = ext_idx(ext);
    if let Some(s) = rt.host.exts.import_states.get(&i) {
        return Ok(s.clone());
    }
    let built = super::meters::publication(i, "import", || import_work(rt, |rt| build_state(rt, ext)), |_| false)?;
    let state = super::meters::publication(i, "build", || built.publish(rt, i), |_| false)?;
    rt.host.exts.import_states.insert(i, state.clone());
    Ok(state)
}

/// The module's environment as Lean's `Environment.checked` holds it, which a kernel exception carries
/// (`Kernel.Exception.toMessageData` reads it through `ofKernelEnv`): the kernel's constants, the extensions Lean code
/// changes with a `sync` or `async` mode (`modifyCheckedAsync`) as the module has them, the others as imported
/// (`mainOnly` and `local` changes reach only `base`).
pub(super) fn checked_environment<C: Core>(rt: &mut Rt<H<C>>) -> R<State> {
    let module = rt.elab().module;
    let env = environment(rt, module)?;
    let viewed = exts_version(env_exts(env.0)?)?;
    let view = rt.host.exts.push_version(ExtensionStates::default(), 0);
    let index = exts_version(view)?;
    rt.host.exts.checked_views.insert(index, viewed);
    Ok(State(with_env_kernel(&mut rt.host.exts, rt.tasks.owner_id(), env.0, |kernel| replace_field(kernel, 3, view))))
}

/// Work that Lean's import does before any command runs, here when a command first reads an extension's state:
/// neither the module's instructions nor the command's count.
pub(in crate::elab::lean_meta) fn import_work<C: Core, T>(rt: &mut Rt<H<C>>, work: impl FnOnce(&mut Rt<H<C>>) -> T) -> T {
    let mark = rt.elab().m.import_work_begin();
    let (r, d) = crate::instr::excluding(|| work(rt));
    rt.host.exts.excluded += d;
    rt.elab().m.import_work_end(mark);
    r
}

/// Call a polymorphic Lean helper, consuming its value parameters. Erased type parameters precede them.
fn helper<C: Core>(rt: &mut Rt<H<C>>, f: u32, values: &[O]) -> R<O> {
    let arity = rt.arity(f).expect("Lean helper arity");
    let mut args = vec![bx(0) as u64; arity.checked_sub(values.len()).expect("Lean helper parameters")];
    args.extend(values.iter().map(|&v| v as u64));
    let borrowed: Vec<_> = rt.fns[f as usize].head.as_ref().expect("Lean helper signature").params.iter()
        .map(|p| p.borrow && p.ty.is_obj()).collect();
    let out = rt.call(f, &args);
    for (&arg, borrowed) in args.iter().zip(borrowed) { if borrowed { dec(arg as O); } }
    out.map(|o| o as O)
}

fn scoped_descr<C: Core>(rt: &mut Rt<H<C>>, i: usize) -> R<Option<O>> {
    if rt.host.exts.scoped_descrs.is_none() {
        let f = rt.find_str("Lean.scopedEnvExtensionsRef").expect("scoped extension registry");
        let r = rt.call(f, &[])? as O;
        let registered = State::reference_value(r);
        let mut descrs = FxHashMap::default();
        for k in 0..unsafe { array_size(registered.0) } {
            let scoped = unsafe { array_get(registered.0, k) };
            let descr = unsafe { ctor_get(scoped, 0) };
            let ext = unsafe { ctor_get(scoped, 1) };
            inc(descr);
            descrs.insert(ext_idx(unsafe { ctor_get(ext, 0) }), descr);
        }
        rt.host.exts.scoped_descrs = Some(descrs);
    }
    Ok(rt.host.exts.scoped_descrs.as_ref().expect("scoped descriptors").get(&i).copied())
}


/// Lean's `ScopedEnvExtension.addImportedFn`: decode each entry against the accumulated state, add global
/// entries, retain scoped entries, and finalize only the completed import view. Both α and β may differ.
fn scoped_state<C: Core>(rt: &mut Rt<H<C>>, p: O, descr: O, ctx: O, target: usize, mut image: impl FnMut(&mut Rt<H<C>>, usize, bool) -> R<O>) -> R<O> {
    let i = ext_idx(unsafe { ctor_get(p, 0) });
    if let Some(state) = rt.host.exts.dependency_state_get((target, i)) {
        inc(state);
        return Ok(state);
    }
    if !rt.host.exts.scoped_imports.contains_key(&i) {
        let f = rt.find_str("Lean.ScopedEnvExtension.mkInitial").expect("scoped extension initialization");
        inc(descr);
        let out = helper(rt, f, &[descr, bx(0)])?;
        let template = est_value(rt, out, "scoped extension initial state")?;
        let (state, scoped) = unsafe { (ctor_get(ctor_get(ctor_get(template, 0), 0), 0), ctor_get(template, 1)) };
        inc(state);
        inc(scoped);
        inc(descr);
        let insert = rt.find_str("Lean.ScopedEnvExtension.ScopedEntries.insert").expect("scoped entry insertion");
        let mut states = FxHashMap::default();
        states.insert(0, (state, scoped));
        rt.host.exts.scoped_imports.insert(i, ScopedImports { descr, template, insert, states, finalized: FxHashMap::default(), published_layer: None, lifetime: lifetimes::ScopedPlan::default() });
        if !crate::build::recovery::in_lane() {
            lifetimes::plan_scoped(rt, i, p)?;
        }
    }
    // A module without entries of the extension leaves its state as it is: states are kept by the sequence of the
    // sources with entries (an entry key), which layer chains differing only in other modules share.
    let mut chain = Vec::new();
    let mut layer = target;
    while layer != 0 && rt.host.exts.cached_entry_key(i, layer).is_none() {
        chain.push(layer);
        layer = rt.host.exts.imports.node(layer).0;
    }
    let mut key = if layer == 0 { 0 } else { rt.host.exts.cached_entry_key(i, layer).expect("a cached import prefix") };
    for layer in chain.into_iter().rev() {
        let source = rt.host.exts.imports.node(layer).1;
        let entries = match &source {
            ImportSource::Image(m, private) => image(rt, *m, *private)?,
            ImportSource::Entries(m, private) => {
                let name = lean_rt::name::name_string(unsafe { ctor_get(p, 1) });
                module_entries(rt, *m, *private, &name)
            }
        };
        key = rt.host.exts.entry_key(i, key, entries, !matches!(source, ImportSource::Image(..)));
        rt.host.exts.cache_entry_key(i, layer, key);
        rt.host.exts.plan_project_key(i, layer, key, layer == target);
    }
    let in_lane = rt.host.exts.lane_mode || crate::build::recovery::in_lane();
    if let Some(state) = rt.host.exts.lane_scoped_finalized.get(&(i, key))
        .map(|s| s.0)
        .or_else(|| rt.host.exts.scoped_imports[&i].finalized.get(&key).copied())
    {
        inc(state);
        rt.host.exts.dependency_state_insert((target, i), state);
        inc(state);
        return Ok(state);
    }
    // Keep completed views and the planned branch points, including build-module boundaries. Without a build plan, checkpoint every
    // 32nd non-empty source. Intermediate folds can update exclusive accumulators as Lean's addImportedFn does.
    let mut pending = Vec::new();
    let mut prefix = key;
    while !rt.host.exts.scoped_imports[&i].states.contains_key(&prefix)
        && (!in_lane || !rt.host.exts.lane_scoped_states.contains_key(&(i, prefix)))
    {
        pending.push(prefix);
        prefix = rt.host.exts.entry_source(prefix).0;
    }
    let imports = &rt.host.exts.scoped_imports[&i];
    let (mut state, mut scoped) = if in_lane
        && let Some((s, sc)) = rt.host.exts.lane_scoped_states.get(&(i, prefix))
    {
        (s.0, sc.0)
    } else {
        imports.states[&prefix]
    };
    let (descr, template, insert) = (imports.descr, imports.template, imports.insert);
    inc(state);
    inc(scoped);
    for next in pending.into_iter().rev() {
        let (_, entries, depth) = rt.host.exts.entry_source(next);
        for k in 0..unsafe { array_size(entries) } {
            let entry = unsafe { array_get(entries, k) };
            let global = unsafe { tag(entry) == 0 };
            let alpha = unsafe { ctor_get(entry, if global { 0 } else { 1 }) };
            let decode = unsafe { ctor_get(descr, 2) };
            for o in [decode, state, alpha, ctx] { inc(o); }
            let out = rt.apply(decode, &[state, alpha, ctx, bx(0)])?;
            let beta = est_value(rt, out, "scoped imported entry")?;
            if global {
                let add = unsafe { ctor_get(descr, 4) };
                inc(add);
                // A simp set's theorem tries take the entry as a lazy subtree: the accumulator is the fold's alone
                // until it is kept below, and `decode` does not read it.
                rt.host.exts.lazy_tries.folding = true;
                let added = rt.apply(add, &[state, beta]);
                rt.host.exts.lazy_tries.folding = false;
                state = added?;
            } else {
                let ns = unsafe { ctor_get(entry, 0) };
                inc(ns);
                scoped = helper(rt, insert, &[scoped, ns, beta])?;
            }
        }
        if in_lane {
            if next == key {
                super::simp::trie::lazy::seal(rt)?;
                rt.host.exts.lane_scoped_states.insert((i, next), (State::retain(state), State::retain(scoped)));
            }
        } else if next == key || rt.host.exts.scoped_imports[&i].lifetime.checkpoint(next, depth) {
            super::simp::trie::lazy::seal(rt)?;
            inc(state);
            inc(scoped);
            rt.host.exts.scoped_imports.get_mut(&i).expect("scoped imports").states.insert(next, (state, scoped));
        }
    }
    // Pass owned `(state, scoped)` directly into `finalize` (exclusive in lanes so `finalize` can update in place
    // without retaining the unfinalized accumulator).
    super::simp::trie::lazy::seal(rt)?;
    let finalize = unsafe { ctor_get(descr, 5) };
    let active = unsafe { ctor_get(ctor_get(ctor_get(template, 0), 0), 1) };
    for o in [finalize, active] { inc(o); }
    let state = rt.apply(finalize, &[state])?;
    let state = mk(0, &[state, active], 1);
    unsafe { *ctor_scalar(state, 2, 0) = 1 };
    let state = mk(0, &[mk(1, &[state, bx(0)], 0), scoped, bx(0)], 0);
    inc(state);
    if in_lane {
        rt.host.exts.lane_scoped_finalized.insert((i, key), State(state));
    } else {
        rt.host.exts.scoped_imports.get_mut(&i).expect("scoped imports").finalized.insert(key, state);
    }
    inc(state);
    rt.host.exts.dependency_state_insert((target, i), state);

    Ok(state)
}

/// The state extension `ext` has in the environment, as Lean's import makes it: for a persistent extension
/// (one in `persistentEnvExtensionsRef`), its `addImportedFn` on the entries of every imported module; for
/// another, its initial state.
fn build_state<C: Core>(rt: &mut Rt<H<C>>, ext: O) -> R<ImportState> {
    let i = ext_idx(ext);
    let p = persistent_ext(rt, i)?;
    // An environment imported without its extensions (`importModules` without `loadExts`): each persistent one's
    // initial state with its imported entries, as `setImportedEntries` leaves it before `finalizePersistentExtensions`.
    if let Some(p) = p && !realize::extensions_loaded(rt) {
        let name = lean_rt::name::name_string(unsafe { ctor_get(p, 1) });
        let module = rt.elab().module;
        let entries = header_entries(rt, module, &name, |main| main)?;
        let payload = imported_extension_state(rt, ext, entries)?;
        return Ok(ImportState { entries: None, payload, scoped_layer: None });
    }
    let Some(p) = p else {
        rt.host.exts.initial.insert(i);
        let init = unsafe { ctor_get(ext, 1) };
        inc(init);
        let out = rt.apply(init, &[bx(0)])?;
        let payload = State(est_value(rt, out, "the initial state of an environment extension")?);
        return Ok(ImportState { entries: None, payload, scoped_layer: None });
    };
    let name = lean_rt::name::name_string(unsafe { ctor_get(p, 1) });
    if rt.trace_frames {
        eprintln!("[ext] building {name} (extension {i})");
    }
    ensure_import_layers(rt);
    let module = rt.elab().module;
    let env_root = environment(rt, module)?;
    let env = env_root.0;
    let opts = super::options::header(rt)?.into_raw();
    inc(env);
    let ctx = mk(0, &[env, opts], 0);
    // The current module's records of the extension are added as it makes them (`catch_up`).
    let from_records = super::file_build() && decoded(rt, &name)?;
    // A build module's entries are those it exported when it ended, as an image module's are its `.olean`'s.
    let exported = super::file_build();
    let module_arrays_empty = !exported
        || imported_project(rt).into_iter().all(|(m, private)| unsafe { array_size(module_entries(rt, m, private, &name)) } == 0);
    let source_map = matches!(name.as_str(), "Lean.Meta.congrKindsExt" | "Lean.Meta.funIndInfoExt" | "reducibilityCore"
        | "Lean.projectionFnInfoExt" | "_private.Lean.Structure.0.Lean.structureExt" | "Lean.Meta.Match.Extension.extension"
        | "Lean.auxRecExt" | "Lean.noConfusionExt" | "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt"
        | "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt"
        | "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt" | "Lean.noncomputableExt" | "Lean.Meta.matcherLikeExt"
        | "Lean.Meta.completionBlackListExt" | "Lean.classExtension" | "Lean.Elab.Structural.eqnInfoExt" | "Lean.Elab.WF.eqnInfoExt"
        | "Lean.Elab.PartialFixpoint.eqnInfoExt");
    let key = (rt.host.exts.dependency_layer, i);
    let scoped = scoped_descr(rt, i)?;
    let image_table = image_entry_table(rt, &name)?;
    if from_records {
        inc(p);
        if let Some((old, _)) = rt.host.exts.applied.insert(i, (p, 0)) { dec(old); }
    }
    // Each imported build module's entries, by name.
    let build = |rt: &mut Rt<H<C>>| -> FxHashMap<String, O> {
        if !exported { return FxHashMap::default(); }
        imported_project(rt).into_iter().map(|(m, private)| (rt.host.exts.module_name(m).to_string(), module_entries(rt, m, private, &name))).collect()
    };
    let from_entries = exported && !module_arrays_empty;
    let scoped_layer = scoped.map(|_| if from_entries { rt.host.exts.scoped_entries_layer } else { rt.host.exts.scoped_dependency_layer });
    let mut st = if let Some(descr) = scoped {
        let target = scoped_layer.expect("scoped import layer");
        scoped_state(rt, p, descr, ctx, target, |_, m, private| {
            Ok(image_table.get(m, private).unwrap_or_else(empty_array_literal))
        })?
    } else if !source_map {
        // An arbitrary extension can depend on order and on empty modules' indices. Its imported state
        // uses the same module sequence as its importedEntries and the environment header.
        let key = (module.0, i);
        if !rt.host.exts.imported_states.contains_key(&key) {
            let add = unsafe { ctor_get(p, 2) };
            let ordered = lean_entries(rt, module, i, EntrySource::Declarations, &name, image_table.present(), |rt, m| Ok(visible_image_entries(rt, m, &image_table)), &build)?;
            for o in [add, ctx] { inc(o); }
            let out = rt.apply(add, &[ordered, ctx, bx(0)])?;
            let st = est_value(rt, out, &format!("the state of {name}"))?;
            rt.host.exts.imported_states.insert(key, State(st));
        }
        let st = rt.host.exts.imported_states[&key].0;
        inc(st);
        st
    } else {
        if rt.host.exts.dependency_state_get(key).is_none() {
            // The fold reads a dense table by image index. Only its result is cached. The image
            // mappings and the closed empty-array literal own all the table's fields.
            let fields: Vec<_> = (0..rt.host.im.modules().len()).map(|m| {
                visible_image_entries(rt, m, &image_table).unwrap_or_else(empty_array_literal)
            }).collect();
            let entries = OrderedEntries::new(&fields, Vec::new(), true);
            let add = unsafe { ctor_get(p, 2) };
            inc(add);
            inc(ctx);
            let out = rt.apply(add, &[entries.array.clone().into_object(), ctx, bx(0)])?;
            let st = est_value(rt, out, &format!("the state of {name}"))?;
            rt.host.exts.dependency_state_insert(key, st);
        }
        let mut target = if from_entries { rt.host.exts.entries_layer } else { rt.host.exts.dependency_layer };
        let mut pending = Vec::new();
        while rt.host.exts.dependency_state_get((target, i)).is_none() {
            pending.push(target);
            target = rt.host.exts.imports.node(target).0;
        }
        let mut st = rt.host.exts.dependency_state_get((target, i)).expect("cached dependency state");
        inc(st);
        let in_lane = rt.host.exts.lane_mode || crate::build::recovery::in_lane();
        let final_layer = pending.first().copied();
        for layer in pending.into_iter().rev() {
            let ImportSource::Entries(module, private) = rt.host.exts.imports.node(layer).1 else { unreachable!("a build module's entries") };
            let es = module_entries(rt, module, private, &name);
            let add_entry = unsafe { ctor_get(p, 3) };
            for k in 0..unsafe { array_size(es) } {
                let e = unsafe { array_get(es, k) };
                inc(e);
                inc(add_entry);
                st = rt.apply(add_entry, &[st, e])?;
            }
            if !in_lane || Some(layer) == final_layer {
                inc(st);
                rt.host.exts.dependency_state_insert((layer, i), st);
            }
        }
        st
    };
    // A declaration replay loads the current module's image, but its declarations are local to the
    // environment. Declaration extensions keep those entries in their state, rather than importedEntries.
    if !super::file_build() && source_map {
        let current = rt.elab().m.st_ref().names.display(module);
        if let Some(&m) = rt.host.exts.module_indices.get(&current) {
            rt.host.exts.replay_local.insert(i);
            let entries = visible_image_entries(rt, m, &image_table).unwrap_or_else(empty_array_literal);
            let add = unsafe { ctor_get(p, 3) };
            for k in 0..unsafe { array_size(entries) } {
                let entry = unsafe { array_get(entries, k) };
                let tag = matches!(name.as_str(), "Lean.auxRecExt" | "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt"
                    | "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt" | "Lean.noncomputableExt" | "Lean.Meta.matcherLikeExt"
                    | "Lean.Meta.completionBlackListExt");
                let decl = if tag { entry } else { unsafe { ctor_get(entry, 0) } };
                let decl = native_name(&mut rt.host, decl);
                if rt.elab().m.is_hidden(decl) { continue; }
                inc(add);
                inc(entry);
                st = rt.apply(add, &[st, entry])?;
            }
        }
    }
    if !super::file_build() && scoped.is_some() {
        // Import folds stay shared; grind's derived view must not retain the replay's hidden theorem.
        // Discard this view at the declaration boundary, even when this target has no grind rules.
        let filter = super::fun(rt, "Leap.grindVisibleState");
        let ext_name = unsafe { ctor_get(p, 1) };
        inc(env);
        inc(ext_name);
        let out = helper(rt, filter, &[env, ext_name, st, bx(0)])?;
        let pair = est_value(rt, out, "visible grind extension state")?;
        if unsafe { unbx(ctor_get(pair, 0)) } != 0 { rt.host.exts.replay_local.insert(i); }
        st = unsafe { ctor_get(pair, 1) };
        inc(st);
        dec(pair);
    }
    dec(ctx);
    // The states are shared across the build; the entries Lean code reads by `ModuleIdx` are in the module's order.
    let payload = State(st);
    let lean = lean_entries(rt, module, i, EntrySource::Declarations, &name, image_table.present(), |rt, m| Ok(visible_image_entries(rt, m, &image_table)), &build)?;
    if !rt.host.exts.ordered_entries[&(module.0, i, EntrySource::Declarations)].immutable {
        let whole = State(mk(0, &[lean, payload.into_object()], 0));
        return Ok(ImportState { entries: None, payload: whole, scoped_layer: None });
    }
    Ok(ImportState { entries: Some(State(lean)), payload, scoped_layer })
}

/// See the entries of the modules of `view` from now on, each module's private ones when its flag is set (the
/// engine's `module_view`, Lean's import rules), `order` being `view` in the order of the current module's imports.
/// Imported extension states and constants share their import layers; declaration-local extension versions and
/// temporary constants belong to this view.
/// An earlier module of the process stays bound only when the module loads it (`loads`), its constants being the
/// module's imports. Another one's constants are not in the module's environment: a binding of it would stand for the
/// module's own constant of the same name, which then has no epoch of its own.
pub fn enter_module<C: Core>(rt: &mut Rt<H<C>>, view: &[(String, bool)], order: &[(String, bool)], loads: impl Fn(Name) -> bool) {
    // Conversions start empty in each module: Lean terms an earlier module of the process converted would otherwise
    // reach the module's commands without the store work their first conversion counts (ideas/heartbeats.md, rule 6).
    rt.host.hs.release_conversions();
    rt.host.exts.epochs.begin_module();
    // The overlays retain the previous module's environment and its callers'.
    rt.host.overlays = Default::default();
    rt.host.exts.added_at.retain_modules(loads);
    rt.host.exts.preliminary_consts.clear();
    rt.host.exts.diagnostic_env = None;
    let (visible, project, missing) = view_modules(rt, view);
    rt.host.exts.module_error = missing;
    let same_order = rt.host.exts.order.len() == order.len() && rt.host.exts.order.iter().zip(order).all(|((id, private), (name, other))| {
        private == other && rt.host.exts.module_names.names[id.0 as usize].as_ref() == name
    });
    // A module's own states start afresh, also after a module with the same view (a sibling with the same imports). A
    // file build's imported realization contexts are the module's, which a sibling does not use.
    if rt.host.exts.visible.as_deref() == Some(&visible) && *rt.host.exts.project == project && same_order {
        forget_states(rt);
        rt.host.exts.forget_terms();
        if super::file_build() {
            rt.host.exts.realizations.forget_imported();
            rt.host.exts.realizations.end_module();
        }
        return;
    }
    let compact_order: Vec<_> = order.iter().map(|(m, private)| (rt.host.exts.intern_module(m), *private)).collect();
    if let Some((module, _)) = order.last() { rt.host.exts.advance_import_plan(module); }
    rt.host.grind_simprocs.clear();
    // File builds advance their imported environment after every module. A corpus replay revisits
    // immutable snapshot imports, whose declaration-time contexts and realization results stay shared.
    if super::file_build() { rt.host.exts.realizations.forget_imported(); }
    rt.host.exts.envs.clear();
    if super::file_build() {
        rt.host.exts.headers.clear();
        rt.host.exts.owners_revision += 1;
    }
    rt.host.exts.module_constant_map = None;
    rt.host.exts.async_cache = Default::default();
    // Frozen realization environments and returned states own their references. Lookup tables for an
    // import view can be rebuilt from its immutable entries when that view is entered again.
    rt.host.exts.imported_states.clear();
    rt.host.exts.ir_states.clear();
    rt.host.exts.import_states.clear();
    rt.host.exts.server_states.clear();
    rt.host.exts.main_module = compact_order.last().map(|&(m, _)| m);
    rt.host.exts.order = compact_order.into();
    rt.host.exts.visible = Some(visible.into());
    rt.host.exts.project = project.into();
    // The view's import layers are made when its extension states are first asked for (`ensure_import_layers`): a
    // lanes build's zygote installs modules without asking.
    rt.host.exts.layers_ready = false;
    forget_states(rt);
    rt.host.exts.forget_project_imports();
    rt.host.exts.ordered_entries.clear();
    if let Some(paths) = &mut rt.host.exts.imported_paths { paths.release_unused(); }
    rt.host.exts.forget_terms();
    if super::file_build() {
        rt.host.hs.collect_lasting();
        rt.host.exts.realizations.end_module();
    }
}

/// A module view (`Meta::module_view`) as the extension states take it: the images it sees, by index, each with
/// whether it sees the private part; the build's modules it sees; and, outside file builds, the error for a module
/// that is neither.
fn view_modules<C: Core>(rt: &mut Rt<H<C>>, view: &[(String, bool)]) -> (FxHashMap<usize, bool>, Vec<(ModuleId, bool)>, Option<String>) {
    module_indices(rt);
    let mut visible = FxHashMap::default();
    let mut missing = None;
    let mut project = Vec::new();
    for (n, private) in view {
        let Some(&i) = rt.host.exts.module_indices.get(n) else {
            project.push((rt.host.exts.intern_module(n), *private));
            if !super::file_build() && missing.is_none() {
                missing = Some(format!("meta layer: module {n} is not among LEAP_LEAN_IMPORTS's"));
            }
            continue;
        };
        visible.insert(i, *private);
    }
    (visible, project, missing)
}

/// Forget the extension states and constant forms computed for the current module.
/// A persistent extension's import fold may read the Lake setup options through its ImportM context.
pub(super) fn forget_import_option_states<C: Core>(rt: &mut Rt<H<C>>) {
    if rt.host.exts.lane_mode {
        rt.host.exts.lane_ignore_zygote_deps = true;
        rt.host.exts.lane_dependency_states.clear();
    } else {
        for (_, value) in rt.host.exts.dependency_states.drain() { dec(value); }
    }
    rt.host.exts.imported_states.clear();
    forget_states(rt);
}

fn forget_states<C: Core>(rt: &mut Rt<H<C>>) {
    rt.host.exts.import_built = None;
    rt.host.exts.retired.clear();
    rt.host.exts.retired_views.clear();
    rt.host.exts.discarded.clear();
    rt.host.exts.found.clear();
    rt.host.exts.carried.clear();
    rt.host.exts.pinned_catch_ups.clear();
    rt.host.exts.scope_log.clear();
    rt.host.exts.scope_seen.clear();
    rt.host.exts.base.clear();
    rt.host.exts.initial.clear();
    for (_, (p, _)) in rt.host.exts.applied.drain() {
        dec(p);
    }
    // A constant's form (a hidden body is an axiom's) depends on the module.
    for o in rt.host.exts.consts.drain().map(|(_, (_, o))| o).chain(rt.host.exts.public_axioms.drain().map(|(_, o)| o)) {
        dec(o);
    }
}

/// Carry the changed states of extensions `idxs` into the enclosing Lean command or the module.
pub fn carry<C: Core>(rt: &mut Rt<H<C>>, env: O, idxs: &[usize]) -> R<()> {
    if idxs.is_empty() { return Ok(()); }
    let v = exts_version(env_exts(env)?)?;
    sync_version(rt, v)?;
    if let Some(exts) = &rt.host.exts.forwarded_exts {
        // The enclosing Lean command selects which environment it keeps. Publishing to the
        // module here would let its saved environments read this branch through the base.
        let from = exts_version(exts.0)?;
        sync_version(rt, from)?;
        let mut states = realize::version_states(rt, from);
        for i in idxs {
            states.insert(*i, rt.host.exts.versions[v - 1][i].clone());
        }
        let scope = realize::extension_scope(rt, from);
        rt.host.exts.forwarded_exts = Some(State(rt.host.exts.push_version(states, scope)));
        rt.host.exts.envs.clear();
        return Ok(());
    }
    for &i in idxs {
        let s = rt.host.exts.versions[v - 1][&i].0;
        install_state(rt, i, State::retain(s), "carry")?;
        // The carried state has already taken the journal through this version's mark.
        let through = rt.host.exts.version_records[v - 1].of(i);
        if let Some((_, taken)) = rt.host.exts.applied.get_mut(&i) {
            *taken = through;
        }
        rt.host.exts.carried.insert(i);
    }
    Ok(())
}

/// A scope change of the current module, for every scoped extension of its environment, as Lean's `pushScope`
/// (`section`, `namespace`), `popScope` (`end`), `activateScoped ns` (`namespace`, `open`) and `setDelimitsLocal depth`
/// (`in`) make it: each extension's state takes it when it is next read ([`scope_catch_up`]).
pub fn scope_op<C: Core>(rt: &mut Rt<H<C>>, op: ScopeOp) {
    rt.host.exts.scope_log.push(op);
}

/// The module state `s` of extension `i` with the scope changes it has not had applied, through Lean's own
/// operations on scoped extensions (an extension of another kind takes none), as the module's state from now on.
fn scope_catch_up<C: Core>(rt: &mut Rt<H<C>>, i: usize, s: O) -> R<O> {
    let n = rt.host.exts.scope_log.len();
    let seen = rt.host.exts.scope_seen.get(&i).copied().unwrap_or(0);
    if seen == n {
        return Ok(s);
    }
    let pending = pending_scope_ops(&rt.host.exts.scope_log[seen..]);
    rt.host.exts.scope_seen.insert(i, n);
    if pending.is_empty() {
        return Ok(s);
    }
    let r = rt.call(rt.host.fns.scoped_exts_ref, &[])? as O;
    let exts = State::reference_value(r);
    let Some(ext) = (0..unsafe { array_size(exts.0) }).map(|k| unsafe { array_get(exts.0, k) })
        .find(|&e| ext_idx(unsafe { ctor_get(ctor_get(e, 1), 0) }) == i) else { return Ok(s) };
    let ops: Vec<O> = pending.into_iter().map(|op| {
        let (code, ns, depth) = match op {
            ScopeOp::Push => (0, Name::ANON, 0),
            ScopeOp::Pop => (1, Name::ANON, 0),
            ScopeOp::Activate(ns) => (2, ns, 0),
            ScopeOp::DelimitsLocal(depth) => (3, Name::ANON, depth),
        };
        let ns = super::syntax::lean_name(&mut rt.host, ns);
        mk(0, &[bx(code), mk(0, &[ns, bx(depth)], 0)], 0)
    }).collect();
    let ops = lean_rt::prims::array::mk_array(&ops);
    let module = rt.elab().module;
    let env_root = environment(rt, module)?;
    inc(ext);
    let env1 = rt.call(rt.host.fns.scope_ops, &[env_root.argument(rt, rt.host.fns.scope_ops, 0), ext as u64, ops as u64])? as O;
    let v = exts_version(env_exts(env1)?)?;
    let s = rt.host.exts.versions[v - 1][&i].0;
    let s = install_state(rt, i, State::retain(s), "scope")?;
    dec(env1);
    Ok(s)
}

/// An extension only needs a scope it observed or one still open. In a suffix it has not read,
/// a push and its matching pop cancel unless a delimiter change inside reached an enclosing scope.
fn pending_scope_ops(ops: &[ScopeOp]) -> smallvec::SmallVec<[ScopeOp; 8]> {
    let mut needed = smallvec::SmallVec::new();
    let mut opened = smallvec::SmallVec::<[Option<usize>; 8]>::new();
    for &op in ops {
        match op {
            ScopeOp::Push => opened.push(Some(needed.len())),
            ScopeOp::Pop => {
                if let Some(Some(start)) = opened.pop() {
                    needed.truncate(start);
                    continue;
                }
            }
            ScopeOp::DelimitsLocal(depth) => {
                // Every affected scope above the deepest one encloses only part of this change.
                for start in opened.iter_mut().rev().take(depth.saturating_sub(1)) {
                    *start = None;
                }
            }
            ScopeOp::Activate(_) => {}
        }
        needed.push(op);
    }
    needed
}

/// A scope change of [`scope_op`].
#[derive(Clone, Copy)]
pub enum ScopeOp {
    Push,
    Pop,
    Activate(Name),
    DelimitsLocal(usize),
}

/// The current module's non-empty hot entries at each olean level, its optional cold compiler/LSP
/// entries (`Section::ColdEntries`) with sorted cold extension names, and separately its IR entries
/// (`(entries_root, cold_root, cold_exts, ir_root)`).
/// A module outside the module system has one olean level (the private one), with `Lean.IR.declMapExt`
/// separated into `Section::Ir`.
/// `consts` are the module's constants, in the environment's order.
pub fn module_export<C: Core>(rt: &mut Rt<H<C>>, is_module: bool, consts: &[Name]) -> R<(O, Option<O>, Vec<String>, O)> {
    let f = rt.find_str("Leap.exportEntriesUnsafe").expect("Leap.exportEntriesUnsafe");
    let module = rt.elab().module;
    let env_root = environment(rt, module)?;
    let env = env_root.0;
    let r = rt.call(rt.host.fns.pexts_ref, &[])? as O;
    let pexts = State::reference_value(r);
    let extra_uses = super::extra_mod_uses_name(rt)?;
    let mut levels = [Vec::new(), Vec::new(), Vec::new()];
    let mut cold_levels = [Vec::new(), Vec::new(), Vec::new()];
    let mut legacy_ir: Vec<(String, O)> = Vec::new();
    let current = rt.elab().m.st_ref().names.display(module).to_string();
    // Decode each native record once. Records for a given extension keep their insertion order.
    let mut by_extension: FxHashMap<String, Vec<State>> = FxHashMap::default();
    for rec in super::records_of(&current, 0) {
        let entries = State(record_entries(rt, env, &rec)?);
        for j in 0..unsafe { array_size(entries.0) } {
            let pair = unsafe { array_get(entries.0, j) };
            let name = lean_rt::name::name_string(unsafe { ctor_get(pair, 0) });
            by_extension.entry(name).or_default().push(State::retain(unsafe { ctor_get(pair, 1) }));
        }
    }
    for k in 0..unsafe { array_size(pexts.0) } {
        let p = unsafe { array_get(pexts.0, k) };
        let ext_name = unsafe { ctor_get(p, 1) };
        let name = lean_rt::name::name_string(ext_name);
        // ScopedEnvExtension.exportEntriesFn visits only StateStack.newEntries. Importing
        // an extension and activating namespaces never populate this list.
        let ext = unsafe { ctor_get(p, 0) };
        let i = ext_idx(ext);
        if !rt.host.exts.carried.contains(&i) && !by_extension.contains_key(&name) && scoped_descr(rt, i)?.is_some() {
            continue;
        }
        if name == SPECIALIZATION_CACHE && !by_extension.contains_key(&name) {
            // Lean's specialization cache exports only its list of local entries, which starts empty.
            // Leave the imported map unbuilt when the current environment has no local state.
            let exts = env_exts(env)?;
            if !lean_states(exts) && !may_have_local_ext_state(rt, ext, exts_version(exts)?)? {
                continue;
            }
        }
        let parts = if name == EXPORTED_AXIOMS {
            let es = exported_axioms(rt, env, p, consts, is_module)?;
            inc(es);
            inc(es);
            [es, es, es]
        } else if extra_uses != name && decoded(rt, &name)? {
            let entries = by_extension.remove(&name).unwrap_or_default().into_iter().map(State::into_object).collect::<Vec<_>>();
            let entries = lean_rt::prims::array::mk_array(&entries);
            let g = rt.find_str("Leap.recordsExportUnsafe").expect("Leap.recordsExportUnsafe");
            let out = rt.call_borrowing(g, &[env as u64, p as u64, entries as u64, bx(0) as u64]);
            dec(entries);
            let out = est_value(rt, out? as O, "a module's export of its records' entries")?;
            let parts = unsafe { [ctor_get(out, 0), ctor_get(out, 1), ctor_get(out, 2)] };
            for &es in &parts { inc(es); }
            dec(out);
            parts
        } else {
            // A persistent extension can export entries even when the module has not modified it.
            inc(env);
            inc(p);
            let out = helper(rt, f, &[env, p])?;
            let parts = unsafe { [ctor_get(out, 0), ctor_get(out, 1), ctor_get(out, 2)] };
            for &es in &parts { inc(es); }
            dec(out);
            parts
        };
        if !is_module && name == "Lean.IR.declMapExt" {
            let [p0, p1, p2] = parts;
            dec(p0);
            dec(p1);
            if unsafe { array_size(p2) } > 0 {
                inc(ext_name);
                legacy_ir.push((name, mk(0, &[ext_name, p2], 0)));
            } else {
                dec(p2);
            }
            continue;
        }
        let dst = if is_cold_entry_ext(&name) { &mut cold_levels } else { &mut levels };
        for (level, es) in dst.iter_mut().zip(parts) {
            if unsafe { array_size(es) } > 0 {
                inc(ext_name);
                level.push((name.clone(), mk(0, &[ext_name, es], 0)));
            } else {
                dec(es);
            }
        }
    }
    // By extension name: the registry's order is the process's, which in a lane is the history of the zygote it forked
    // from (the modules it installed before), so that a module's entries would depend on the build it is part of.
    // Importers find an extension's entries by its name.
    let build_parts = |lvls: [Vec<(String, O)>; 3]| {
        let [mut exported, mut server, private] = lvls.map(|mut l| {
            l.sort_by(|a, b| a.0.cmp(&b.0));
            lean_rt::prims::array::mk_array(&l.into_iter().map(|(_, pair)| pair).collect::<Vec<_>>())
        });
        if !is_module {
            dec(exported);
            dec(server);
            inc(private);
            inc(private);
            exported = private;
            server = private;
        }
        mk(0, &[exported, server, private], 0)
    };
    let entries_root = build_parts(levels);
    let mut cold_exts: Vec<String> = cold_levels.iter().flatten().map(|(n, _)| n.clone()).collect();
    cold_exts.sort_unstable();
    cold_exts.dedup();
    let cold_root = (!cold_exts.is_empty()).then(|| build_parts(cold_levels));
    // Lean.writeModule writes mkIRData only for a module-system file. For a legacy file, `Lean.IR.declMapExt`
    // is split into `Section::Ir` while the remaining private entries stay in `Section::Entries`/`Section::ColdEntries`.
    let ir = if is_module {
        rt.call(rt.host.fns.export_ir_entries, &[env_root.argument(rt, rt.host.fns.export_ir_entries, 0)])? as O
    } else {
        legacy_ir.sort_by(|a, b| a.0.cmp(&b.0));
        lean_rt::prims::array::mk_array(&legacy_ir.into_iter().map(|(_, pair)| pair).collect::<Vec<_>>())
    };
    Ok((entries_root, cold_root, cold_exts, ir))
}

/// Lean's (private) extension of the axioms each declaration depends on, which importers' `collectAxioms` reads for
/// imported declarations instead of their bodies.
const EXPORTED_AXIOMS: &str = "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt";
const SPECIALIZATION_CACHE: &str = "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt";

/// The entries `exportedAxiomsExt` (`ext`, borrowed) exports for the current module (the same at every level), which
/// its `exportEntriesFnEx` computes from the environment: each of the module's constants in the exported view with
/// the axioms it depends on, `CollectAxioms.collect` over the private view, an imported declaration's taken from the
/// entries its module exported. The walk runs on the engine's terms, over the constants in the order of Lean's
/// `foldStage2` of the module's constants (`stage_two_order`): a constant the walk reaches again while its own walk
/// runs contributes none and keeps what it collected without it (a structure reached first from its constructor has
/// no axioms of its fields), so the entries depend on that order.
fn exported_axioms<C: Core>(rt: &mut Rt<H<C>>, env: O, ext: O, consts: &[Name], is_module: bool) -> R<O> {
    let mut memo = FxHashMap::default();
    let mut pairs = Vec::new();
    let hashes: Vec<u64> = {
        let names = &rt.elab().m.st_ref().names;
        consts.iter().map(|&c| names.lean_hash(c)).collect()
    };
    for c in stage_two_order(&hashes).into_iter().map(|i| consts[i]) {
        if is_module && !rt.elab().m.contains_public(c) {
            continue;
        }
        let axs = axioms_of(rt, env, ext, &mut memo, c)?;
        let axs: Vec<O> = axs.iter().map(|&a| {
            let o = lean_name(&mut rt.host, a);
            inc(o);
            o
        }).collect();
        let n = lean_name(&mut rt.host, c);
        inc(n);
        pairs.push(mk(0, &[n, lean_rt::prims::array::mk_array(&axs)], 0));
    }
    let f = rt.find_str("Leap.exportedAxiomsEntries").expect("Leap.exportedAxiomsEntries");
    helper(rt, f, &[lean_rt::prims::array::mk_array(&pairs)])
}

/// Lean's `Expr.getUsedConstants`: the constants `e` uses, a projection's structure among them, in the order of their
/// first occurrence left to right.
fn used_constants(st: &crate::env::Store, e: crate::expr::Expr) -> Vec<Name> {
    use crate::expr::E;
    let mut seen = rustc_hash::FxHashSet::default();
    let mut consts = rustc_hash::FxHashSet::default();
    let mut out = Vec::new();
    let mut todo = vec![e];
    while let Some(e) = todo.pop() {
        if !seen.insert(e) {
            continue;
        }
        match st.get(e) {
            E::Const(n, _) => if consts.insert(n) { out.push(n) },
            E::App(f, a) => todo.extend([a, f]),
            E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => todo.extend([b, d]),
            E::Let(_, t, v, b, _) => todo.extend([b, v, t]),
            E::Proj(s, _, x) => {
                if consts.insert(s) {
                    out.push(s);
                }
                todo.push(x);
            }
            E::MData(_, x) => todo.push(x),
            _ => {}
        }
    }
    out
}

/// The order in which Lean's `PersistentHashMap.foldl` visits keys of hashes `hashes` inserted in their order: its
/// trie's slots by the hashes' successive 5-bit digits, a slot of two or three keys a collision node of them in their
/// insertion order (one of a fourth key split into a node of slots, below depth 7).
fn stage_two_order(hashes: &[u64]) -> Vec<usize> {
    const BITS: usize = 5;
    const MAX_DEPTH: usize = 7;
    const MAX_COLLISIONS: usize = 4;
    enum Node { Entries(Vec<Slot>), Collision(Vec<usize>) }
    enum Slot { Null, Entry(usize), Ref(Box<Node>) }
    fn entries() -> Node { Node::Entries((0..1 << BITS).map(|_| Slot::Null).collect()) }
    fn insert(node: &mut Node, h: u64, depth: usize, k: usize, hashes: &[u64]) {
        match node {
            Node::Collision(keys) => {
                keys.push(k);
                if depth < MAX_DEPTH && keys.len() >= MAX_COLLISIONS {
                    let keys = std::mem::take(keys);
                    *node = entries();
                    for k in keys {
                        insert(node, hashes[k] >> (BITS * (depth - 1)), depth, k, hashes);
                    }
                }
            }
            Node::Entries(slots) => {
                let slot = &mut slots[(h & ((1 << BITS) - 1)) as usize];
                match slot {
                    Slot::Null => *slot = Slot::Entry(k),
                    Slot::Ref(n) => insert(n, h >> BITS, depth + 1, k, hashes),
                    &mut Slot::Entry(k0) => *slot = Slot::Ref(Box::new(Node::Collision(vec![k0, k]))),
                }
            }
        }
    }
    fn fold(node: &Node, out: &mut Vec<usize>) {
        match node {
            Node::Collision(keys) => out.extend(keys),
            Node::Entries(slots) => for slot in slots {
                match slot {
                    Slot::Null => {}
                    &Slot::Entry(k) => out.push(k),
                    Slot::Ref(n) => fold(n, out),
                }
            },
        }
    }
    let mut root = entries();
    for (k, &h) in hashes.iter().enumerate() {
        insert(&mut root, h, 1, k, hashes);
    }
    let mut out = Vec::with_capacity(hashes.len());
    fold(&root, &mut out);
    out
}

/// The axioms constant `c` depends on (`CollectAxioms.collect`): an imported declaration's from its module's
/// `exportedAxiomsExt` entries when they have it, else those of the constants its type and value (an inductive
/// type's: its constructors) use, and `c` itself when it is an axiom. A constant reached again while its own walk
/// runs contributes none, as in Lean.
fn axioms_of<C: Core>(rt: &mut Rt<H<C>>, env: O, ext: O, memo: &mut FxHashMap<Name, std::rc::Rc<[Name]>>, c: Name) -> R<std::rc::Rc<[Name]>> {
    if let Some(axs) = memo.get(&c) {
        return Ok(axs.clone());
    }
    if rt.elab().m.module_of(c).is_some() {
        let f = rt.find_str("Leap.importedAxiomsUnsafe").expect("Leap.importedAxiomsUnsafe");
        let n = lean_name(&mut rt.host, c);
        inc(env);
        inc(ext);
        inc(n);
        let r = helper(rt, f, &[env, ext, n])?;
        if !is_scalar(r) {
            let arr = unsafe { ctor_get(r, 0) };
            let axs: std::rc::Rc<[Name]> = (0..unsafe { array_size(arr) }).map(|i| native_name(&mut rt.host, unsafe { array_get(arr, i) })).collect();
            dec(r);
            memo.insert(c, axs.clone());
            return Ok(axs);
        }
    }
    memo.insert(c, std::rc::Rc::from([]));
    let (axiom, roots, ctors) = {
        let m = &rt.elab().m;
        match m.find(c) {
            None => (false, Vec::new(), Vec::new()),
            Some(k) => match &k.kind {
                Kind::Axiom => (true, vec![k.ty], Vec::new()),
                Kind::Def { value, .. } | Kind::Opaque { value, .. } => (false, vec![k.ty, *value], Vec::new()),
                Kind::Thm { value, .. } => (false, vec![k.ty, m.env().thm_value(m.st_ref(), value)], Vec::new()),
                Kind::Quot(_) => (false, Vec::new(), Vec::new()),
                Kind::Ctor { .. } | Kind::Rec { .. } => (false, vec![k.ty], Vec::new()),
                Kind::Induct { ctors, .. } => (false, vec![k.ty], ctors.to_vec()),
            },
        }
    };
    let mut acc = rustc_hash::FxHashSet::default();
    if axiom {
        acc.insert(c);
    }
    // Lean's `collectExpr` of each root in turn, then of the constructors.
    for root in roots {
        for n in used_constants(rt.elab().m.st_ref(), root) {
            acc.extend(axioms_of(rt, env, ext, memo, n)?.iter().copied());
        }
    }
    for n in ctors {
        acc.extend(axioms_of(rt, env, ext, memo, n)?.iter().copied());
    }
    let axs: std::rc::Rc<[Name]> = acc.into_iter().collect();
    memo.insert(c, axs.clone());
    Ok(axs)
}

/// Scan a mapped module's `Lean.IR.declMapExt` array for the IR declaration named `n`, caching the result on hit.
fn find_ir_decl_in_module<C: Core>(rt: &mut Rt<H<C>>, id: ModuleId, n: O) -> Option<O> {
    let ext_id = rt.host.exts.ext_names.get("Lean.IR.declMapExt")?;
    let decls = rt.host.exts.module_ir_entries.get(&id).and_then(|part| lookup_entry_part(part, ext_id))?;
    let target = NameKey(n);
    for k in 0..unsafe { array_size(decls) } {
        let d = unsafe { array_get(decls, k) };
        let decl_name = unsafe { ctor_get(d, 0) };
        if NameKey(decl_name) == target {
            rt.host.exts.build_ir_cache.entry(NameKey(decl_name)).or_insert_with(|| State::retain(d));
            return Some(d);
        }
    }
    None
}

/// The IR declaration named `n` (borrowed) that a finished build module exports.
pub fn build_ir_decl<C: Core>(rt: &mut Rt<H<C>>, n: O) -> Option<O> {
    if let Some(d) = rt.host.exts.build_ir_cache.get(&NameKey(n)) {
        return Some(d.0);
    }
    let key = ir_name_key_str(&lean_rt::name::name_string(n));
    if rt.host.exts.ir_owners.get(key).is_none() && rt.host.exts.has_unresolved_ir_unknown() {
        ensure_ir_for_name(rt, n, key, None);
    }
    let owner_ids: Vec<ModuleId> = rt.host.exts.ir_owners.get(key)?.as_slice().to_vec();
    for id in owner_ids {
        ensure_module_ir_by_id(rt, id);
        if let Some(d) = find_ir_decl_in_module(rt, id, n) {
            return Some(d);
        }
    }
    None
}

/// The module's full difference from the toolchain IR. A successful rename has no
/// differences and records the function pairs, from stock's names to ours.
#[derive(Default, serde::Serialize)]
pub struct IrDifference {
    pub missing: Vec<String>,
    pub extra: Vec<String>,
    pub differ: Vec<String>,
    pub extensions: Vec<String>,
    pub renamed: Vec<(String, String)>,
    /// Canonical code for the first five differing functions.
    pub shown: Vec<(String, String, String)>,
}

impl IrDifference {
    pub fn is_empty(&self) -> bool {
        self.missing.is_empty() && self.extra.is_empty() && self.differ.is_empty() && self.extensions.is_empty()
    }
}

pub fn ir_difference<C: Core>(
    rt: &mut Rt<H<C>>, module: &str, known: &[(Name, Name)],
) -> Result<IrDifference, String> {
    use super::ir_compare::{self as cmp, Symbols, decl_name};
    use lean_rt::name::{NameKey, name_string};
    let id = rt.host.exts.module_names.ids.get(module).copied()
        .ok_or_else(|| format!("no IR entries of {module}"))?;
    ensure_module_ir_by_id(rt, id);
    let mut ours: FxHashMap<String, O> = rt.host.exts.module_ir_entries.get(&id)
        .ok_or_else(|| format!("no IR entries of {module}"))?
        .iter()
        .map(|&(ext_id, arr)| (rt.host.exts.ext_names.name(ext_id).to_owned(), arr))
        .collect();
    let olean = rt.host.im.find_olean(module).map_err(|e| format!("{e}"))?
        .ok_or_else(|| format!("stock's .olean of {module} is not on the search path"))?;
    let stock_ir = rt.host.im.find_ir(module).map_err(|e| format!("{e}"))?;
    let stock_root = stock_ir.as_ref().map_or(olean[2].root, |ir| ir.root);
    let mut stock = Images::index_entries(unsafe { ctor_get(stock_root, lean_rt::region::module_data::ENTRIES) });
    const INIT: &str = "Lean.regularInitAttr";
    const BUILTIN_INIT: &str = "Lean.builtinInitAttr";
    const EXPORT: &str = "Lean.exportAttr";
    const EXTERN: &str = "Lean.externAttr";
    // Some code-generation metadata is in the private module data, not in the .ir entries.
    if let Some(id) = rt.host.exts.module_names.ids.get(module).copied() {
        ensure_module_entries_by_id(rt, id);
    }
    if stock_ir.is_some() {
        let private = Images::index_entries(unsafe { ctor_get(olean[2].root, lean_rt::region::module_data::ENTRIES) });
        for attr in [BUILTIN_INIT, EXPORT, EXTERN] {
            if let Some(&a) = private.get(attr) { stock.insert(attr.to_owned(), a); }
            if let Some(ext_id) = rt.host.exts.ext_names.get(attr)
                && let Some(a) = rt.host.exts.module_names.ids.get(module)
                    .and_then(|id| rt.host.exts.module_entries.get(id))
                    .and_then(|p| lookup_entry_part(&p[2], ext_id))
            {
                ours.insert(attr.to_owned(), a);
            }
        }
    } else if let Some(id) = rt.host.exts.module_names.ids.get(module).copied() {
        ensure_module_cold_entries_by_id(rt, id);
        // Legacy module: `Section::Ir` holds `Lean.IR.declMapExt`, while other private entries live in `Section::Entries`/`Section::ColdEntries`.
        if let Some(private) = rt.host.exts.module_entries.get(&id).map(|p| &p[2]) {
            for &(ext_id, a) in private.iter() {
                ours.entry(rt.host.exts.ext_names.name(ext_id).to_owned()).or_insert(a);
            }
        }
        if let Some(private) = rt.host.exts.module_cold_entries.get(&id).map(|p| &p[2]) {
            for &(ext_id, a) in private.iter() {
                ours.entry(rt.host.exts.ext_names.name(ext_id).to_owned()).or_insert(a);
            }
        }
    }
    let entries = |m: &FxHashMap<String, O>, k: &str| -> Vec<O> {
        m.get(k).map_or(Vec::new(), |&a| (0..unsafe { array_size(a) }).map(|i| unsafe { array_get(a, i) }).collect())
    };
    let ir = "Lean.IR.declMapExt";
    let [left, right] = [&ours, &stock].map(|m| entries(m, ir));
    let names: FxHashMap<_, _> = right.iter().map(|&d| (decl_name(d), d)).collect();
    let ours_names: FxHashSet<_> = left.iter().map(|&d| decl_name(d)).collect();
    let mut out = IrDifference::default();
    let canon = rt.find_str("Leap.canonIRDecl").expect("Leap.canonIRDecl");
    let canonical = |rt: &mut Rt<H<C>>, o| -> Result<Obj, String> {
        inc(o);
        rt.call(canon, &[o as u64]).map(|v| unsafe { Obj::from_raw(v as O) })
            .map_err(|lean_rt::interp::Trap(t)| t)
    };
    for &d in &left {
        let n = decl_name(d);
        let Some(&e) = names.get(&n) else {
            out.extra.push(name_string(n.0));
            continue;
        };
        if cmp::same(d, e) { continue; }
        let a = canonical(rt, d)?;
        let b = canonical(rt, e)?;
        if cmp::same(a.borrow().raw(), b.borrow().raw()) { continue; }
        let name = name_string(n.0);
        if out.shown.len() < 5 {
            let f = rt.find_str("Lean.IR.declToString").expect("Lean.IR.declToString");
            let mut show = |o: Obj| -> Result<String, String> {
                let s = rt.call(f, &[o.into_raw() as u64]).map_err(|lean_rt::interp::Trap(t)| t)? as O;
                let text = unsafe { str_ref(s) }.to_owned();
                dec(s);
                Ok(text)
            };
            out.shown.push((name.clone(), show(a)?, show(b)?));
        }
        out.differ.push(name);
    }
    out.missing = right.iter().map(|&d| decl_name(d)).filter(|n| !ours_names.contains(n)).map(|n| name_string(n.0)).collect();

    let mut exts: Vec<_> = ours.keys().chain(stock.keys()).filter(|k| k.as_str() != ir).collect();
    exts.sort();
    exts.dedup();
    let mut metadata = Vec::new();
    let mut fixed_difference = false;
    for ext in exts {
        let a = entries(&ours, ext);
        let b = entries(&stock, ext);
        let by_name = matches!(ext.as_str(), INIT | BUILTIN_INIT | EXPORT | EXTERN);
        let equal = a.len() == b.len() && a.iter().zip(&b).all(|(&x, &y)| cmp::same(x, y));
        if by_name {
            if !equal { out.extensions.push(ext.clone()); }
            fixed_difference |= a.len() != b.len();
            metadata.push((ext.as_str(), a, b));
            continue;
        }
        if equal { continue; }
        if matches!(ext.as_str(), "Lean.Compiler.LCNF.baseExt" | "Lean.Compiler.LCNF.monoExt" | "Lean.Compiler.LCNF.impureSigExt")
            && a.len() == b.len()
        {
            let mod_name = rt.elab().module;
            let env = environment(rt, mod_name).map_err(|lean_rt::interp::Trap(t)| t)?;
            let f = rt.find_str("Leap.sameLCNFEntries").expect("Leap.sameLCNFEntries");
            let name = rt.elab().n(ext);
            let n = lean_name(&mut rt.host, name);
            inc(n);
            let left = State::retain(ours[ext]).into_object();
            let right = State::retain(stock[ext]).into_object();
            let value = helper(rt, f, &[env.into_object(), n, left, right, bx(0)]).map_err(|lean_rt::interp::Trap(t)| t)?;
            let same = est_value(rt, value, "LCNF comparison").map_err(|lean_rt::interp::Trap(t)| t)?;
            if unbx(same) != 0 { continue; }
        }
        out.extensions.push(ext.clone());
        fixed_difference = true;
    }
    if out.is_empty() || fixed_difference {
        return Ok(out);
    }

    let make_symbols = |rt: &mut Rt<H<C>>, decls| Symbols::new(decls, |key| {
        let n = native_name(&mut rt.host, key.0);
        let names = &rt.elab().m.st_ref().names;
        crate::build::equiv::auxiliary(names, n)
    });
    let [left, right] = [left, right].map(|ds| make_symbols(rt, ds));
    let mut roots = Vec::new();
    for (_, a, b) in metadata.iter().filter(|(ext, _, _)| matches!(*ext, INIT | BUILTIN_INIT)) {
        for (&a, &b) in a.iter().zip(b) {
            cmp::same_init(a, b, |a, b| { roots.push((a, b)); true });
        }
    }
    let mut mappings: FxHashMap<_, _> = known.iter().map(|&(a, b)| {
        (NameKey(lean_name(&mut rt.host, a)), NameKey(lean_name(&mut rt.host, b)))
    }).collect();
    // Imported renames and declaration-derived roots must be injective. Local IR copies are checked
    // from their code and use sites below.
    let mut unique = FxHashSet::default();
    let shared: FxHashSet<_> = mappings.values().copied().filter(|n| !unique.insert(*n)).collect();
    mappings.retain(|_, ours| !shared.contains(ours));
    for (&stock, &ours) in &mappings {
        if left.find(ours).is_some() && right.find(stock).is_some() {
            roots.push((ours, stock));
        }
    }
    let global = |a, b| cmp::same_import(a, b, &mappings);
    let mut left_code: Vec<Option<Obj>> = (0..left.decls.len()).map(|_| None).collect();
    let mut right_code: Vec<Option<Obj>> = (0..right.decls.len()).map(|_| None).collect();
    let mut error = None;
    let compatible_metadata = |name: &dyn Fn(NameKey, NameKey) -> bool| metadata.iter().all(|(ext, a, b)| {
        if matches!(*ext, INIT | BUILTIN_INIT) {
            a.iter().zip(b).all(|(&x, &y)| cmp::same_init(x, y, name))
        } else {
            a.iter().all(|&x| b.iter().any(|&y| unsafe {
                name(NameKey(ctor_get(x, 0)), NameKey(ctor_get(y, 0)))
                    && cmp::same(ctor_get(x, 1), ctor_get(y, 1))
            }))
        }
    });
    let pairs = cmp::bijection(&left, &right, |side, i| {
        let (cache, source) = match side {
            cmp::Side::Ours => (&mut left_code[i], left.decls[i]),
            cmp::Side::Stock => (&mut right_code[i], right.decls[i]),
        };
        if cache.is_none() {
            match canonical(rt, source) {
                Ok(d) => *cache = Some(d),
                Err(e) => error = Some(e),
            }
        }
        cache.as_ref().map_or(source, |d| d.borrow().raw())
    }, &global, &roots, &compatible_metadata);
    if let Some(error) = error { return Err(error); }
    let pairs = if pairs.is_none() && stock_ir.is_some() {
        let array = |o| (0..unsafe { array_size(o) }).map(move |i| unsafe { array_get(o, i) });
        let mut protected = [Vec::new(), Vec::new()];
        // The olean's IR entries include the compiler's public signatures, even
        // when the corresponding bodies live in the separate IR image.
        for level in &olean {
            if let Some(ds) = Images::entries(level.root, ir) {
                protected[1].extend(array(ds).map(decl_name));
            }
            let consts = unsafe { ctor_get(level.root, lean_rt::region::module_data::CONST_NAMES) };
            protected[1].extend(array(consts).map(NameKey));
        }
        if let Some(id) = rt.host.exts.module_names.ids.get(module).copied() {
            ensure_module_entries_by_id(rt, id);
            if let Some(ext_id) = rt.host.exts.ext_names.get(ir)
                && let Some(levels) = rt.host.exts.module_entries.get(&id)
            {
                for level in levels {
                    if let Some(ds) = lookup_entry_part(level, ext_id) {
                        protected[0].extend(array(ds).map(decl_name));
                    }
                }
            }
        }
        let current = rt.elab().module;
        let names = rt.elab().m.module_constants(current, true);
        protected[0].extend(names.into_iter().map(|n| NameKey(lean_name(&mut rt.host, n))));
        for (ext, ours, stock) in &metadata {
            for (out, entries) in protected.iter_mut().zip([ours, stock]) {
                for &entry in entries {
                    out.push(NameKey(unsafe { ctor_get(entry, 0) }));
                    if matches!(*ext, INIT | BUILTIN_INIT) {
                        out.push(NameKey(unsafe { ctor_get(entry, 1) }));
                    }
                }
            }
        }
        let [ours, stock] = protected;
        let allowed = [cmp::closure_candidates(&left.decls, ours), cmp::closure_candidates(&right.decls, stock)];
        let [ours_count, stock_count] = allowed.each_ref().map(|a| unsafe { array_size(a.borrow().raw()) });
        if ours_count.min(stock_count) > 0 && left.decls.len() - ours_count == right.decls.len() - stock_count {
            let canon = rt.find_str("Leap.canonIRClosures").expect("Leap.canonIRClosures");
            let canonical = |rt: &mut Rt<H<C>>, symbols: &Symbols, allowed: &Obj| {
                let decls = Obj::array(symbols.decls.iter().map(|&d| {
                    inc(d);
                    unsafe { Obj::from_raw(d) }
                }));
                rt.call_borrowing(canon, &[decls.borrow().raw() as u64, allowed.borrow().raw() as u64])
                    .map(|v| unsafe { Obj::from_raw(v as O) }).map_err(|lean_rt::interp::Trap(t)| t)
            };
            let a = canonical(rt, &left, &allowed[0])?;
            let b = canonical(rt, &right, &allowed[1])?;
            let eligible = allowed.each_ref().map(|names| {
                array(names.borrow().raw()).map(NameKey).collect::<Vec<_>>()
            });
            let code = |side, i| unsafe {
                array_get(match side { cmp::Side::Ours => a.borrow().raw(), cmp::Side::Stock => b.borrow().raw() }, i)
            };
            let finish = |name: &dyn Fn(NameKey, NameKey) -> bool| {
                compatible_metadata(name) && eligible[0].iter().all(|&x| eligible[1].iter().any(|&y| name(x, y)))
                    && eligible[1].iter().all(|&y| eligible[0].iter().any(|&x| name(x, y)))
            };
            if left.decls.len() == right.decls.len() {
                cmp::bijection(&left, &right, code, &global, &roots, finish)
            } else {
                cmp::fold_duplicates(&left, &right, code, &global, &roots, finish, [&eligible[0], &eligible[1]])
            }
        } else {
            None
        }
    } else {
        pairs
    };
    if let Some(pairs) = pairs {
        let mut renamed: Vec<_> = pairs.into_iter().map(|(a, b)| (name_string(b.0), name_string(a.0))).collect();
        renamed.sort();
        return Ok(IrDifference { renamed, ..IrDifference::default() });
    }
    Ok(out)
}

/// The build's modules among those module `module`'s environment imports.
pub fn build_imports<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<Vec<String>> {
    let builds: Vec<Name> = imported(rt, module)?.srcs.iter().filter_map(|(s, _)| match s { Src::Build(n) => Some(*n), Src::Image(_) => None }).collect();
    Ok(builds.into_iter().map(|n| lean_rt::name::name_string(lean_name(&mut rt.host, n))).collect())
}

/// Unmapped `Section::Ir` descriptor for a build module, mapped on first IR access.
#[derive(Clone)]
pub struct PendingModuleIr {
    pub path: std::path::PathBuf,
    pub offset: usize,
    pub len: usize,
    pub hash: [u8; 32],
    pub immutable: Option<bool>,
    pub exts: Option<Vec<String>>,
    pub decls: Option<Vec<String>>,
}

fn index_ir_decls_owners<C: Core>(rt: &mut Rt<H<C>>, id: ModuleId, part: &[(u16, O)]) {
    let Some(ext_id) = rt.host.exts.ext_names.get("Lean.IR.declMapExt") else { return };
    let Some(decls) = lookup_entry_part(part, ext_id) else { return };
    for k in 0..unsafe { array_size(decls) } {
        let d = unsafe { array_get(decls, k) };
        let name = lean_rt::name::name_string(unsafe { ctor_get(d, 0) });
        rt.host.exts.ir_owners.insert(&name, id);
    }
    rt.host.exts.owners_revision += 1;
}

/// Map module `id`'s deferred `Section::Ir` if it has not been mapped yet, without mutating inherited zygote maps.
fn ensure_module_ir_by_id<C: Core>(rt: &mut Rt<H<C>>, id: ModuleId) {
    if rt.host.exts.module_ir_entries.get(&id).is_some() {
        return;
    }
    let Some(pending) = rt.host.exts.pending_module_ir.get(&id).cloned() else { return };
    let file = std::fs::File::open(&pending.path)
        .unwrap_or_else(|e| panic!("{}: {}: {e}", rt.host.exts.module_name(id), pending.path.display()));
    let region = lean_rt::region::map_section(&pending.path, &file, pending.offset, pending.len, &pending.hash)
        .unwrap_or_else(|e| panic!("{}: mapping its IR: {e}", rt.host.exts.module_name(id)));
    let immutable = pending.immutable.unwrap_or_else(|| !lean_rt::region::holds_mutable_cells(&region));
    if immutable { rt.host.hs.register_export(region); }
    let part = compact_entries(&mut rt.host.exts.ext_names, region.root);
    let was_unknown = rt.host.exts.pending_module_ir_unknown.contains(&id)
        && rt.host.exts.resolved_ir_unknown.insert(id);
    if was_unknown {
        index_ir_decls_owners(rt, id, &part);
    }
    rt.host.exts.module_ir_entries.insert(id, part);
}

/// Fallback for legacy artifacts without `ModuleData.ir_decls`: map pending unknown modules until `key` is found.
fn ensure_ir_for_name<C: Core>(rt: &mut Rt<H<C>>, n: O, key: u128, only_module: Option<Name>) {
    if !rt.host.exts.has_unresolved_ir_unknown() { return; }
    // Try walking prefixes of `n` (e.g., `Foo.bar._boxed` -> `Foo.bar`) to find its owning built module in O(1).
    let mut cur = n;
    while !is_scalar(cur) {
        if let Some(native) = super::syntax::known_native_name(&mut rt.host, cur) {
            if let Some(owner_mod) = rt.elab().m.module_of(native) {
                let owner_name = rt.elab().m.st_ref().names.display(owner_mod);
                if let Some(&id) = rt.host.exts.module_names.ids.get(owner_name.as_str())
                    && rt.host.exts.pending_module_ir_unknown.contains(&id)
                    && !rt.host.exts.resolved_ir_unknown.contains(&id)
                {
                    ensure_module_ir_by_id(rt, id);
                    if rt.host.exts.ir_owners.get(key).is_some() {
                        return;
                    }
                }
            }
        }
        cur = unsafe { ctor_get(cur, 0) };
    }
    // Fallback: map remaining unknown pending IR modules (scoped to `only_module`'s imports when known).
    let to_load: Vec<ModuleId> = match only_module.and_then(|m| rt.host.exts.headers.get(&m.0)) {
        Some(header) => {
            let names: Vec<Name> = header.by_native_module.keys().copied().collect();
            names.into_iter()
                .filter_map(|m| {
                    let text = rt.elab().m.st_ref().names.display(m);
                    let id = rt.host.exts.module_names.ids.get(text.as_str()).copied()?;
                    (rt.host.exts.pending_module_ir_unknown.contains(&id)
                        && !rt.host.exts.resolved_ir_unknown.contains(&id))
                        .then_some(id)
                })
                .collect()
        }
        None => rt.host.exts.pending_module_ir_unknown.iter()
            .copied()
            .filter(|id| !rt.host.exts.resolved_ir_unknown.contains(id))
            .collect(),
    };
    for id in to_load {
        ensure_module_ir_by_id(rt, id);
        if rt.host.exts.ir_owners.get(key).is_some() {
            return;
        }
    }
}

/// Install a module built on our stack, from the entries region of its artifact (the mapped result of `module_export`,
/// of content hash `content`), for its importers: this process's own or a lane's. A region this process compacted
/// without mutable cells (`immutable`) is registered as an exported image. Its `Section::Ir` (`pending_ir`) stays
/// unmapped until first IR access.
pub fn install_module_entries<C: Core>(
    rt: &mut Rt<H<C>>, module: &str, region: lean_rt::region::Region, content: [u8; 32],
    immutable: bool, pending_cold: Option<PendingModuleColdEntries>, has_cold_split: bool,
    pending_ir: Option<PendingModuleIr>,
) {
    if immutable { rt.host.hs.register_export(region); }
    add_module_entries(rt, module, region.root, content, pending_cold, has_cold_split, pending_ir);
}

/// Take what build module `module` exports (the mapped result of `module_export`, of content hash `content`) for its
/// importers.
fn add_module_entries<C: Core>(
    rt: &mut Rt<H<C>>, module: &str, root: O, content: [u8; 32],
    pending_cold: Option<PendingModuleColdEntries>, has_cold_split: bool, pending_ir: Option<PendingModuleIr>,
) {
    let id = rt.host.exts.intern_module(module);
    rt.host.exts.module_entries_content.insert(id, content);
    super::drop_records(module);
    forget_record_entries(rt);
    index_module_entries(rt, module, root, pending_cold, has_cold_split, pending_ir);
}

fn compact_module_entries_parts(ext_names: &mut ExtNames, root: O) -> [ModuleEntryPart; 3] {
    [0, 1, 2].map(|k| compact_entries(ext_names, unsafe { ctor_get(root, k) }))
}

/// Map module `id`'s deferred `Section::Entries` if it has not been mapped yet, without mutating inherited zygote maps.
fn ensure_module_entries_by_id<C: Core>(rt: &mut Rt<H<C>>, id: ModuleId) {
    if rt.host.exts.module_entries.get(&id).is_some() {
        return;
    }
    let Some(pending) = rt.host.exts.pending_module_entries.get(&id).cloned() else { return };
    let file = std::fs::File::open(&pending.path)
        .unwrap_or_else(|e| panic!("{}: {}: {e}", rt.host.exts.module_name(id), pending.path.display()));
    let region = lean_rt::region::map_section(&pending.path, &file, pending.offset, pending.len, &pending.hash)
        .unwrap_or_else(|e| panic!("{}: mapping its entries: {e}", rt.host.exts.module_name(id)));
    let immutable = pending.immutable.unwrap_or_else(|| !lean_rt::region::holds_mutable_cells(&region));
    if immutable { rt.host.hs.register_export(region); }
    let parts = compact_module_entries_parts(&mut rt.host.exts.ext_names, region.root);
    rt.host.exts.module_entries.insert(id, parts);
}

/// Map module `id`'s deferred `Section::ColdEntries` if it has not been mapped yet, without mutating inherited zygote maps.
fn ensure_module_cold_entries_by_id<C: Core>(rt: &mut Rt<H<C>>, id: ModuleId) {
    if rt.host.exts.module_cold_entries.get(&id).is_some() {
        return;
    }
    let Some(pending) = rt.host.exts.pending_module_cold_entries.get(&id).cloned() else { return };
    let file = std::fs::File::open(&pending.path)
        .unwrap_or_else(|e| panic!("{}: {}: {e}", rt.host.exts.module_name(id), pending.path.display()));
    let region = lean_rt::region::map_section(&pending.path, &file, pending.offset, pending.len, &pending.hash)
        .unwrap_or_else(|e| panic!("{}: mapping its cold entries: {e}", rt.host.exts.module_name(id)));
    let immutable = pending.immutable.unwrap_or_else(|| !lean_rt::region::holds_mutable_cells(&region));
    if immutable { rt.host.hs.register_export(region); }
    let parts = compact_module_entries_parts(&mut rt.host.exts.ext_names, region.root);
    rt.host.exts.module_cold_entries.insert(id, parts);
}

/// Look up a cold extension in module `id`'s `Section::ColdEntries`.
/// Returns `None` if `id` is a legacy artifact without a cold-entries split (caller falls back to `Section::Entries`),
/// or `Some(opt_arr)` if `id` has a cold split (absent without mapping when `exts` excludes `name`).
fn module_cold_entries_opt<C: Core>(rt: &mut Rt<H<C>>, id: ModuleId, level: OLeanLevel, name: &str) -> Option<Option<O>> {
    if rt.host.exts.module_cold_entries.get(&id).is_none() {
        let pending = rt.host.exts.pending_module_cold_entries.get(&id)?;
        if let Some(exts) = &pending.exts {
            let Some(ext_id) = rt.host.exts.ext_names.get(name) else {
                return Some(None);
            };
            if !exts.contains(&ext_id) {
                return Some(None);
            }
        }
        ensure_module_cold_entries_by_id(rt, id);
    }
    let ext_id = match rt.host.exts.ext_names.get(name) {
        Some(ext_id) => ext_id,
        None => return Some(None),
    };
    let found = rt.host.exts.module_cold_entries.get(&id)
        .and_then(|parts| lookup_entry_part(&parts[level as usize], ext_id));
    Some(found)
}

fn install_pending_cold<C: Core>(
    rt: &mut Rt<H<C>>, id: ModuleId, pending_cold: Option<PendingModuleColdEntries>, has_cold_split: bool,
) {
    rt.host.exts.pending_module_cold_entries.remove_own(&id);
    rt.host.exts.module_cold_entries.remove_own(&id);
    if let Some(pending) = pending_cold {
        if pending.exts.as_ref().is_some_and(Vec::is_empty) {
            rt.host.exts.module_cold_entries.insert(id, [Box::new([]), Box::new([]), Box::new([])]);
        } else {
            let exts = pending.exts.map(|list| {
                list.iter().map(|e| rt.host.exts.ext_names.intern(e)).collect::<Vec<_>>().into_boxed_slice()
            });
            rt.host.exts.pending_module_cold_entries.insert(id, StoredPendingIr {
                path: pending.path,
                offset: pending.offset,
                len: pending.len,
                hash: pending.hash,
                immutable: pending.immutable,
                exts,
            });
        }
    } else if has_cold_split {
        // Artifact uses the cold-entries split and has zero cold entries: mark empty so cold queries never map `Section::Entries`.
        rt.host.exts.module_cold_entries.insert(id, [Box::new([]), Box::new([]), Box::new([])]);
    }
}

/// Install a build module's deferred `Section::Entries`, `Section::ColdEntries`, and `Section::Ir` descriptors
/// without mapping any of them in the zygote; each section is mapped lazily in the first lane that reads it.
pub fn install_pending_module_entries<C: Core>(
    rt: &mut Rt<H<C>>, module: &str, pending_entries: PendingModuleEntries, content: [u8; 32],
    pending_cold: Option<PendingModuleColdEntries>, has_cold_split: bool, pending_ir: Option<PendingModuleIr>,
) {
    let id = rt.host.exts.intern_module(module);
    rt.host.exts.module_entries_content.insert(id, content);
    super::drop_records(module);
    forget_record_entries(rt);
    rt.host.exts.module_entries.remove_own(&id);
    rt.host.exts.pending_module_entries.insert(id, pending_entries);
    install_pending_cold(rt, id, pending_cold, has_cold_split);
    if let Some(pending) = pending_ir {
        install_pending_ir(rt, id, pending);
    }
}

fn install_pending_ir<C: Core>(rt: &mut Rt<H<C>>, id: ModuleId, pending: PendingModuleIr) {
    // Clear any previously indexed or pending IR entries for `module` (e.g., replaced by a stand-in) and defer mapping.
    let had_old = rt.host.exts.pending_module_ir.remove_own(&id).is_some()
        | rt.host.exts.module_ir_entries.remove_own(&id).is_some()
        | rt.host.exts.pending_module_ir_unknown.remove(&id);
    if had_old {
        rt.host.exts.resolved_ir_unknown.remove(&id);
        rt.host.exts.ir_owners.remove_module(id);
        rt.host.exts.build_ir_cache.clear();
        rt.host.exts.owners_revision += 1;
    }
    if pending.exts.as_ref().is_some_and(Vec::is_empty) {
        rt.host.exts.module_ir_entries.insert(id, Box::new([]));
    } else {
        let exts = pending.exts.map(|list| {
            list.iter().map(|e| rt.host.exts.ext_names.intern(e)).collect::<Vec<_>>().into_boxed_slice()
        });
        match pending.decls {
            Some(decls) => {
                if !decls.is_empty() {
                    for name in &decls {
                        rt.host.exts.ir_owners.insert(name, id);
                    }
                    rt.host.exts.owners_revision += 1;
                }
            }
            None => {
                rt.host.exts.pending_module_ir_unknown.insert(id);
            }
        }
        rt.host.exts.pending_module_ir.insert(id, StoredPendingIr {
            path: pending.path,
            offset: pending.offset,
            len: pending.len,
            hash: pending.hash,
            immutable: pending.immutable,
            exts,
        });
    }
}

fn index_module_entries<C: Core>(
    rt: &mut Rt<H<C>>, module: &str, root: O,
    pending_cold: Option<PendingModuleColdEntries>, has_cold_split: bool, pending_ir: Option<PendingModuleIr>,
) {
    let parts = compact_module_entries_parts(&mut rt.host.exts.ext_names, root);
    let id = rt.host.exts.intern_module(module);
    rt.host.exts.pending_module_entries.remove_own(&id);
    rt.host.exts.module_entries.insert(id, parts);
    install_pending_cold(rt, id, pending_cold, has_cold_split);
    if let Some(pending) = pending_ir {
        install_pending_ir(rt, id, pending);
    } else if unsafe { ctor_num_objs(root) >= 4 } {
        let part = compact_entries(&mut rt.host.exts.ext_names, unsafe { ctor_get(root, 3) });
        if rt.host.exts.module_ir_entries.remove_own(&id).is_some() {
            rt.host.exts.ir_owners.remove_module(id);
            rt.host.exts.build_ir_cache.clear();
        }
        index_ir_decls_owners(rt, id, &part);
        rt.host.exts.module_ir_entries.insert(id, part);
    }
}

/// The entries build module `module`'s private part (`.olean.private`, what importing all of it sees) holds for extension
/// `name` (borrowed), when it has any: its private declarations' with the others'.
fn module_private_entries<C: Core>(rt: &mut Rt<H<C>>, module: &str, name: &str) -> Option<O> {
    let id = *rt.host.exts.module_names.ids.get(module)?;
    if is_cold_entry_ext(name)
        && let Some(es) = module_cold_entries_opt(rt, id, OLeanLevel::Private, name)
    {
        return es;
    }
    ensure_module_entries_by_id(rt, id);
    if let Some(ext_id) = rt.host.exts.ext_names.get(name)
        && let Some(es) = rt.host.exts.module_entries.get(&id)
            .and_then(|parts| lookup_entry_part(&parts[OLeanLevel::Private as usize], ext_id))
    {
        return Some(es);
    }
    if name == "Lean.IR.declMapExt" {
        return module_ir_entries(rt, module, name);
    }
    None
}

/// The entries build module `module`'s `.ir` holds for extension `name` (borrowed), when it has any.
fn module_ir_entries<C: Core>(rt: &mut Rt<H<C>>, module: &str, name: &str) -> Option<O> {
    let id = *rt.host.exts.module_names.ids.get(module)?;
    if rt.host.exts.module_ir_entries.get(&id).is_none() {
        let pending = rt.host.exts.pending_module_ir.get(&id)?;
        if let Some(exts) = &pending.exts {
            let ext_id = rt.host.exts.ext_names.get(name)?;
            if !exts.contains(&ext_id) {
                return None;
            }
        }
        ensure_module_ir_by_id(rt, id);
    }
    let ext_id = rt.host.exts.ext_names.get(name)?;
    rt.host.exts.module_ir_entries.get(&id).and_then(|part| lookup_entry_part(part, ext_id))
}

/// Partition an `Array (Name × Array Entry)` into `(hot, optional_cold, cold_exts, optional_decl_map)`.
fn split_entries(entries: O, extract_decl_map: bool) -> (O, Option<O>, Vec<String>, Option<O>) {
    let mut hot = Vec::new();
    let mut cold = Vec::new();
    let mut cold_exts = Vec::new();
    let mut decl_map = Vec::new();
    for k in 0..unsafe { array_size(entries) } {
        let pair = unsafe { array_get(entries, k) };
        let name = lean_rt::name::name_string(unsafe { ctor_get(pair, 0) });
        inc(pair);
        if extract_decl_map && name == "Lean.IR.declMapExt" {
            decl_map.push(pair);
        } else if is_cold_entry_ext(&name) {
            cold_exts.push(name);
            cold.push(pair);
        } else {
            hot.push(pair);
        }
    }
    let hot_arr = lean_rt::prims::array::mk_array(&hot);
    let cold_arr = (!cold.is_empty()).then(|| lean_rt::prims::array::mk_array(&cold));
    let ir_arr = extract_decl_map.then(|| lean_rt::prims::array::mk_array(&decl_map));
    (hot_arr, cold_arr, cold_exts, ir_arr)
}

/// The entries stock's build of `module`, standing in for ours, exports (its `.olean` parts' entries and its IR's), laid
/// out as [`module_export`] lays out a built module's, for the stand-in's artifact (`(entries_root, cold_root, cold_exts, ir_root)`).
pub fn stand_in_export<C: Core>(rt: &mut Rt<H<C>>, module: &str) -> Result<(O, Option<O>, Vec<String>, O), String> {
    let parts = rt.host.im.find_olean(module).map_err(|e| format!("{e}"))?
        .ok_or_else(|| format!("stock's .olean of {module} is not on the search path"))?;
    let stock_ir = rt.host.im.find_ir(module).map_err(|e| format!("{e}"))?;
    Ok(stock_export([parts[0].root, parts[1].root, parts[2].root], stock_ir.map(|ir| ir.root)))
}

/// The entries of a module of stock's build, from the `ModuleData` of its `.olean` parts `levels` (exported, server,
/// private) and of its `.ir` (none outside the module system), all borrowed: `(entries_root, cold_root, cold_exts, ir_root)`
/// as [`module_export`] lays them out. Without an `.ir`, the IR entries are the private part's `Lean.IR.declMapExt`.
pub fn stock_export(levels: [O; 3], ir: Option<O>) -> (O, Option<O>, Vec<String>, O) {
    let entries = |r: O| unsafe { ctor_get(r, lean_rt::region::module_data::ENTRIES) };
    match ir {
        Some(ir) => {
            let split = levels.map(|r| split_entries(entries(r), false));
            let hot = mk(0, &[split[0].0, split[1].0, split[2].0], 0);
            let mut cold_exts: Vec<String> = split.iter().flat_map(|(_, _, exts, _)| exts.iter().cloned()).collect();
            cold_exts.sort_unstable();
            cold_exts.dedup();
            let cold = (!cold_exts.is_empty()).then(|| {
                let c = split.map(|(_, c, _, _)| c.unwrap_or_else(|| lean_rt::prims::array::mk_array(&[])));
                mk(0, &c, 0)
            });
            let ir_entries = entries(ir);
            inc(ir_entries);
            (hot, cold, cold_exts, ir_entries)
        }
        None => {
            let (hot, cold, mut cold_exts, ir_entries) = split_entries(entries(levels[2]), true);
            cold_exts.sort_unstable();
            cold_exts.dedup();
            let triple = |x: O| {
                inc(x);
                inc(x);
                mk(0, &[x, x, x], 0)
            };
            (triple(hot), cold.map(triple), cold_exts, ir_entries.expect("decl map entries"))
        }
    }
}

/// Take a stand-in's entries, the region [`stand_in_export`] laid out, mapped from its artifact.
pub fn add_stand_in_entries<C: Core>(
    rt: &mut Rt<H<C>>, module: &str, root: O,
    pending_cold: Option<PendingModuleColdEntries>, has_cold_split: bool, pending_ir: Option<PendingModuleIr>,
) {
    forget_record_entries(rt);
    index_module_entries(rt, module, root, pending_cold, has_cold_split, pending_ir);
}

/// Run the Lean function `f` of an `IO` (`EStateM`) type on `args`: its value (owned), or its `IO.Error` as a trap
/// naming `what`. Host code reads a Lean IO function's result only through this, never the result's fields.
pub(super) fn call_io<C: Core>(rt: &mut Rt<H<C>>, f: u32, args: &[u64], what: &str) -> R<O> {
    let out = rt.call(f, args)? as O;
    est_value(rt, out, what)
}

/// The value of an `IO` result (consumed), or a trap with its error.
pub(super) fn est_value<C: Core>(rt: &mut Rt<H<C>>, out: O, what: &str) -> R<O> {
    unsafe {
        if tag(out) != 0 {
            let e = ctor_get(out, 0);
            inc(e);
            dec(out);
            return io_error_trap(rt, e, what);
        }
        let v = ctor_get(out, 0);
        inc(v);
        dec(out);
        Ok(v)
    }
}

/// The trap of `IO.Error` `e` (owned), which building `what` threw.
pub(super) fn io_error_trap<C: Core, T>(rt: &mut Rt<H<C>>, e: O, what: &str) -> R<T> {
    let s = rt.call(rt.host.fns.io_error_to_string, &[e as u64])? as O;
    let m = format!("building {what} failed: {}", unsafe { str_ref(s) });
    dec(s);
    trap(m)
}

/// The persistent extension (`PersistentEnvExtension`, borrowed) whose environment extension has index `i`.
fn persistent_ext<C: Core>(rt: &mut Rt<H<C>>, i: usize) -> R<Option<O>> {
    let r = rt.call(rt.host.fns.pexts_ref, &[])? as O;
    let pexts = State::reference_value(r);
    Ok(rt.host.exts.persistent_descriptor(pexts.0, i))
}

/// The name of persistent extension `i`, if `i` is registered in `persistentEnvExtensionsRef`.
fn persistent_ext_name<C: Core>(rt: &mut Rt<H<C>>, i: usize) -> R<Option<String>> {
    let Some(p) = persistent_ext(rt, i)? else { return Ok(None) };
    Ok(Some(lean_rt::name::name_string(unsafe { ctor_get(p, 1) })))
}

/// The state of extension `ext` among the IR extension states (`irBaseExts`) of module `module`'s environment: its
/// initial state with each imported module's entries in its IR data (`setImportedEntries` on the IR data, read by
/// `getModuleIREntries`).
fn ir_state<C: Core>(rt: &mut Rt<H<C>>, module: Name, ext: O) -> R<O> {
    let i = ext_idx(ext);
    if let Some(s) = rt.host.exts.ir_states.get(&(module.0, i)) {
        return Ok(s.0);
    }
    let Some(name) = persistent_ext_name(rt, i)? else { return trap("IR extension state of an extension that is not persistent") };
    let sources = ir_sources(rt, module)?;
    let build = |rt: &mut Rt<H<C>>| sources.build.iter().map(|(m, text, source)| {
        let es = match source {
            BuildIr::Exported => module_entries(rt, *m, false, &name),
            BuildIr::Data => module_entries(rt, *m, true, &name),
            BuildIr::Ir => module_ir_entries(rt, text, &name).unwrap_or_else(empty_array_literal),
        };
        (text.clone(), es)
    }).collect();
    let image_table = image_entry_table(rt, &name)?;
    let ir_images = &sources.ir_images;
    let present: Vec<usize> = match ir_images {
        Some(images) => image_table.present().iter().copied().chain(images.iter().copied()).collect(),
        None => (0..rt.host.im.modules().len()).collect(),
    };
    let entries = lean_entries(rt, module, i, EntrySource::Ir, &name, &present, |rt, m| {
        Ok(if ir_images.as_ref().is_none_or(|images| images.contains(&m)) { ir_entries(rt, m, &name) } else { image_table.get(m, false) })
    }, build)?;
    let s = imported_extension_state(rt, ext, State(entries))?;
    let object = s.0;
    rt.host.exts.ir_states.insert((module.0, i), s);
    Ok(object)
}

/// Where a build module's entries of an IR extension state come from (`ImportedModule.irData?`): its exported data,
/// its private data (a file that is not a `module`, which has no `.ir`), or its `.ir`.
#[derive(Clone, Copy)]
enum BuildIr { Exported, Data, Ir }

/// What module `module`'s IR extension states take from its header, the same for every extension: each build module
/// it imports with where its entries come from, and the images whose IR it imports (none when every module's is).
pub(super) struct IrSources {
    module: Name,
    owners_revision: usize,
    build: Vec<(ModuleId, String, BuildIr)>,
    build_map: FxHashMap<ModuleId, BuildIr>,
    ir_images: Option<FxHashSet<usize>>,
}

/// The level module `module` imports at (`processHeaderCore`'s and `importModules`' `globalLevel`): the private level
/// for a file that is not a `module` or an import root at that level, else the server level when the module imports at
/// it (`Core::server_level`), else the exported level.
fn import_level<C: Core>(rt: &mut Rt<H<C>>, module: Name, is_module: bool) -> OLeanLevel {
    if !is_module {
        OLeanLevel::Private
    } else if rt.elab().m.server_level(module) {
        OLeanLevel::Server
    } else {
        OLeanLevel::Exported
    }
}

fn ir_sources<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<std::rc::Rc<IrSources>> {
    if let Some(s) = &rt.host.exts.ir_sources
        && s.module == module && s.owners_revision == rt.host.exts.owners_revision
    {
        return Ok(s.clone());
    }
    // `ImportedModule.irData?`: a module's `.ir` when the import needs its IR (reached through a `meta` import,
    // imported with `import all`, or imported above the exported level: by a file that is not a `module`, or at the
    // server level), else its exported data; a file that is not a `module` has no `.ir` and gives its data. Lean's
    // `mkIRData` makes the `.ir` of the IR declarations, initializers and package names (`exportIREntries`) alone, so
    // other extensions have no entries in it. Without a header every module's IR is imported.
    let is_module = rt.elab().m.module_header(module).map(|h| h.is_module);
    let level = is_module.map(|is_module| import_level(rt, module, is_module));
    let ir_modules: Option<FxHashSet<String>> = rt.elab().m.module_header(module).filter(|_| level == Some(OLeanLevel::Exported)).map(|h| {
        let names = &rt.elab().m.st_ref().names;
        h.modules.iter().filter(|(_, e)| e.needs_ir_trans || e.import_all).map(|(n, _)| names.display(*n).to_string()).collect()
    });
    let needs_ir = |text: &str| ir_modules.as_ref().is_none_or(|s| s.contains(text));
    // Every build module the module imports, its IR alone included: a module reached through a private import of a
    // `meta import`ed module has no data in the importer's view, only the IR its header names.
    let mut build = Vec::new();
    let mut build_map = FxHashMap::default();
    for (src, _) in imported(rt, module)?.srcs.clone() {
        let Src::Build(n) = src else { continue };
        let text = rt.elab().m.st_ref().names.display(n).to_string();
        let m = rt.host.exts.intern_module(&text);
        let is_module = rt.elab().m.module_imports(n).is_some_and(|(is_module, _)| is_module);
        let source = if !needs_ir(&text) { BuildIr::Exported } else if !is_module { BuildIr::Data } else { BuildIr::Ir };
        build_map.insert(m, source);
        build.push((m, text, source));
    }
    // The images whose IR the module imports, and those that can have entries: theirs, and those of the data.
    let ir_images = ir_modules.as_ref().map(|texts| {
        let indices = module_indices(rt);
        texts.iter().filter_map(|text| indices.get(text).copied()).collect()
    });
    let sources = std::rc::Rc::new(IrSources { module, owners_revision: rt.host.exts.owners_revision, build, build_map, ir_images });
    rt.host.exts.ir_sources = Some(sources.clone());
    Ok(sources)
}

/// Lean's `setImportedEntries` leaves the extension's initial state intact and installs the
/// entries from each imported module. The ordinary declaration view separately runs `addImportedFn`.
fn imported_extension_state<C: Core>(rt: &mut Rt<H<C>>, ext: O, entries: State) -> R<State> {
    let init = unsafe { ctor_get(ext, 1) };
    inc(init);
    let out = rt.apply(init, &[bx(0)])?;
    let initial = State(est_value(rt, out, "the initial state of an environment extension")?);
    let st = unsafe { ctor_get(initial.0, 1) };
    inc(st);
    Ok(State(mk(0, &[entries.into_object(), st], 0)))
}

/// The level chosen by `ImportedModule.serverData?` depends on the importing file and each
/// import edge. IR-only imports use their main module data. Legacy olean parts share one root.
fn server_state<C: Core>(rt: &mut Rt<H<C>>, ext: O, view: usize) -> R<State> {
    let module = Name((view >> 1) as u32);
    let requested = if view & 1 == 1 { OLeanLevel::Private } else { OLeanLevel::Server };
    let i = ext_idx(ext);
    let key = (module, i, requested);
    if let Some(s) = rt.host.exts.server_states.get(&key) {
        return Ok(s.clone());
    }
    let Some(name) = persistent_ext_name(rt, i)? else { return trap("server entries of an extension that is not persistent") };
    let entries = header_entries(rt, module, &name, |main| if main == OLeanLevel::Private { main } else { requested })?;
    let state = imported_extension_state(rt, ext, entries)?;
    rt.host.exts.server_states.insert(key, state.clone());
    Ok(state)
}

/// Extension `name`'s entries of each module module `module`'s environment imports, in its header's order: of the part
/// `part` gives for the import's main level, or its IR entries for an import of IR alone (`setImportedEntries`).
fn header_entries<C: Core>(rt: &mut Rt<H<C>>, module: Name, name: &str, part: impl Fn(OLeanLevel) -> OLeanLevel) -> R<State> {
    let srcs = imported(rt, module)?.srcs.clone();
    let mut fields = Vec::with_capacity(srcs.len());
    for (src, data) in srcs {
        let part = data.map(&part);
        let es = match src {
            Src::Image(i) => {
                let i = i as usize;
                if let Some(part) = part {
                    let cold = if is_cold_entry_ext(&name) {
                        rt.host.im.modules()[i].mapped_cold_olean()
                    } else {
                        None
                    };
                    let root = match cold {
                        Some(cold) => cold[part as usize].root,
                        None => rt.host.im.olean(i).map_err(|e| lean_rt::interp::Trap(e.to_string()))?[part as usize].root,
                    };
                    let index = rt.host.exts.server_images.entry(root as usize).or_insert_with(|| {
                        Images::index_entries(unsafe { ctor_get(root, lean_rt::region::module_data::ENTRIES) })
                    });
                    index.get(name).copied()
                } else {
                    ir_entries(rt, i, &name)
                }
            }
            Src::Build(n) => {
                let text = rt.elab().m.st_ref().names.display(n);
                match part {
                    Some(part) => {
                        if let Some(id) = rt.host.exts.module_names.ids.get(text.as_str()).copied() {
                            if is_cold_entry_ext(&name)
                                && let Some(es) = module_cold_entries_opt(rt, id, part, &name)
                            {
                                es
                            } else {
                                ensure_module_entries_by_id(rt, id);
                                rt.host.exts.ext_names.get(name)
                                    .and_then(|ext_id| rt.host.exts.module_entries.get(&id)
                                        .and_then(|entries| lookup_entry_part(&entries[part as usize], ext_id)))
                                    .or_else(|| (name == "Lean.IR.declMapExt").then(|| module_ir_entries(rt, &text, name)).flatten())
                            }
                        } else {
                            (name == "Lean.IR.declMapExt").then(|| module_ir_entries(rt, &text, name)).flatten()
                        }
                    }
                    None => module_ir_entries(rt, &text, &name),
                }
            }
        };
        fields.push(es.unwrap_or_else(empty_array_literal));
    }
    for &field in &fields { inc(field); }
    Ok(State(lean_rt::prims::array::mk_array(&fields)))
}

/// Resolve `(ir_entries, exported_entries)` for a single imported module `module_idx` of `ext`
/// without building `ir_state`/`state` across every other imported module. Returns `None` when
/// extensions are not loaded or `ext` is not persistent so the caller can fall back to `ir_state`/`state`.
fn single_module_imported_entries<C: Core>(
    rt: &mut Rt<H<C>>, current_mod: Name, ext: O, module_idx: usize,
) -> R<Option<(Option<O>, Option<O>)>> {
    if !realize::extensions_loaded(rt) {
        return Ok(None);
    }
    let i = ext_idx(ext);
    let Some(name) = persistent_ext_name(rt, i)? else {
        return Ok(None);
    };
    let view = imported(rt, current_mod)?;
    let Some(&(src, data)) = view.srcs.get(module_idx) else {
        return Ok(Some((None, None)));
    };
    let has_data = data.is_some();
    let sources = ir_sources(rt, current_mod)?;
    match src {
        Src::Image(img) => {
            let img = img as usize;
            let ir_arr = if !has_data || sources.ir_images.as_ref().is_none_or(|imgs| imgs.contains(&img)) {
                ir_entries(rt, img, &name)
            } else {
                image_entry_table(rt, &name)?.get(img, false)
            };
            let exp_arr = if has_data {
                let table = image_entry_table(rt, &name)?;
                visible_image_entries(rt, img, &table)
            } else {
                ir_entries(rt, img, &name)
            };
            Ok(Some((ir_arr, exp_arr)))
        }
        Src::Build(n) => {
            let text = rt.elab().m.st_ref().names.display(n).to_string();
            let m = rt.host.exts.intern_module(&text);
            let ir_arr = match sources.build_map.get(&m) {
                Some(BuildIr::Exported) => Some(module_entries(rt, m, false, &name)),
                Some(BuildIr::Data) => Some(module_entries(rt, m, true, &name)),
                Some(BuildIr::Ir) => module_ir_entries(rt, &text, &name),
                None => None,
            };
            let exp_arr = if !super::file_build() {
                None
            } else if !has_data {
                module_ir_entries(rt, &text, &name)
            } else {
                let private = rt.host.exts.project.iter()
                    .find(|&&(pm, _)| pm == m && Some(pm) != rt.host.exts.main_module)
                    .map(|&(_, priv_)| priv_);
                private.map(|priv_| module_entries(rt, m, priv_, &name))
            };
            Ok(Some((ir_arr, exp_arr)))
        }
    }
}

/// Whether `version` may hold local modifications for extension `ext` beyond the empty imported local map.
fn may_have_local_ext_state<C: Core>(rt: &mut Rt<H<C>>, ext: O, version: usize) -> R<bool> {
    let i = ext_idx(ext);
    if !rt.host.exts.checked_views.is_empty()
        || !rt.host.exts.frozen_lsp_versions.is_empty()
        || pending_records(rt, i)
        || rt.host.exts.base.contains_key(&i)
    {
        return Ok(true);
    }
    sync_version(rt, version)?;
    let scope = realize::extension_scope(rt, version);
    let frozen = version & (1 << 63) != 0;
    if version != 0
        && (!frozen || rt.host.exts.realizations.active() != scope)
        && realize::version_state(rt, version, i).is_some()
    {
        return Ok(true);
    }
    if scope != 0 && (frozen || rt.host.exts.realizations.active() != scope) {
        return Ok(true);
    }
    Ok(false)
}

fn state_from_array<C: Core>(rt: &mut Rt<H<C>>, ext: O, exts: O) -> R<State> {
    if !is_scalar(exts) && unsafe { tag(exts) } == EXTERNAL {
        match unsafe { external_kind(exts) } {
            // The IR states of the environment's context, by its module (`frozen_kernel`).
            K_IR_EXTS => {
                let module = realize::context_module(rt, unsafe { external_data(exts) });
                return Ok(State::retain(ir_state(rt, module, ext)?));
            }
            K_SERVER_EXTS => return server_state(rt, ext, unsafe { external_data(exts) }),
            _ => {}
        }
    }
    state(rt, ext, exts_version(exts)?)
}

/// Environments created by Lean code store their own extension states in Lean arrays.
fn lean_states(exts: O) -> bool {
    !is_scalar(exts) && unsafe { tag(exts) == ARRAY }
}

lean_rt::prim! {
    /// `getStateImpl (σ) (inst : @& Inhabited σ) (ext : @&) (exts : @&)`.
    fn get_state_impl[C: Core](rt: H<C>, _sigma: Erased, inst: Ref, ext: Ref, exts: Ref) -> Obj {
        if lean_states(exts.raw()) {
            return owned(rt.fallback(&[bx(0) as u64, inst.raw() as u64, ext.raw() as u64, exts.raw() as u64]));
        }
        let _meter = super::meters::enter(super::meters::Kind::Environment);
        let state = state_from_array(rt, ext.raw(), exts.raw())?;
        Ok(unsafe { Obj::from_raw(state.into_object()) })
    }
}

/// Materialize handles in an extension version retained by a realization result.
pub(crate) fn own_extension_version<C: Core>(rt: &mut Rt<H<C>>, objects: &mut super::handles::Objects, ext: O) -> R<()> {
    let version = exts_version(ext)?;
    if version == 0 || version & (1 << 63) != 0 || objects.owned_versions.contains_key(&version)
        || !objects.versions.insert(version) { return Ok(()); }
    let mut states = rt.host.exts.versions[version - 1].clone();
    let result = (|| {
        for (index, state) in rt.host.exts.versions[version - 1].clone() {
            // A state another owned version shares is lasting already.
            if objects.owned_states.contains(&(state.0 as usize)) { continue; }
            let state = objects.copy_published(rt, unsafe { Ref::from_raw(state.0) })?;
            objects.owned_states.insert(state.borrow().raw() as usize);
            states.insert(index, State(state.into_raw()));
        }
        rt.host.exts.versions[version - 1] = states;
        Ok(())
    })();
    objects.versions.remove(&version);
    if result.is_ok() { objects.owned_versions.insert(version, State::retain(ext)); }
    result
}

/// A new version of the states `exts` with extension `ext`'s state `s` (owned).
fn set_version<C: Core>(rt: &mut Rt<H<C>>, exts: O, ext: O, s: O) -> R<O> {
    let mode = unsafe { ctor_get(ext, 2) };
    if !is_scalar(mode) || unbx(mode) == 0 { rt.host.exts.checked_extensions.insert(ext_idx(ext)); }
    let v = exts_version(exts)?;
    sync_version(rt, v)?;
    let scope = realize::extension_scope(rt, v);
    let mut m = if v == 0 || v & (1 << 63) != 0 { ExtensionStates::default() } else { rt.host.exts.versions[v - 1].clone() };
    m.insert(ext_idx(ext), State(s));
    Ok(rt.host.exts.push_version(m, scope))
}

/// Set an owned extension array, reusing a unique version as Lean's `Array.set` does.
fn set_owned_version<C: Core>(rt: &mut Rt<H<C>>, exts: State, ext: O, s: O) -> R<O> {
    let v = exts_version(exts.0)?;
    if v != 0 && v & (1 << 63) == 0 && unsafe { is_exclusive(exts.0) } {
        let mode = unsafe { ctor_get(ext, 2) };
        if !is_scalar(mode) || unbx(mode) == 0 { rt.host.exts.checked_extensions.insert(ext_idx(ext)); }
        rt.host.exts.versions[v - 1].insert(ext_idx(ext), State(s));
        return Ok(exts.into_object());
    }
    set_version(rt, exts.0, ext, s)
}

fn get_state_unsafe_in<C: Core>(
    rt: &mut Rt<H<C>>, has_sigma: bool, inst: Ref, ext: Ref, env: Obj, async_mode: Ref, async_decl: Obj,
) -> R<Obj> {
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    let (ext_raw, env_raw, mode_raw) = (ext.raw(), env.borrow().raw(), async_mode.raw());
    // Lean's lookup of an `async` extension's state for a declaration ends at the environment's own states unless an
    // asynchronous constant of its collection reports states of its own: none of those the engine makes does.
    let reported = !async_mode.is_scalar() && !async_consts::reports_no_states(env_raw);
    if reported || lean_states(env_exts(env_raw)?) {
        let decl_raw = async_decl.borrow().raw();
        let inst_raw = inst.raw();
        return if has_sigma {
            owned(rt.fallback(&[bx(0) as u64, inst_raw as u64, ext_raw as u64, env_raw as u64, mode_raw as u64, decl_raw as u64]))
        } else {
            owned(rt.fallback(&[inst_raw as u64, ext_raw as u64, env_raw as u64, mode_raw as u64, decl_raw as u64]))
        };
    }
    let checked = async_mode.is_scalar() && async_mode.unbox() == 0;
    let exts = if checked { checked_exts(rt, env_raw)? } else { env_exts(env_raw)? };
    let v = exts_version(exts)?;
    if checked { dec(exts); }
    let s = env_state(rt, ext_raw, v, env_raw)?;
    Ok(unsafe { Obj::from_raw(s.into_object()) })
}

lean_rt::prim! {
    /// `getStateUnsafe (σ) (inst : @&) (ext : @&) (env) (asyncMode : @&) (asyncDecl)`: the state in the
    /// environment's extension states, whatever the extension's async mode.
    fn get_state_unsafe[C: Core](rt: H<C>, _sigma: Erased, inst: Ref, ext: Ref, env: Obj, async_mode: Ref, async_decl: Obj) -> Obj {
        get_state_unsafe_in(rt, true, inst, ext, env, async_mode, async_decl)
    }
}

lean_rt::prim! {
    /// `getStateUnsafe._redArg (inst : @&) (ext : @&) (env) (asyncMode : @&) (asyncDecl)`.
    fn get_state_unsafe_red_arg[C: Core](rt: H<C>, inst: Ref, ext: Ref, env: Obj, async_mode: Ref, async_decl: Obj) -> Obj {
        get_state_unsafe_in(rt, false, inst, ext, env, async_mode, async_decl)
    }
}

fn reverse_field_lookup_names<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, field: &str) -> R<Option<Vec<Name>>> {
    let env_raw = env.raw();
    if !engine_environment(env_raw) {
        return Ok(None);
    }
    if field.starts_with('_') {
        return Ok(Some(Vec::new()));
    }
    realize::with_environment(rt, env_raw, |rt| {
        let _meter = super::meters::enter(super::meters::Kind::Environment);
        let consts = env_constants(env_raw);
        let mut matches: Vec<Name> = {
            let m = &rt.elab().m;
            let names = &m.st_ref().names;
            let Some(sym) = names.find_sym(field) else {
                return Ok(Some(Vec::new()));
            };
            let mut candidates = Vec::new();
            for id in 1..names.len() as u32 {
                let n = Name(id);
                if names.part(n) == crate::name::Part::Str(sym) && !names.is_internal(n) {
                    candidates.push(n);
                }
            }
            candidates
        };
        matches.retain(|&n| {
            if let Some(ci) = retired_constant(rt, consts, n, false) {
                return ci.is_some();
            }
            if rt.host.exts.hidden_at(consts, n) {
                return false;
            }
            let viewing = rt.elab().m.suspend_branch_view();
            let present = rt.elab().m.contains_kernel(n);
            rt.elab().m.resume_branch_view(viewing);
            present
        });
        {
            let names = &rt.elab().m.st_ref().names;
            matches.sort_by(|&a, &b| crate::level::name_cmp(names, a, b));
        }
        Ok(Some(matches))
    })
}

lean_rt::prim! {
    /// `_private.Lean.Elab.App.0.Lean.Elab.Term.reverseFieldLookup (env) (fieldName)`:
    /// non-internal constants in `env.constants` whose last component is `.str _ fieldName`,
    /// sorted by `Name.lt`, without materializing `SMap.map₁` (`imported_constant_map`).
    fn reverse_field_lookup[C: Core](rt: H<C>, env: Obj, field_name: Obj) -> Obj {
        let field = field_name.borrow().str().to_owned();
        let Some(matches) = reverse_field_lookup_names(rt, env.borrow(), &field)? else {
            return rt.fallback_fn((env, field_name));
        };
        let items: Vec<Obj> = matches.into_iter().map(|n| super::syntax::lean_name_owned(&mut rt.host, n).erase()).collect();
        Ok(Obj::array(items.into_iter()))
    }
}

lean_rt::prim! {
    /// `Leap.throwDottedNoExpectedType (id : Name) : MetaM Unit`:
    /// same diagnostic, hint, suggestions, and `lean.invalidDottedIdent` error tag as
    /// `LeapMeta.lean`, computing `suggestions` without materializing `SMap.map₁` (`imported_constant_map`).
    fn throw_dotted_no_expected_type[C: Core](
        rt: H<C>,
        id: Obj,
        meta_context: Ref,
        meta_state: Ref,
        core_context: Ref,
        core_state: Ref,
        _w: Erased,
    ) -> Obj {
        if id.borrow().is_scalar() || id.borrow().tag() != 1 {
            return rt.fallback_fn((id, meta_context, meta_state, core_context, core_state, _w));
        }
        let field = id.borrow().field(1).str().to_owned();
        let env = core_state.cell(rt).field(0).to_owned();
        let Some(suggestions) = reverse_field_lookup_names(rt, env.borrow(), &field)? else {
            return rt.fallback_fn((id, meta_context, meta_state, core_context, core_state, _w));
        };
        drop(env);

        let mut parts = vec![
            Obj::ctor(0, [Obj::string("Invalid dotted identifier notation: The expected type of `.")], 0),
            Obj::ctor(4, [id], 0),
            Obj::ctor(0, [Obj::string("` could not be determined")], 0),
        ];

        if !suggestions.is_empty() {
            let header_parts = if suggestions.len() == 1 {
                let first = super::syntax::lean_name_owned(&mut rt.host, suggestions[0]).erase();
                vec![
                    Obj::ctor(0, [Obj::string("Using `")], 0),
                    Obj::ctor(3, [first], 0),
                    Obj::ctor(0, [Obj::string("` would be unambiguous:")], 0),
                ]
            } else {
                vec![Obj::ctor(0, [Obj::string("Using one of these would be unambiguous:")], 0)]
            };
            let header_native = Obj::ctor(7, [Obj::array(header_parts.into_iter())], 0);
            let to_msg_id = super::fun(rt, "Leap.NativeMsg.toMessageData");
            let to_msg: lean_rt::typed::Fun<(Obj, Ref, Ref, Ref, Ref, Erased), Obj> = rt.typed_fn(to_msg_id);
            let header_res = rt.call_fn(to_msg, (header_native, meta_context, meta_state, core_context, core_state, Erased))?;
            if header_res.borrow().tag() != 0 {
                return Ok(header_res);
            }
            let header_msg = header_res.borrow().field(0).to_owned();

            let ident_name = rt.elab().n("ident");
            let ident_kind = super::syntax::lean_name_owned(&mut rt.host, ident_name).erase();
            let mk_ident_id = super::fun(rt, "Lean.mkIdent");
            let mk_ident: lean_rt::typed::Fun<(Obj,), Obj> = rt.typed_fn(mk_ident_id);
            let hint_sugg_id = super::fun(rt, "Leap.nativeHintSuggestion");
            let hint_sugg: lean_rt::typed::Fun<(Obj, Obj, Obj, Obj, Obj, u8, Obj), Obj> = rt.typed_fn(hint_sugg_id);
            let mut sugg_objs = Vec::with_capacity(suggestions.len());
            for name in suggestions {
                let lean_n = super::syntax::lean_name_owned(&mut rt.host, name).erase();
                let ident_stx = rt.call_fn(mk_ident, (lean_n.borrow().to_owned(),))?;
                let replacement = Obj::ctor(0, [ident_kind.borrow().to_owned(), ident_stx], 0);
                let label = Obj::ctor(1, [lean_n], 0);
                let sugg = rt.call_fn(hint_sugg, (
                    replacement,
                    Obj::scalar(0),
                    Obj::scalar(0),
                    Obj::scalar(0),
                    label,
                    0u8,
                    Obj::scalar(0),
                ))?;
                sugg_objs.push(sugg);
            }
            let sugg_arr = Obj::array(sugg_objs.into_iter());
            let md_hint_id = super::fun(rt, "Lean.MessageData.hint");
            let md_hint: lean_rt::typed::Fun<(Obj, Ref, Obj, Obj, u8, Ref, Ref, Erased), Obj> = rt.typed_fn(md_hint_id);
            let hint_res = rt.call_fn(md_hint, (
                header_msg,
                sugg_arr.borrow(),
                Obj::scalar(0),
                Obj::scalar(0),
                0u8,
                core_context,
                core_state,
                Erased,
            ))?;
            if hint_res.borrow().tag() != 0 {
                return Ok(hint_res);
            }
            let hint_msg = hint_res.borrow().field(0).to_owned();
            parts.push(Obj::ctor(16, [hint_msg], 0));
        }

        let err_name = rt.elab().n("lean.invalidDottedIdent._namedError");
        let err_tag = super::syntax::lean_name_owned(&mut rt.host, err_name).erase();
        let body = Obj::ctor(7, [Obj::array(parts.into_iter())], 0);
        let tagged = Obj::ctor(10, [err_tag, body], 0);
        let throw_data_id = super::fun(rt, "Leap.throwData");
        let throw_data: lean_rt::typed::Fun<(Obj, Ref, Ref, Ref, Ref, Erased), Obj> = rt.typed_fn(throw_data_id);
        rt.call_fn(throw_data, (tagged, meta_context, meta_state, core_context, core_state, Erased))
    }
}

/// `PersistentEnvExtension.getState._redArg (inst) (ext : @&) (env) (asyncMode : @&) (asyncDecl)` (all borrowed):
/// the persistent state's payload, at this environment version.
fn persistent_state_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64; 5]) -> R<u64> {
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    let ext = unsafe { ctor_get(a[1] as O, 0) };
    let checked = unbx(a[3] as O) == 0;
    let exts = if checked { checked_exts(rt, a[2] as O)? } else { env_exts(a[2] as O)? };
    let v = exts_version(exts)?;
    if checked { dec(exts); }
    let s = env_state(rt, ext, v, a[2] as O)?;
    let value = unsafe { ctor_get(s.0, 1) };
    inc(value);
    Ok(value as u64)
}

/// `SimplePersistentEnvExtension.getState._redArg`, as [`persistent_state_in`] takes its arguments: the state.
fn simple_state_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64; 5]) -> R<u64> {
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    let pair = persistent_state_in(rt, a)? as O;
    let value = unsafe { ctor_get(pair, 1) };
    inc(value);
    dec(pair);
    Ok(value as u64)
}

lean_rt::prim! {
    fn persistent_state[C: Core](rt: H<C>, inst: Obj, ext: Ref, env: Obj, async_mode: Ref, async_decl: Obj) -> Obj {
        let args = [inst.borrow().raw() as u64, ext.raw() as u64, env.borrow().raw() as u64,
            async_mode.raw() as u64, async_decl.borrow().raw() as u64];
        if !async_mode.is_scalar() || lean_states(env_exts(env.borrow().raw())?) {
            return owned(rt.fallback(&args));
        }
        owned(persistent_state_in(rt, &args))
    }
}

lean_rt::prim! {
    fn simple_state[C: Core](rt: H<C>, inst: Obj, ext: Ref, env: Obj, async_mode: Ref, async_decl: Obj) -> Obj {
        let args = [inst.borrow().raw() as u64, ext.raw() as u64, env.borrow().raw() as u64,
            async_mode.raw() as u64, async_decl.borrow().raw() as u64];
        if !async_mode.is_scalar() || lean_states(env_exts(env.borrow().raw())?) {
            return owned(rt.fallback(&args));
        }
        owned(simple_state_in(rt, &args))
    }
}

#[derive(Clone, Copy)]
enum DeclarationKeys { Names, SortedPairs, OrderedPairs }

/// Imported declaration extensions search the declaring module's immutable entries in their export order.
/// Where a declaration query on an engine environment finds its answer: in the declaring import's entries, or, for a
/// declaration no import declares (`getModuleIdxFor?` is none), in the extension's state.
enum Lookup { Imported(Option<Constant>), Local, Lean }

fn declaration_entry<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, env: Ref<'_>, name: Ref<'_>, level: u64, keys: DeclarationKeys) -> R<Lookup> {
    if !engine_environment(env.raw()) { return Ok(Lookup::Lean); }
    check_env(env.raw())?;
    let Some(i) = lean_module_idx(rt, name.raw())? else { return Ok(Lookup::Local); };
    let exts = if level == 0 { env_exts(env.raw())? } else { env.field(1).raw() };
    let s = state_from_array(rt, ext.field(0).raw(), exts)?;
    let modules = s.ref_handle().field(0);
    if i >= modules.array_size() { return Ok(Lookup::Lean); }
    let entries = modules.array_get(i);
    let n = entries.array_size();
    if n == 0 { return Ok(Lookup::Imported(None)); }
    if matches!(keys, DeclarationKeys::OrderedPairs) {
        for j in 0..n {
            let entry = entries.array_get(j);
            if lean_rt::name::name_eq(entry.field(0), name) {
                return Ok(Lookup::Imported(Some(Constant::of(entry))));
            }
        }
        return Ok(Lookup::Imported(None));
    }
    // Array.binSearchAux uses inclusive endpoints, including its choice among equal keys.
    let (mut lo, mut hi) = (0, n - 1);
    loop {
        let mid = lo + (hi - lo) / 2;
        let entry = entries.array_get(mid);
        let key = if matches!(keys, DeclarationKeys::Names) { entry } else { entry.field(0) };
        match lean_rt::name::name_quick_cmp(key, name) {
            std::cmp::Ordering::Less => {
                if mid == hi { return Ok(Lookup::Imported(None)); }
                lo = mid + 1;
            }
            std::cmp::Ordering::Greater => {
                if mid == lo { return Ok(Lookup::Imported(None)); }
                hi = mid - 1;
            }
            std::cmp::Ordering::Equal => return Ok(Lookup::Imported(Some(Constant::of(entry)))),
        }
    }
}

/// The state of the persistent extension `ext` (borrowed) in `env` (borrowed) read in `async_mode` (borrowed), as
/// `PersistentEnvExtension.getState` reads it, when the engine's states hold it; `None` leaves the read to Lean.
fn local_state<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, env: Ref<'_>, async_mode: Ref<'_>) -> R<Option<State>> {
    if !async_mode.is_scalar() || lean_states(env_exts(env.raw())?) { return Ok(None); }
    let args = [bx(0) as u64, ext.raw() as u64, env.raw() as u64, async_mode.raw() as u64, bx(0) as u64];
    Ok(Some(State(persistent_state_in(rt, &args)? as O)))
}

/// The value of `key` (borrowed) in a `NameMap` or `NameSet` (borrowed): the size-balanced tree `(size, key, value,
/// left, right)` in `Name.quickCmp` order.
fn name_tree_find<'a>(mut tree: Ref<'a>, key: Ref<'_>) -> Option<Ref<'a>> {
    while !tree.is_scalar() {
        match lean_rt::name::name_quick_cmp(key, tree.field(1)) {
            std::cmp::Ordering::Less => tree = tree.field(3),
            std::cmp::Ordering::Greater => tree = tree.field(4),
            std::cmp::Ordering::Equal => return Some(tree.field(2)),
        }
    }
    None
}

/// The async mode an extension (`PersistentEnvExtension`, borrowed) reads its state in by default.
fn default_async_mode(ext: Ref<'_>) -> Ref<'_> {
    ext.field(0).field(2)
}

/// `find?` of `name` in a local `NameMap` read by `map` from the extension's state, as an `Option`.
fn local_find<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, env: Ref<'_>, name: Ref<'_>, async_mode: Ref<'_>, map: impl for<'s> FnOnce(Ref<'s>) -> Ref<'s>) -> R<Option<u64>> {
    let Some(state) = local_state(rt, ext, env, async_mode)? else { return Ok(None) };
    Ok(Some(match name_tree_find(map(state.ref_handle()), name) {
        Some(value) => Obj::<lean_rt::view::Opt<Any>>::some(value.to_owned()).into_raw() as u64,
        None => bx(0) as u64,
    }))
}

/// `contains` of `name` in a local `NameMap` or `NameSet` read by `set` from the extension's state.
fn local_contains<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, env: Ref<'_>, name: Ref<'_>, async_mode: Ref<'_>, set: impl for<'s> FnOnce(Ref<'s>) -> Ref<'s>) -> R<Option<u64>> {
    let Some(state) = local_state(rt, ext, env, async_mode)? else { return Ok(None) };
    Ok(Some(name_tree_find(set(state.ref_handle()), name).is_some() as u64))
}

/// A read-only query of the environment `env` (borrowed) about `name` (borrowed) in extension `ext`: in a frozen
/// realization context other than the running one, answered once (`Scopes::keep_query`) instead of forking the
/// context's elaborator again, when the extension states it reads are the context's frozen ones: a version made
/// on top of them changes in place while its object is exclusive. In another branch of the module being elaborated,
/// whose imports are the module's, `imported` answers from the imported entries without entering the branch (Lean
/// code's `addDecl` in `withoutModifyingEnv`, as `evalExpr` compiles, makes such a branch for each query of the
/// compiler); only a name the branch declares itself needs its context. `checked` is the checked environment's
/// version the query also reads (0 for none); `object` says whether the answer is an owned Lean object.
#[allow(clippy::too_many_arguments)]
fn kept_query<C: Core>(rt: &mut Rt<H<C>>, env: O, kind: u8, ext: O, name: O, extra: u64, checked: usize, object: bool,
    imported: impl FnOnce(&mut Rt<H<C>>) -> R<Option<u64>>, f: impl FnOnce(&mut Rt<H<C>>) -> R<u64>) -> R<u64> {
    if !engine_environment(env) { return f(rt); }
    let id = realize::scope(env);
    if id == 0 || rt.host.exts.realizations.active() == id { return f(rt); }
    let version = exts_version(env_exts(env)?)?;
    let frozen = |v: usize| v & (1 << 63) != 0;
    if !frozen(version) || checked != 0 && !frozen(checked) {
        if realize::context_module(rt, id) == rt.elab().module && let Some(v) = imported(rt)? {
            return Ok(v);
        }
        return realize::with_query_scope(rt, env, f);
    }
    let n = native_name(&mut rt.host, name).0;
    let key = (id, env_epoch(env), version, checked, exporting(env), kind, ext as usize, n, extra);
    if let Some(v) = rt.host.exts.realizations.query(key) {
        if object && !is_scalar(v as O) { inc(v as O); }
        return Ok(v);
    }
    let v = realize::with_query_scope(rt, env, f)?;
    rt.host.exts.realizations.keep_query(key, v, object);
    Ok(v)
}

/// Whether the imported entries of `ext` (borrowed) in `env` (borrowed) hold `name` (borrowed), for an imported
/// name; `None` for a name the environment declares itself or reads from Lean's state.
fn imported_contains<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, env: Ref<'_>, name: Ref<'_>, keys: DeclarationKeys) -> R<Option<u64>> {
    Ok(match declaration_entry(rt, ext, env, name, 0, keys)? {
        Lookup::Imported(found) => Some(found.is_some() as u64),
        Lookup::Local | Lookup::Lean => None,
    })
}

/// The value of an entry `(name, value)` as `some value`, owned.
fn entry_value(entry: &Constant) -> u64 {
    Obj::<lean_rt::view::Opt<Any>>::some(entry.ref_handle().field(1).to_owned()).into_raw() as u64
}

/// The value the imported entries of `ext` (borrowed) in `env` (borrowed) give `name` (borrowed) (`Option`, owned),
/// for an imported name; `None` for a name the environment declares itself or reads from Lean's state.
fn imported_value<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, env: Ref<'_>, name: Ref<'_>, level: u64, keys: DeclarationKeys) -> R<Option<u64>> {
    Ok(match declaration_entry(rt, ext, env, name, level, keys)? {
        Lookup::Imported(Some(entry)) => Some(entry_value(&entry)),
        Lookup::Imported(None) => Some(bx(0) as u64),
        Lookup::Local | Lookup::Lean => None,
    })
}

lean_rt::prim! {
    /// `MapDeclarationExtension.find?._redArg (inst) (ext : @&) (env) (declName) (asyncMode : @&) (level)`.
    fn map_declaration_find[C: Core](rt: H<C>, inst: Obj, ext: Ref, env: Obj, name: Obj, async_mode: Ref, level: u8) -> Obj {
        let (env, name) = (env.borrow(), name.borrow());
        let a = [inst.borrow().raw() as u64, ext.raw() as u64, env.raw() as u64, name.raw() as u64, async_mode.raw() as u64, level as u64];
        owned(kept_query(rt, env.raw(), 0, ext.raw(), name.raw(), level as u64, 0, true,
            |rt| imported_value(rt, ext, env, name, level as u64, DeclarationKeys::SortedPairs), |rt| map_declaration_find_active(rt, &a, ext, env, name, async_mode)))
    }
}

fn map_declaration_find_active<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], ext: Ref<'_>, env: Ref<'_>, name: Ref<'_>, async_mode: Ref<'_>) -> R<u64> {
    match declaration_entry(rt, ext, env, name, a[5], DeclarationKeys::SortedPairs)? {
        Lookup::Imported(Some(entry)) => Ok(entry_value(&entry)),
        Lookup::Imported(None) => Ok(bx(0) as u64),
        Lookup::Local => match local_find(rt, ext, env, name, async_mode, |s| s)? { Some(r) => Ok(r), None => rt.fallback(a) },
        Lookup::Lean => rt.fallback(a),
    }
}

lean_rt::prim! {
    /// `MapDeclarationExtension.contains._redArg (inst) (ext : @&) (env) (declName)`.
    fn map_declaration_contains[C: Core](rt: H<C>, inst: Obj, ext: Ref, env: Obj, name: Obj) -> u8 {
        let (env, name) = (env.borrow(), name.borrow());
        let a = [inst.borrow().raw() as u64, ext.raw() as u64, env.raw() as u64, name.raw() as u64];
        Ok(kept_query(rt, env.raw(), 1, ext.raw(), name.raw(), 0, 0, false,
            |rt| imported_contains(rt, ext, env, name, DeclarationKeys::SortedPairs), |rt| {
            match declaration_entry(rt, ext, env, name, 0, DeclarationKeys::SortedPairs)? {
                Lookup::Imported(found) => Ok(found.is_some() as u64),
                Lookup::Local => match local_contains(rt, ext, env, name, default_async_mode(ext), |s| s)? { Some(r) => Ok(r), None => rt.fallback(&a) },
                Lookup::Lean => rt.fallback(&a),
            }
        })? as u8)
    }
}

/// Look up an imported `Lean.Elab.PartialFixpoint.eqnInfoExt` entry for `c` from the module's
/// imported extension entries (sorted pairs). Returns the `PartialFixpoint.EqnInfo` value.
pub(super) fn imported_partial_fixpoint_entry<C: Core>(rt: &mut Rt<H<C>>, c: Name) -> Option<State> {
    let ext_fn = rt.find_str("Lean.Elab.PartialFixpoint.eqnInfoExt")?;
    let ext = State(rt.call(ext_fn, &[]).ok()? as O);
    let module = rt.elab().module;
    let env = environment(rt, module).ok()?;
    let lname = State(super::syntax::lean_name(&mut rt.host, c));
    match declaration_entry(rt, ext.ref_handle(), env.ref_handle(), lname.ref_handle(), 0, DeclarationKeys::SortedPairs).ok()? {
        Lookup::Imported(Some(entry)) => Some(State(entry.ref_handle().field(1).to_owned().into_raw())),
        _ => None,
    }
}

lean_rt::prim! {
    /// `TagDeclarationExtension.isTagged (ext : @&) (env) (declName) (asyncMode : @&)`.
    fn tag_declaration_contains[C: Core](rt: H<C>, ext: Ref, env: Obj, name: Obj, async_mode: Ref) -> u8 {
        let (env, name) = (env.borrow(), name.borrow());
        let a = [ext.raw() as u64, env.raw() as u64, name.raw() as u64, async_mode.raw() as u64];
        Ok(kept_query(rt, env.raw(), 2, ext.raw(), name.raw(), 0, 0, false,
            |rt| imported_contains(rt, ext, env, name, DeclarationKeys::Names), |rt| {
            // A `SimplePersistentEnvExtension`'s state is `(entries, state)`.
            match declaration_entry(rt, ext, env, name, 0, DeclarationKeys::Names)? {
                Lookup::Imported(found) => Ok(found.is_some() as u64),
                Lookup::Local => match local_contains(rt, ext, env, name, async_mode, |s| s.field(1))? { Some(r) => Ok(r), None => rt.fallback(&a) },
                Lookup::Lean => rt.fallback(&a),
            }
        })? as u8)
    }
}

lean_rt::prim! {
    /// `TagAttribute.hasTag (attr : @&) (env) (decl)`: imported tags are sorted names; local tags use the extension's
    /// state.
    fn attribute_has_tag[C: Core](rt: H<C>, attr: Ref, env: Obj, name: Obj) -> u8 {
        let _meter = super::meters::enter(super::meters::Kind::Environment);
        let (env, name, ext) = (env.borrow(), name.borrow(), attr.field(1));
        let a = [attr.raw() as u64, env.raw() as u64, name.raw() as u64];
        Ok(kept_query(rt, env.raw(), 3, attr.raw(), name.raw(), 0, 0, false,
            |rt| imported_contains(rt, ext, env, name, DeclarationKeys::Names), |rt| {
            match declaration_entry(rt, ext, env, name, 0, DeclarationKeys::Names)? {
                Lookup::Imported(found) => Ok(found.is_some() as u64),
                Lookup::Local => match local_contains(rt, ext, env, name, default_async_mode(ext), |s| s)? { Some(r) => Ok(r), None => rt.fallback(&a) },
                Lookup::Lean => rt.fallback(&a),
            }
        })? as u8)
    }
}

/// `ParametricAttribute.getParamFromExt?`: imported values follow the extension's ordered or sorted export.
fn parametric_attribute_get<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let args = &a[a.len() - 4..];
    // SAFETY: the primitive's borrowed arguments: the extension, its order flag, the environment and the name.
    let (ext, preserve_order, env, name): (Ref<'_>, bool, Ref<'_>, Ref<'_>) =
        unsafe { (Ref::from_raw(args[0] as O), args[1] != 0, Ref::from_raw(args[2] as O), Ref::from_raw(args[3] as O)) };
    let keys = if preserve_order { DeclarationKeys::OrderedPairs } else { DeclarationKeys::SortedPairs };
    kept_query(rt, env.raw(), 4, ext.raw(), name.raw(), preserve_order as u64, 0, true, |rt| imported_value(rt, ext, env, name, 0, keys), |rt| {
        match declaration_entry(rt, ext, env, name, 0, keys)? {
            Lookup::Imported(Some(entry)) => Ok(entry_value(&entry)),
            Lookup::Imported(None) => Ok(bx(0) as u64),
            // The state is `(declarations, values)`.
            Lookup::Local => match local_find(rt, ext, env, name, default_async_mode(ext), |s| s.field(1))? {
                Some(r) => Ok(r), None => rt.fallback(a),
            },
            Lookup::Lean => rt.fallback(a),
        }
    })
}

lean_rt::prim! {
    /// `modifyStateImpl (σ) (ext : @&) (exts) (f)`.
    fn modify_state_impl[C: Core](rt: H<C>, _sigma: Erased, ext: Ref, exts: Obj, f: Obj) -> Obj {
        if lean_states(exts.borrow().raw()) {
            return owned(rt.fallback(&[bx(0) as u64, ext.raw() as u64, exts.borrow().raw() as u64, f.borrow().raw() as u64]));
        }
        owned(modify_state(rt, ext.raw(), State(exts.into_raw()), f.into_raw()))
    }
}
/// `modifyStateImpl` of `ext` (borrowed) on `exts` with `f` (both consumed).
fn modify_state<C: Core>(rt: &mut Rt<H<C>>, ext: O, exts: State, f: O) -> R<u64> {
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    let v = exts_version(exts.0)?;
    sync_version(rt, v)?;
    // `Array.modify` transfers a unique array's element into the callback. Removing the map entry
    // also lets a unique persistent-map path transfer its state without an extra reference.
    let s = if v != 0 && v & (1 << 63) == 0 && unsafe { is_exclusive(exts.0) } {
        rt.host.exts.versions[v - 1].remove(&ext_idx(ext))
    } else { None };
    let s = match s { Some(s) => s, None => state(rt, ext, v)? };
    let s2 = {
        let _callback = super::meters::pause();
        rt.apply(f, &[s.into_object()])?
    };
    Ok(set_owned_version(rt, exts, ext, s2)? as u64)
}
lean_rt::prim! {
    /// `setStateImpl (σ) (ext : @&) (exts) (s)`.
    fn set_state_impl[C: Core](rt: H<C>, _sigma: Erased, ext: Ref, exts: Obj, s: Obj) -> Obj {
        if lean_states(exts.borrow().raw()) {
            return owned(rt.fallback(&[bx(0) as u64, ext.raw() as u64, exts.borrow().raw() as u64, s.borrow().raw() as u64]));
        }
        let _meter = super::meters::enter(super::meters::Kind::Environment);
        Ok(unsafe { Obj::from_raw(set_owned_version(rt, State(exts.into_raw()), ext.raw(), s.into_raw())?) })
    }
}

lean_rt::prim! {
    /// `evalConstCore (α) (env : @&) (opts : @&) (constName : @&)`: `Except String α`, the value of a nullary
    /// declaration or the closure of a function, from its IR.
    pub(super) fn eval_const[C: Core](rt: H<C>, _alpha: Erased, env: Ref, _opts: Ref, name: Ref) -> Obj {
        owned(eval_const_at(rt, env.raw(), name.raw()))
    }
}

/// `evalConstCore` of `n` in `env` (both borrowed). Evaluation errors are `Except.error` values;
/// interpreter failures remain traps.
pub(super) fn eval_const_at<C: Core>(rt: &mut Rt<H<C>>, env: O, n: O) -> R<u64> {
    // The functions it runs take their IR from `env` when the runtime lacks it (`Host::resolve`).
    rt.host.eval_envs.push(env);
    let r = eval_const_in(rt, env, n);
    rt.host.eval_envs.pop();
    r
}

lean_rt::prim! {
    /// Run the environment's `main` with the shell arguments and return its process exit code.
    pub(super) fn run_main[C: Core](rt: H<C>, env: Ref, _opts: Ref, args: Ref, _w: Erased) -> u32 {
        let main = Obj::<lean_rt::views::Name>::of_str("main").erase();
        rt.host.eval_envs.push(env.raw());
        let result = run_main_in(rt, env, main.borrow(), args);
        rt.host.eval_envs.pop();
        result
    }
}

/// The module's program run once the module is elaborated, as its executable runs: the module's own initializers
/// (`Leap.runMainModuleInits`; its imports' ran with the runtime), then `main` in the module's environment with the
/// shell arguments `args`. Its process exit code; an initializer's error is an uncaught exception, as the executable
/// reports it.
pub(super) fn run_module_main<C: Core>(rt: &mut Rt<H<C>>, args: &[String], app_path: &str) -> R<u32> {
    let module = rt.elab().module;
    let env = environment(rt, module)?;
    let list = args.iter().rev().fold(Obj::scalar(0), |tail, a| Obj::ctor(1, [Obj::string(a), tail], 0));
    let main = Obj::<lean_rt::views::Name>::of_str("main").erase();
    // The process's standard streams, not those the build's commands set up (`#eval`'s isolated streams), written to
    // the process rather than to the command's messages.
    let streams = rt.io.take_streams();
    let to_process = std::mem::replace(&mut rt.host.console_to_process, true);
    // The program's own executable, which a program that runs itself again (`IO.appPath`) runs.
    let toolchain_app = std::mem::replace(&mut rt.io.app_path, app_path.to_owned());
    rt.host.eval_envs.push(env.0);
    let result = run_inits_and_main(rt, env.ref_handle(), main.borrow(), list.borrow());
    rt.host.eval_envs.pop();
    rt.host.console_to_process = to_process;
    rt.io.app_path = toolchain_app;
    rt.io.set_streams(streams);
    result
}

fn run_inits_and_main<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, main: Ref<'_>, args: Ref<'_>) -> R<u32> {
    let f = super::fun(rt, "Leap.runMainModuleInits");
    let opts = super::options::header(rt)?.into_raw();
    rt.initializing += 1;
    let out = rt.call(f, &[borrowed_argument(rt, f, 0, env.raw()), opts as u64, bx(0) as u64]);
    rt.initializing -= 1;
    let out = unsafe { Obj::from_raw(out? as O) };
    if out.borrow().tag() != 0 {
        let error = out.borrow().field(0).to_owned();
        let message = owned(rt.call(rt.host.fns.io_error_to_string, &[error.into_raw() as u64]))?;
        eprintln!("uncaught exception: {}", message.borrow().str());
        return Ok(1);
    }
    run_main_in(rt, env, main, args)
}

fn run_main_in<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, main: Ref<'_>, args: Ref<'_>) -> R<u32> {
    let value = owned(eval_const_in(rt, env.raw(), main.raw()))?;
    if value.borrow().tag() == 0 {
        return trap("(interpreter) unknown declaration 'main'");
    }
    let f = rt.fun_id(main.raw());
    let arity = rt.arity(f).expect("main's loaded IR");
    let action = value.borrow().field(0).to_owned();
    let result: Obj = match arity {
        1 => rt.apply_obj(action, [Obj::scalar(0)])?,
        2 => rt.apply_obj(action, [args.to_owned(), Obj::scalar(0)])?,
        _ => return trap("invalid arity of 'main'"),
    };
    // As a compiled program's `main` does after the user's: the tasks it left running finish first.
    lean_rt::tasks::finish(rt)?;
    if result.borrow().tag() != 0 {
        let error = result.borrow().field(0).to_owned();
        let message = owned(rt.call(rt.host.fns.io_error_to_string, &[error.into_raw() as u64]))?;
        eprintln!("uncaught exception: {}", message.borrow().str());
        return Ok(1);
    }
    let returns_status = super::fun(rt, "Leap.mainReturnsUInt32");
    if rt.call(returns_status, &[borrowed_argument(rt, returns_status, 0, env.raw())])? != 0 {
        let status = result.borrow().field(0);
        status.is_scalar().then(|| status.unbox()).and_then(|s| u32::try_from(s).ok())
            .ok_or_else(|| Trap("main returned an invalid UInt32".into()))
    } else {
        Ok(0)
    }
}

/// Load the IR of `n` and of what its code reaches from `env` (borrowed), as Lean's interpreter loads them for the
/// value `evalConst` returns, which runs after: one the runtime lacks loaded, each's callees in turn. The declarations
/// `env` compiled that the module's environment lacks (a lakefile's, which Lake loads into an environment of its own,
/// or `#eval`'s `_eval` and its closed terms) are installed under names of a scope of this evaluation's
/// (`Leap.scopeIRDecls`): the runtime's functions are named, and another environment's declarations of the same names
/// stay its own. The name (persistent) `n` runs under.
fn load_reachable<C: Core>(rt: &mut Rt<H<C>>, env: O, n: O) -> R<O> {
    let module = rt.elab().module;
    let module_env_root = environment(rt, module)?;
    let module_env = module_env_root.0;
    let find = |rt: &mut Rt<H<C>>, env: O, m: O| -> R<Option<O>> {
        inc(m);
        // `Option Decl`, owned.
        let d = State(rt.call(rt.host.fns.find_ir_decl, &[borrowed_argument(rt, rt.host.fns.find_ir_decl, 0, env), m as u64])? as O);
        let d = d.ref_handle();
        Ok((!d.is_scalar()).then(|| d.field(0).to_owned().into_raw()))
    };
    let mut seen: rustc_hash::FxHashSet<u32> = Default::default();
    let mut own = Vec::new();
    let mut todo = vec![n];
    while let Some(m) = todo.pop() {
        // The runtime's function table keeps the name.
        mark_persistent(m);
        let f = rt.fun_id(m);
        if !seen.insert(f) {
            continue;
        }
        let loaded = match find(rt, env, m)? {
            Some(d)
                if (env != module_env
                    && build_ir_decl(rt, m).is_none()
                    && find(rt, module_env, m)?.map(dec).is_none())
                    || rt
                        .host
                        .exts
                        .resolved_ir
                        .get(&f)
                        .is_some_and(|&prev| prev != d as usize) =>
            {
                own.push(d);
                true
            }
            Some(d) => {
                dec(d);
                rt.fns[f as usize].head.is_none() && <H<C> as lean_rt::interp::Host>::resolve(rt, f)?
            }
            None => rt.fns[f as usize].head.is_none() && <H<C> as lean_rt::interp::Host>::resolve(rt, f)?,
        };
        if loaded && let Some(d) = find(rt, env, m)? {
            let f = rt.host.fns.ir_uses;
            let uses = State(rt.call(f, &[borrowed_argument(rt, f, 0, env), borrowed_argument(rt, f, 1, d)])? as O);
            dec(d);
            // The names it uses stay: the runtime's function table keeps them.
            mark_persistent(uses.0);
            let uses = uses.ref_handle();
            todo.extend((0..uses.array_size()).map(|i| uses.array_get(i).raw()));
        }
    }
    if own.is_empty() {
        return Ok(n);
    }
    for &d in &own {
        mark_persistent(d);
    }
    let key = (rt.fun_id(n), own.iter().map(|&d| d as usize).collect::<Vec<_>>());
    if let Some(&scoped) = rt.host.exts.eval_scoped.get(&key) {
        return Ok(scoped);
    }
    let k = rt.host.exts.eval_scopes;
    rt.host.exts.eval_scopes += 1;
    let scope = super::fun(rt, "Leap.scopeIRDecls");
    let decls = lean_rt::prims::array::mk_array(&own);
    inc(n);
    let out = State(rt.call(scope, &[bx(k) as u64, decls as u64, n as u64])? as O);
    mark_persistent(out.0);
    let (decls, scoped) = (out.ref_handle().field(0), out.ref_handle().field(1).raw());
    for i in 0..decls.array_size() {
        rt.add_decl(decls.array_get(i).raw());
    }
    rt.refuse_signature_errors();
    rt.host.exts.eval_scoped.insert(key, scoped);
    Ok(scoped)
}
fn eval_const_in<C: Core>(rt: &mut Rt<H<C>>, env: O, n: O) -> R<u64> {
    let get_sorry_dep = super::fun(rt, "Lean.IR.getSorryDep");
    let dep = State(rt.call(get_sorry_dep, &[borrowed_argument(rt, get_sorry_dep, 0, env), borrowed_argument(rt, get_sorry_dep, 1, n)])? as O);
    if !dep.ref_handle().is_scalar() {
        let culprit = lean_rt::name::name_string(dep.ref_handle().field(0).raw());
        drop(dep);
        let msg = format!("cannot evaluate code because '{culprit}' uses 'sorry' and/or contains errors");
        return Ok(mk(0, &[mk_string(&msg)], 0) as u64);
    }
    let scoped = load_reachable(rt, env, n)?;
    let f = rt.fun_id(scoped);
    if rt.fns[f as usize].head.is_none() {
        let msg = mk_string(&format!("unknown declaration '{}' (no IR)", lean_rt::name::name_string(n)));
        return Ok(mk(0, &[msg], 0) as u64);
    }
    let v = match rt.arity(f).expect("a function with IR") {
        0 if !rt.inits.contains_key(&f) && regular_init_fn(rt, env, n)? => {
            let msg = format!("cannot evaluate `[init]` declaration '{}' in the same module", lean_rt::name::name_string(n));
            return Ok(mk(0, &[mk_string(&msg)], 0) as u64);
        }
        0 => {
            // An unboxed result is boxed, as Lean's interpreter boxes it for `evalConst`'s caller.
            let ret = rt.fns[f as usize].head.as_ref().map(|h| h.ret.clone());
            let v = rt.call(f, &[])?;
            match ret {
                Some(t @ (lean_rt::ir::Ty::U8 | lean_rt::ir::Ty::U16 | lean_rt::ir::Ty::U32 | lean_rt::ir::Ty::U64 | lean_rt::ir::Ty::USize | lean_rt::ir::Ty::Float | lean_rt::ir::Ty::Float32)) => lean_rt::interp::box_scalar(&t, v),
                _ => {
                    inc(v as O);
                    v as O
                }
            }
        }
        _ => {
            // Isolated evaluations may compile a fresh wrapper under a name the runtime has used before.
            let boxed = super::boxed_function(rt, f)?;
            if boxed != f {
                load_reachable(rt, env, rt.fns[boxed as usize].name.raw())?;
            }
            super::closure(rt, boxed)?.into_raw()
        }
    };
    Ok(mk(1, &[v], 0) as u64)
}
/// `runInitAttrForMod` for image `image`, imported as `import` (an `EffectiveImport`, borrowed) into `env` (borrowed)
/// under the options `opts` (borrowed): its regular `[init]` initializers that wait for an import
/// (`MetaHost::pending_inits`), on the first import that reaches it, those of the import's phases (`Leap.initsToRun`),
/// in declaration order. The image counts as run from then on (`Leap.markModInitsRun`), as stock counts a module
/// (`interpretedModInits`): an initializer the phases left out never runs, its declaration uninitialized. `Err`: the
/// `IO.Error` the first failing one threw, which ends the import.
fn run_image_initializers<C: Core>(rt: &mut Rt<H<C>>, image: usize, env: O, opts: O, import: O) -> R<Result<(), O>> {
    let Some(inits) = rt.host.pending_inits.remove(&image) else { return Ok(Ok(())) };
    let name = rt.host.im.modules()[image].name;
    inc(name);
    let names = State(lean_rt::prims::array::mk_array(&[name]));
    let f = super::fun(rt, "Leap.markModInitsRun");
    let out = rt.call_borrowing(f, &[names.0 as u64, bx(0) as u64])? as O;
    dec(est_value(rt, out, "the imported modules' initializers")?);
    let decls: Vec<O> = inits.iter().map(|&f| rt.fns[f as usize].name.to_owned().into_raw()).collect();
    let decls = State(lean_rt::prims::array::mk_array(&decls));
    let g = super::fun(rt, "Leap.initsToRun");
    let runs = State(rt.call_borrowing(g, &[env as u64, opts as u64, import as u64, decls.0 as u64])? as O);
    for (k, f) in inits.into_iter().enumerate() {
        if runs.ref_handle().array_get(k).unbox() == 0 { continue; }
        if let Err(e) = rt.run_pending_init(f)? {
            return Ok(Err(e.into_raw()));
        }
    }
    Ok(Ok(()))
}

/// Whether `n` has a regular `[init]` initializer in `env` (borrowed): `getRegularInitFnNameFor?`.
fn regular_init_fn<C: Core>(rt: &mut Rt<H<C>>, env: O, n: O) -> R<bool> {
    let g = rt.find_str("Lean.getRegularInitFnNameFor?").expect("Lean.getRegularInitFnNameFor?");
    inc(n);
    let init = rt.call(g, &[borrowed_argument(rt, g, 0, env), n as u64])? as O;
    let some = !is_scalar(init);
    dec(init);
    Ok(some)
}
/// Lean's `runInitAttrs` on module `module`'s environment: `runInitAttrForMod` for each module of its import closure
/// in import order, an image's regular initializers that wait for an import ([`run_image_initializers`]) or a build
/// module's (`Leap.runModuleInits`, each `[init]` declaration at most once in the process); the images of the startup
/// roots' closure ran theirs when the runtime started (`STARTUP_ROOTS`), as stock's executable runs those of the
/// modules it links. What the initializers register (extensions, attributes) is in the states computed afterwards.
/// `Err`: the `IO.Error` an initializer threw, owned, as `importModules`' error.
pub fn run_initializers<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<Result<(), O>> {
    let env_root = environment(rt, module)?;
    let (header, srcs) = {
        let i = imported(rt, module)?;
        (i.header.0, i.srcs.clone())
    };
    let waiting = |rt: &Rt<H<C>>, src: &Src| match src { Src::Image(i) => rt.host.pending_inits.contains_key(&(*i as usize)), Src::Build(_) => true };
    if !srcs.iter().any(|(src, _)| waiting(rt, src)) {
        return Ok(Ok(()));
    }
    let f = rt.host.fns.run_module_inits;
    let opts = super::options::header(rt)?.into_raw();
    let modules = unsafe { ctor_get(header, 3) };
    let registered = registered_extensions(rt)?;
    rt.initializing += 1;
    let r = (|| {
        for (k, (src, _)) in srcs.iter().enumerate() {
            if !waiting(rt, src) {
                continue;
            }
            let m = unsafe { array_get(modules, k) };
            if let Src::Image(i) = src {
                if let Err(e) = run_image_initializers(rt, *i as usize, env_root.0, opts, m)? {
                    return Ok(Err(e));
                }
                continue;
            }
            inc(opts);
            let out = rt.call(f, &[env_root.argument(rt, f, 0), opts as u64, m as u64, bx(k) as u64, bx(0) as u64])? as O;
            // `EST.Out.ok ()` or `EST.Out.error e`.
            unsafe {
                let failed = tag(out) != 0;
                let e = ctor_get(out, 0);
                inc(e);
                dec(out);
                if failed {
                    return Ok(Err(e));
                }
                dec(e);
            }
        }
        Ok(Ok(()))
    })();
    rt.initializing -= 1;
    dec(opts);
    // Extensions the initializers registered (`registerSimpleScopedEnvExtension`, `register_simp_attr`'s simp and
    // simproc sets) are recorded, decoded and layered as those registered at startup.
    if registered_extensions(rt)? != registered {
        rt.host.record_exts = None;
        rt.host.exts.decoded = None;
        if let Some(descrs) = rt.host.exts.scoped_descrs.take() {
            for (_, d) in descrs {
                dec(d);
            }
        }
    }
    // `updateEnvAttributes`: the attributes they registered join `attributeExtension`'s state, which its
    // `addImportedFn` takes from `attributeMapRef`.
    let attrs = rt.find_str("Lean.attributeExtension").expect("attributeExtension");
    let p = rt.call(attrs, &[])? as O;
    let i = ext_idx(unsafe { ctor_get(p, 0) });
    if rt.host.exts.lane_mode {
        rt.host.exts.lane_invalidated_deps.insert(i);
        rt.host.exts.lane_dependency_states.retain(|&(_, j), _| j != i);
    } else {
        rt.host.exts.dependency_states.retain(|&(_, j), s| {
            if j == i { dec(*s); }
            j != i
        });
    }
    rt.host.exts.imported_states.retain(|&(_, j), _| j != i);
    forget_states(rt);
    rt.host.exts.realizations.finish_initializers(module);
    r
}

/// The names of the registered persistent extensions by extension index.
pub(super) fn extension_names<C: Core>(rt: &mut Rt<H<C>>) -> R<FxHashMap<usize, String>> {
    let r = rt.call(rt.host.fns.pexts_ref, &[])? as O;
    let exts = State::reference_value(r);
    let exts = exts.ref_handle();
    Ok((0..exts.array_size()).map(|k| {
        let p = exts.array_get(k);
        (ext_idx(p.field(0).raw()), lean_rt::name::name_string(p.field(1).raw()))
    }).collect())
}

/// How many persistent extensions are registered (`persistentEnvExtensionsRef`).
fn registered_extensions<C: Core>(rt: &mut Rt<H<C>>) -> R<usize> {
    let r = rt.call(rt.host.fns.pexts_ref, &[])? as O;
    Ok(State::reference_value(r).ref_handle().array_size())
}

lean_rt::prim! {
    /// `runInit (env) (opts) (decl initDecl)`: run `initDecl`, an `IO` action, its IR from `env`, and keep its value
    /// as `decl`'s.
    pub(super) fn run_init[C: Core](rt: H<C>, env: Ref, _opts: Ref, decl: Ref, init: Ref, _w: Erased) -> Obj {
        owned(run_init_in(rt, env.raw(), decl.raw(), init.raw()))
    }
}

fn run_init_in<C: Core>(rt: &mut Rt<H<C>>, env: O, decl: O, init: O) -> R<u64> {
    rt.host.eval_envs.push(env);
    let r = (|| {
        let mut fs = [0; 2];
        for (k, n) in [decl, init].into_iter().enumerate() {
            let f = rt.fun_id(n);
            if rt.fns[f as usize].head.is_none() && !<H<C> as lean_rt::interp::Host>::resolve(rt, f)? {
                return Ok(Err(format!("unknown declaration '{}' (no IR)", lean_rt::name::name_string(n))));
            }
            fs[k] = f;
        }
        rt.uninitialized.remove(&fs[0]);
        rt.inits.insert(fs[0], fs[1]);
        rt.init_order.push(fs[0]);
        Ok(match rt.run_inits().pop() {
            None => Ok(()),
            Some(failed) => Err(failed),
        })
    })();
    rt.host.eval_envs.pop();
    Ok(match r? {
        Ok(()) => lean_rt::prims::sys::io_ok(bx(0)),
        Err(m) => lean_rt::prims::sys::io_error_msg(&m),
    } as u64)
}

/// `addDecl` of an `inductDecl lparams nparams types isUnsafe` (`a` as `add_decl` takes them) from a command
/// elaborator: the kernel declares the block, whose types, constructors and recursors are the module's constants.
/// An `inductDecl` (borrowed): its universe parameters, parameter count, types with their constructors, and whether
/// it is unsafe; `None` when the parameter count is outside the kernel index range.
type InductDecl = (Vec<Name>, u32, Vec<(Name, crate::expr::Expr, Vec<(Name, crate::expr::Expr)>)>, bool);

/// The elements of the `List` `l`.
fn list_elems(mut l: Ref<'_>) -> Vec<Ref<'_>> {
    let mut v = Vec::new();
    while !l.is_scalar() {
        v.push(l.field(0));
        l = l.field(1);
    }
    v
}

fn decode_inductive<C: Core>(rt: &mut Rt<H<C>>, d: Ref<'_>) -> R<Option<InductDecl>> {
    let lparams: Vec<Name> = list_elems(d.field(0)).into_iter().map(|n| native_name(&mut rt.host, n.raw())).collect();
    let Ok(nparams) = super::nat(d.field(1).raw(), "inductive parameter count out of range") else {
        return Ok(None);
    };
    let unsafe_ = d.scalar_field::<u8>(3, 0) != 0;
    let mut types = Vec::new();
    for t in list_elems(d.field(2)) {
        let name = native_name(&mut rt.host, t.field(0).raw());
        let ty = super::handles::to_expr(&mut rt.host, t.field(1))?;
        let mut ctors = Vec::new();
        for k in list_elems(t.field(2)) {
            let cn = native_name(&mut rt.host, k.field(0).raw());
            ctors.push((cn, super::handles::to_expr(&mut rt.host, k.field(1))?));
        }
        types.push((name, ty, ctors));
    }
    Ok(Some((lparams, nparams, types, unsafe_)))
}

/// `IO.CancelToken` is an optional token whose `setRef` Lean's `checkInterrupted` reads.
fn cancel_token_set(cancel: Ref<'_>) -> bool {
    // SAFETY: the token's `IO.Ref Bool`, a cell.
    !cancel.is_scalar() && unsafe { *cell_val(cancel.field(0).field(1).raw()) } != bx(0)
}

lean_rt::prim! {
    /// Lean's `addDeclCheck (env) (maxHeartbeats) (maxRecDepth) (decl : @&) (cancelTk? : @&)` (`lean_elab_add_decl`,
    /// under `Environment.addDeclCore`): Lean code adding a declaration to an environment itself.
    pub(super) fn add_decl_check[C: Core](rt: H<C>, env: Obj, max_heartbeats: usize, max_rec_depth: usize, decl: Ref, cancel: Ref) -> Obj {
        let cancelled = || cancel_token_set(cancel);
        let limits = crate::kernel::worker::Limits { heartbeats: max_heartbeats as u64, max_rec_depth: u32::try_from(max_rec_depth).unwrap_or(u32::MAX), cancelled: &cancelled };
        owned(add_decl_to(rt, env.borrow(), decl, true, &limits))
    }
}

lean_rt::prim! {
    /// Lean's `Kernel.Environment.addDeclCore (env) (maxHeartbeats) (maxRecDepth) (decl : @&) (cancelTk? : @&)`
    /// (`lean_add_decl`): `addDeclCheck` on a kernel environment.
    pub(super) fn kernel_add_decl[C: Core](rt: H<C>, env: Obj, max_heartbeats: usize, max_rec_depth: usize, decl: Ref, cancel: Ref) -> Obj {
        let cancelled = || cancel_token_set(cancel);
        let limits = crate::kernel::worker::Limits { heartbeats: max_heartbeats as u64, max_rec_depth: u32::try_from(max_rec_depth).unwrap_or(u32::MAX), cancelled: &cancelled };
        owned(add_decl_to(rt, env.borrow(), decl, true, &limits))
    }
}

lean_rt::prim! {
    /// Lean's `Kernel.Environment.addDeclWithoutChecking (env) (decl : @&)` (`lean_add_decl_without_checking`).
    pub(super) fn kernel_add_decl_without_checking[C: Core](rt: H<C>, env: Obj, decl: Ref) -> Obj {
        owned(add_decl_to(rt, env.borrow(), decl, false, &crate::kernel::worker::Limits::NONE))
    }
}

lean_rt::prim! {
    /// Lean's `Environment.addDeclWithoutChecking (env) (decl : @&)` (`lean_elab_add_decl_without_checking`).
    pub(super) fn add_decl_without_checking[C: Core](rt: H<C>, env: Obj, decl: Ref) -> Obj {
        owned(add_decl_to(rt, env.borrow(), decl, false, &crate::kernel::worker::Limits::NONE))
    }
}

/// Lean code adding the declaration `d` to `env` (both borrowed), an `Environment` or a `Kernel.Environment` (which
/// has no exported view). With `check`, the kernel checks it once (a layer, or an inductive block at once); without, it
/// checks the published constants with the module's (our builds check every declaration). Accepted, its constants are
/// published at a new constants epoch and the environment at that epoch is returned (one that drops it gives them up,
/// `forget_unseen`); refused, the kernel's exception. A saved environment's value (`importEnv?`'s) takes the
/// declaration in its own context (`realize::add_to_saved`).
fn add_decl_to<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, d: Ref<'_>, check: bool, limits: &crate::kernel::worker::Limits) -> R<u64> {
    realize::add_to_saved(rt, env.raw(), |rt| add_decl_here(rt, env, d, check, limits))
}

fn add_decl_here<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, d: Ref<'_>, check: bool, limits: &crate::kernel::worker::Limits) -> R<u64> {
    let added: crate::meta::R<Vec<Name>> = match if d.is_scalar() { 4 } else { d.obj_tag() } {
        0..=3 | 5 => {
            let aux = decode_decls(rt, d)?;
            let mutual = d.obj_tag() == 5;
            if mutual && let Some(report) = mutual_header_error(rt.elab(), &aux) {
                let ex = super::kernel_exception::exception_object(rt, Some(&report), "")?;
                return Ok(mk(0, &[ex], 0) as u64);
            }
            // The kernel's check of the declarations' terms.
            if let Some((name, kind, e)) = aux.iter().find_map(|x| rt.elab().lean_const_term_fault(x).map(|(k, e)| (x.name, k, e))) {
                let ex = super::kernel_exception::decl_term_exception(rt, kind, name, e)?;
                return Ok(mk(0, &[ex], 0) as u64);
            }
            // A kernel environment (`Kernel.Environment`, six fields) has no exported view.
            let exporting = env.num_objs() != 6 && env.scalar_field::<u8>(8, 0) != 0;
            let names: Vec<Name> = aux.iter().map(|x| x.name).collect();
            let elab = rt.elab();
            (|| {
                let export = super::LeanExport { exporting, force: false, private_in_public: false };
                let decls = aux.into_iter().map(|x| elab.prepare_lean_const(x, export)).collect::<crate::meta::R<Vec<_>>>()?;
                if check {
                    elab.m.check_declaration_batch(&decls.iter().map(|(c, _)| c).collect::<Vec<_>>(), mutual, limits)?;
                }
                for (c, export) in decls {
                    if let Err(e) = elab.publish_lean_const(c, export) {
                        elab.m.retract_declarations(&names)?;
                        return Err(e);
                    }
                }
                Ok(names)
            })()
        }
        // `quotDecl`, as `environment::add_quot` adds it: nothing when the environment has the primitives.
        4 => {
            let elab = rt.elab();
            (|| {
                let cs = elab.quotient_primitives()?;
                let names: Vec<Name> = cs.iter().map(|c| c.name).collect();
                if check {
                    elab.m.check_declaration_batch(&cs.iter().collect::<Vec<_>>(), false, limits)?;
                }
                for c in cs {
                    if let Err(e) = elab.publish_lean_const(c, crate::modules::Exported::AsIs) {
                        elab.m.retract_declarations(&names)?;
                        return Err(e);
                    }
                }
                Ok(names)
            })()
        }
        6 => match decode_inductive(rt, d)? {
            Some((lparams, nparams, types, unsafe_)) => rt.elab().add_lean_inductive(lparams, nparams, types, unsafe_),
            None => Err(crate::meta::Ex::error("invalid inductive datatype, number of parameters is too big")),
        },
        _ => Err(crate::meta::Ex::error("addDecl: an unknown kind of declaration")),
    };
    match added {
        Ok(names) => {
            let module = rt.elab().module;
            let installations = installed(rt, names.iter().copied());
            let epoch = rt.host.exts.enter_constants_epoch(module, env_epoch(env.raw()), &installations);
            let out = with_epoch(rt, env.raw(), epoch);
            // Lean's `addDeclCheck` changes the kernel environment alone: `Environment.addDeclCore` adds the constants to
            // the collections of `asyncConstsMap` the environment had.
            if env.num_objs() == 8 {
                // SAFETY: the fresh environment `with_epoch` made, ours; its field 3 replaced by another reference.
                unsafe {
                    dec(ctor_get(out, 3));
                    ctor_set(out, 3, env.field(3).to_owned().into_raw());
                }
            }
            Ok(mk(1, &[out], 0) as u64)
        }
        Err(e) => {
            let text = super::messages::ex_text(rt, &e);
            let report = rt.elab().m.take_kernel_report();
            let ex = super::kernel_exception::exception_object(rt, report.as_ref(), &text)?;
            Ok(mk(0, &[ex], 0) as u64)
        }
    }
}

fn add_inductive_decl<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], nested_frontend: bool) -> R<u64> {
    if !(rt.host.command && rt.host.realizing.is_empty() || nested_frontend) {
        return super::boundary::meta_error(rt, "addDecl from Lean code: an inductive type outside a command elaborator");
    }
    // SAFETY: `addDecl`'s declaration, borrowed.
    let Some((lparams, nparams, types, unsafe_)) = decode_inductive(rt, unsafe { Ref::from_raw(a[0] as O) })? else {
        return super::boundary::meta_error(rt, "invalid inductive datatype, number of parameters is too big");
    };
    if let Err(e) = super::boundary::commit_command_aux(rt, super::boundary::lent_core_context(a[2] as O), super::boundary::lent_cell(a[3] as O))? {
        return super::boundary::ex_error(rt, e);
    }
    drop(rt.elab().m.take_kernel_report());
    match rt.elab().add_lean_inductive(lparams, nparams, types, unsafe_) {
        Ok(names) => {
            added_constants(rt, &names, a[3] as O);
            Ok(lean_rt::prims::sys::io_ok(bx(0)) as u64)
        }
        Err(e) => {
            let Some(report) = rt.elab().m.take_kernel_report() else {
                return super::boundary::ex_error(rt, e);
            };
            let opts = State(rt.call_borrowing(rt.host.fns.core_options, &[a[2]])? as O);
            super::kernel_exception::kernel_error(rt, Some(&report), "", opts.0)
        }
    }
}

lean_rt::prim! {
    /// `mkCasesOnImp (env) (declName)`: the native `casesOn` of the inductive type `declName` of the environment in
    /// force, as a `Declaration.defnDecl`, or `Kernel.Exception.other` with the native error.
    pub(super) fn mk_cases_on_imp[C: Core](rt: H<C>, env: Obj, decl_name: Ref) -> Obj {
        owned(realize::with_environment(rt, env.borrow().raw(), |rt| mk_cases_on(rt, decl_name.raw())))
    }
}

fn mk_cases_on<C: Core>(rt: &mut Rt<H<C>>, decl_name: O) -> R<u64> {
    let n = native_name(&mut rt.host, decl_name);
    let r = rt.elab().mk_cases_on(n);
    Ok(match r {
        Ok(c) => {
            let Kind::Def { value, hints, .. } = c.kind else { unreachable!("casesOn is a definition") };
            let h = &mut rt.host;
            let name = lean_name(h, c.name);
            let lps = names(h, &c.lparams);
            let ty = expr(h, c.ty).into_raw();
            let cv = mk(0, &[name, lps, ty], 0);
            let all = names(h, c.all());
            let v = definition_val(cv, expr(h, value).into_raw(), hints, all, definition_safety(&c));
            mk(1, &[mk(1, &[v], 0)], 0) as u64
        }
        Err(e) => {
            let msg = super::messages::ex_text(rt, &e);
            mk(0, &[mk(12, &[mk_string(&msg)], 0)], 0) as u64
        }
    })
}

lean_rt::prim! {
    /// `evalCheckMeta (env) (constName)`: `Except.ok ()`; the meta layer runs whatever IR the environment has.
    pub(super) fn eval_check_meta[C: Core](rt: H<C>, _env: Obj, _const_name: Obj) -> Obj {
        Ok(unsafe { Obj::from_raw(mk(1, &[bx(0)], 0)) })
    }
}

// `addDecl (decl) (forceExpose)` in the caller's Core context and state. Commands publish directly into their
// environment. Native term elaboration stages auxiliary declarations until its command publishes them.
lean_rt::prim! {
    fn add_decl[C: Core](rt: H<C>, decl: Obj, force_expose: u8, core_context: Ref, core_state: Ref, _w: Erased) -> Obj {
        let a = [decl.borrow().raw() as u64, force_expose as u64, core_context.raw() as u64, core_state.raw() as u64, bx(0) as u64];
        owned(add_decl_in(rt, &a))
    }
}

/// Lean's `warnIfUsesSorry (decl)` of `addDecl (decl) (forceExpose)` in the caller's Core context and state (`a`,
/// borrowed), in a snapshot task where `addDecl` checks in a task (`Leap.addDeclWarnIfUsesSorry`): the exception's
/// result when it throws.
fn warn_if_uses_sorry<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<Option<u64>> {
    let f = super::fun(rt, "Leap.addDeclWarnIfUsesSorry");
    let r = rt.call_borrowing(f, &[a[0], a[2], a[3], bx(0) as u64])? as O;
    if unsafe { tag(r) } != 0 {
        return Ok(Some(r as u64));
    }
    dec(r);
    Ok(None)
}

/// `addDecl`, its arguments `a` borrowed. With `Elab.async`, Lean checks a definition, theorem, opaque or axiom in a
/// task (`Core.wrapAsyncAsSnapshot`), whose `mkChild` moves the caller's declaration name generator past a child.
fn add_decl_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let opts = State(rt.call_borrowing(rt.host.fns.core_options, &[a[2]])? as O);
    let d = a[0] as O;
    let can_fork = !is_scalar(d) && unsafe {
        match tag(d) {
            0..=3 => true,
            5 => {
                let defs = ctor_get(d, 0);
                !is_scalar(defs) && is_scalar(ctor_get(defs, 1))
            }
            _ => false,
        }
    };
    let key = State(lean_rt::images::mk_name("Elab.async"));
    let env = unsafe { ctor_get(*cell_val(a[3] as O), 0) };
    let nested_frontend = realize::in_import_root(rt, realize::scope(env));
    let default = u64::from(!nested_frontend && rt.elab().m.opts().elab_async);
    let async_check = can_fork && super::options::bool_value(opts.0, key.0, default) != 0;
    let view = super::enter_caller(rt, a[3] as O);
    let r = realize::with_core_environment(rt, a[3] as O, |rt| {
        add_decl_active(rt, a, opts.0, async_check, nested_frontend)
    });
    super::leave_caller(rt, view);
    let r = r?;
    if async_check {
        advance_decl_ngen(rt, a[3] as O)?;
    }
    Ok(r)
}

/// `compileDecls (decls) (logErrors)` in `CoreM` (all borrowed), run where it is called: under `Elab.async` Lean
/// compiles in a task (`Core.wrapAsyncAsSnapshot`), whose generator forks and snapshot task
/// `Leap.compileDeclsInPlace` makes.
fn compile_decls<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    // `decls`, `logErrors`, the Core context and state and the world, after any erased arguments.
    rt.call_borrowing(rt.host.fns.compile_decls_in_place, &a[a.len() - 5..])
}

/// The constants of a definition, theorem, axiom, opaque or mutual-definition `Declaration` (borrowed), as auxiliary
/// declarations exported as the module exports one of its own.
fn decode_decls<C: Core>(rt: &mut Rt<H<C>>, d: Ref<'_>) -> R<Vec<crate::elab::decl::AuxDecl>> {
    let mutual = d.obj_tag() == 5;
    let decls: Vec<Ref<'_>> = if mutual {
        let mut v = Vec::new();
        let mut l = d.field(0);
        while !l.is_scalar() {
            v.push(l);
            l = l.field(1);
        }
        v
    } else {
        vec![d]
    };
    let mut aux = Vec::new();
    for x in decls {
        // A `mutualDefnDecl` lists `DefinitionVal`s, the others hold their value in field 0.
        let (t, v) = if mutual { (1, x.field(0)) } else { (d.obj_tag(), d.field(0)) };
        let cv = v.field(0);
        let name = native_name(&mut rt.host, cv.field(0).raw());
        // SAFETY: a `ConstantVal`'s universe parameters, a `List Name`.
        let lparams = super::scopes::names_of(&mut rt.host, unsafe { cv.field(1).cast() });
        let ty = super::handles::to_expr(&mut rt.host, cv.field(2))?;
        // `AxiomVal`: object toConstantVal, scalar isUnsafe; an axiom has no value.
        let value = if t == 0 {
            ty
        } else {
            super::handles::to_expr(&mut rt.host, v.field(1))?
        };
        let mut unsafe_ = false;
        let mut partial = false;
        // `all`: field 3 of a `DefinitionVal`, field 2 of a `TheoremVal` or `OpaqueVal`.
        let all_field = match t {
            0 => None,
            1 => Some(v.field(3)),
            _ => Some(v.field(2)),
        };
        // SAFETY: a declaration value's `all`, a `List Name`.
        let all = match all_field {
            None => crate::env::Block::Alone,
            Some(f) => crate::env::Block::of(name, super::scopes::names_of(&mut rt.host, unsafe { f.cast() })),
        };
        let kind = match t {
            0 => {
                unsafe_ = v.scalar_field::<u8>(1, 0) != 0;
                crate::elab::decl::AuxKind::Axiom
            }
            // `DefinitionVal`: objects toConstantVal, value, hints, all; scalar safety (unsafe, safe, partial).
            1 => {
                let safety = v.scalar_field::<u8>(4, 0);
                unsafe_ = safety == 0;
                partial = safety == 2;
                let h = v.field(2);
                let hints = if h.is_scalar() {
                    if h.unbox() == 0 { Hints::Opaque } else { Hints::Abbrev }
                } else {
                    Hints::Regular(h.scalar_field::<u32>(0, 0))
                };
                crate::elab::decl::AuxKind::Def(hints)
            }
            2 => crate::elab::decl::AuxKind::Thm,
            // `OpaqueVal`: objects toConstantVal, value, all; scalar isUnsafe.
            _ => {
                unsafe_ = v.scalar_field::<u8>(3, 0) != 0;
                crate::elab::decl::AuxKind::Opaque
            }
        };
        let exported = rt.elab().aux_export(name, kind);
        aux.push(crate::elab::decl::AuxDecl { name, lparams, ty, value, kind, exported, unsafe_, partial, kernel_replacement: None, all });
    }
    Ok(aux)
}

/// A raw mutual declaration has one safety annotation and one list of universe parameters for the block.
/// Check the headers before encoding the kernel request, whose constants have unique names.
fn mutual_header_error<C: Core>(elab: &crate::elab::Elab<C>, defs: &[crate::elab::decl::AuxDecl]) -> Option<crate::kernel::report::Report> {
    use crate::kernel::report::{Exception, Report};
    let invalid = |text: &str| Some(Report::without_terms(Exception::Other(text.into())));
    let Some(first) = defs.first() else { return invalid("invalid empty mutual definition") };
    if !first.unsafe_ && !first.partial {
        return invalid("invalid mutual definition, declaration is not tagged as unsafe/partial");
    }
    let names = &elab.m.st_ref().names;
    let mut seen = FxHashSet::default();
    for def in defs {
        if (def.unsafe_, def.partial) != (first.unsafe_, first.partial) {
            return invalid("invalid mutual definition, declarations must have the same safety annotation");
        }
        if def.lparams != first.lparams {
            return invalid("invalid mutual definition, declarations must have the same universe level parameters");
        }
        if !seen.insert(def.name) {
            return invalid(&format!("invalid mutual definition, duplicate declaration name '{}'", names.display(def.name)));
        }
        if elab.m.sees_name_in_view(def.name) {
            return Some(Report::already_declared(names, def.name));
        }
    }
    None
}

enum StagedRefusal {
    DeclarationTerm(Name, usize, crate::expr::Expr),
    Kernel(Option<crate::kernel::report::Report>, String),
}

/// A term or tactic can call `addDecl` with checking forced synchronous. Its declarations are still
/// owned by that term, but the kernel's refusal is returned before the caller continues.
fn check_staged_add_decl<C: Core>(
    rt: &mut Rt<H<C>>, a: &[u64], opts: O, aux: &mut Vec<crate::elab::decl::AuxDecl>, mutual: bool,
) -> R<Option<u64>> {
    use crate::elab::decl::{AuxDecl, AuxKind};
    let elab = rt.elab();
    let names: Vec<_> = aux.iter().map(|x| x.name).collect();
    if let [name] = names.as_slice()
        && (elab.m.sees_name_in_view(*name) || elab.aux_decls.iter().any(|d| d.name == *name))
    {
        let report = crate::kernel::report::Report::already_declared(&elab.m.st_ref().names, *name);
        let error = super::kernel_exception::kernel_error(rt, Some(&report), "", opts)?;
        return Ok(Some(error));
    }

    let refusal = if mutual && let Some(report) = mutual_header_error(elab, aux) {
        StagedRefusal::Kernel(Some(report), String::new())
    } else if let Some((name, kind, expr)) = aux.iter().find_map(|x| {
        elab.lean_const_term_fault(x).map(|(kind, expr)| (x.name, kind, expr))
    }) {
        StagedRefusal::DeclarationTerm(name, kind, expr)
    } else {
        let decls: Vec<_> = aux.iter_mut().map(|d| {
            d.ty = elab.m.instantiate_mvars(d.ty);
            d.value = elab.m.instantiate_mvars(d.value);
            d.constant()
        }).collect();
        let batch: Vec<_> = decls.iter().collect();
        if let Err(error) = elab.check_staged_aux(&batch, mutual) {
            let report = elab.m.take_kernel_report();
            StagedRefusal::Kernel(report, super::messages::ex_text(rt, &error))
        } else {
            return Ok(None);
        }
    };

    let elab = rt.elab();
    let at_type = match &aux[..] {
        [d] if !mutual && matches!(d.kind, AuxKind::Def(_) | AuxKind::Thm) => {
            let ty = elab.m.instantiate_mvars(d.ty);
            let st = elab.m.st_ref();
            (!st.ex.has_any_mvar(ty) && !st.has_fvar(ty)).then(|| Const {
                ty, kind: Kind::Axiom, unsafe_: false, ..d.constant()
            })
        }
        _ => None,
    };
    let axiom = elab.add_as_axiom_with(&names, at_type, |me, a| me.check_staged_aux(&[a], false).is_ok());
    let mut retained = None;
    if let Some(axiom) = axiom {
        let name = axiom.name;
        let queued = if let [d] = &mut aux[..] {
            d.kernel_replacement = Some(Box::new(axiom));
            aux.pop().expect("the singleton declaration")
        } else {
            AuxDecl {
                name, lparams: axiom.lparams, ty: axiom.ty, value: axiom.ty,
                kind: AuxKind::Axiom, exported: Exported::AsIs, unsafe_: false,
                partial: false, kernel_replacement: None, all: crate::env::Block::Alone,
            }
        };
        rt.elab().queue_aux_decl(queued);
        retained = Some(name);
    } else if let [d] = &aux[..] {
        rt.elab().add_preliminary_aux(d.constant(), d.exported);
        retained = Some(d.name);
    }
    if let Some(name) = retained {
        bind_constants(rt, std::iter::once((name, true)), a[3] as O);
    }
    let error = match refusal {
        StagedRefusal::DeclarationTerm(name, kind, term) =>
            super::kernel_exception::decl_term_error(rt, kind, name, term, opts)?,
        StagedRefusal::Kernel(report, text) =>
            super::kernel_exception::kernel_error(rt, report.as_ref(), &text, opts)?,
    };
    Ok(Some(error))
}

fn add_decl_active<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], opts: O, async_check: bool, nested_frontend: bool) -> R<u64> {
    // SAFETY: `addDecl`'s declaration, borrowed.
    let d: Ref<'_> = unsafe { Ref::from_raw(a[0] as O) };
    match if d.is_scalar() { 4 } else { d.obj_tag() } {
        0..=3 | 5 => {}
        6 => {
            if let Some(error) = warn_if_uses_sorry(rt, a)? {
                return Ok(error);
            }
            return add_inductive_decl(rt, a, nested_frontend);
        }
        // `quotDecl`: Lean's `addDecl` adds it to the environment (`Environment.addDecl`) and sets that.
        4 => {
            let state = a[3] as O;
            // SAFETY: the Core state's cell, whose value's field 0 is its environment.
            let env = unsafe { Ref::from_raw(ctor_get(*cell_val(state), 0)) };
            let r = add_decl_to(rt, env, d, true, &crate::kernel::worker::Limits::NONE)? as O;
            unsafe {
                let value = ctor_get(r, 0);
                inc(value);
                let refused = tag(r) == 0;
                dec(r);
                if refused {
                    let f = super::fun(rt, "Leap.kernelError");
                    inc(opts);
                    let e = rt.call(f, &[value as u64, opts as u64])? as O;
                    let out = alloc_ctor(1, 1, 0);
                    ctor_set(out, 0, e);
                    return Ok(out as u64);
                }
                update_state_environment(state, |_| value);
            }
            return Ok(lean_rt::prims::sys::io_ok(bx(0)) as u64);
        }
        _ => return super::boundary::meta_error(rt, "addDecl from Lean code: an unknown kind of declaration"),
    }
    let mut aux = decode_decls(rt, d)?;
    let mutual = d.obj_tag() == 5;
    // Constants of these names that an environment Lean code went back from has stay for the environments that have
    // them, superseded where these are bound.
    let added: Vec<Name> = aux.iter().map(|x| x.name).collect();
    super::supersede_hidden(rt, &added).map_err(lean_rt::interp::Trap)?;
    // `warnIfUsesSorry` before the kernel checks the declaration; it logs nothing unless the declaration mentions
    // `sorryAx`.
    let elab = rt.elab();
    if aux.iter().any(|x| elab.has_sorry(x.ty) || elab.has_sorry(x.value)) && let Some(error) = warn_if_uses_sorry(rt, a)? {
        return Ok(error);
    }
    // An attribute's realizations for a declaration the current command hides (its equations) are the native
    // elaborator's. Realizations for an already visible declaration run in the attribute's context and keep their
    // original proofs and export metadata, and the handler's own declarations (`mkAuxLemma`) are added as any
    // command's.
    let older = rt.host.realizing.last().copied().flatten();
    if let Some(attr) = rt.host.adds_native.clone().filter(|_| rt.host.realizing.last() == Some(&None)) {
        let names: Vec<String> = aux.iter().map(|x| rt.elab().m.st_ref().names.display(x.name).to_string()).collect();
        let msg = format!("attribute {attr}: Lean's code adds {}, which must be the native elaborator's", names.join(", "));
        return super::boundary::meta_error(rt, &msg);
    }
    // Command elaboration publishes constants in its environment. A nested frontend publishes and checks them
    // before saving its environment, so later commands can use them in kernel queries and inductive declarations.
    if rt.host.command && rt.host.realizing.is_empty() || nested_frontend {
        let async_check = async_check && !nested_frontend;
        let state = a[3] as O;
        let env = unsafe { ctor_get(*cell_val(state), 0) };
        // The constants it adds are in that environment's epochs. A command can restore its Lean environment and retry
        // before the enclosing frame returns: the records of what it went back from leave with them, and the engine
        // does not see its constants (`enter_caller`).
        select_constants_epoch(rt, env);
        super::layers::select_environment(rt, env, super::layers::Selection::After(0)).map_err(lean_rt::interp::Trap)?;
        // The auxiliary declarations the native elaborator made for the command's Lean code so far are in Lean's
        // environment already, as Lean's `addDecl` of an auxiliary lemma or matcher puts them there.
        if let Err(e) = super::boundary::commit_command_aux(rt, super::boundary::lent_core_context(a[2] as O), super::boundary::lent_cell(state))? {
            return super::boundary::ex_error(rt, e);
        }
        let force = a[1] & 1 != 0;
        let env = unsafe { ctor_get(*cell_val(state), 0) };
        let exporting = unsafe { *ctor_scalar(env, 8, 0) } != 0;
        let key = State(lean_rt::images::mk_name("backward.privateInPublic"));
        let private_in_public = super::options::bool_value(opts, key.0, 0) != 0;
        let export = super::LeanExport { exporting, force, private_in_public };
        let names: Vec<Name> = aux.iter().map(|x| x.name).collect();
        // addDecl rejects an existing name before it starts a singleton's check.
        if mutual && let [name] = names.as_slice() && rt.elab().m.sees_name_in_view(*name) {
            let report = crate::kernel::report::Report::already_declared(&rt.elab().m.st_ref().names, *name);
            return super::kernel_exception::kernel_error(rt, Some(&report), "", opts);
        }
        let header_error = mutual.then(|| mutual_header_error(rt.elab(), &aux)).flatten();
        if let Some(report) = &header_error && !async_check {
            let recovered = match rt.elab().publish_refused_mutual(&names) {
                Ok(name) => name,
                Err(e) => return super::boundary::ex_error(rt, e),
            };
            if let Some(name) = recovered {
                added_constants(rt, &[name], state);
            }
            return super::kernel_exception::kernel_error(rt, Some(report), "", opts);
        }
        // The kernel refuses a declaration whose terms have metavariables or free variables: now when checking now,
        // else after the command, as `addDeclCore`'s checking task does, the elaborator going on with its preliminary
        // constant and the kernel taking `addAsAxiom`'s replacement.
        let term_fault = aux.iter().find_map(|x| rt.elab().lean_const_term_fault(x).map(|(k, e)| (x.name, k, e)));
        if let Some(text) = match (header_error, term_fault) {
            (Some(report), _) => match report.exception {
                crate::kernel::report::Exception::Other(text) => Some(text),
                _ => return super::kernel_exception::kernel_error(rt, Some(&report), "", opts),
            },
            (None, Some((name, kind, e))) => {
                if !async_check {
                    return super::kernel_exception::decl_term_error(rt, kind, name, e, opts);
                }
                Some(super::kernel_exception::decl_term_text(rt, kind, name, e, opts)?)
            }
            _ => None,
        } {
            let d = aux.into_iter().next().expect("one declaration checked after its command");
            let name = d.name;
            let elab = rt.elab();
            let (c, export, fallback, replacement) = elab.provisional_lean_const(d, export, mutual);
            if let Err(e) = elab.publish_lean_const(c, export) {
                return super::boundary::meta_error(rt, &format!("{e:?}"));
            }
            rt.elab().m.kernel_refuse(name, text, fallback, replacement);
            added_constants(rt, &[name], state);
            return Ok(lean_rt::prims::sys::io_ok(bx(0)) as u64);
        }
        let elab = rt.elab();
        // The kernel's refusal, which Lean code receives as `throwKernelException`'s error.
        let mut refused = None;
        let result = (|| {
            let decls = aux.into_iter().map(|x| elab.prepare_lean_const(x, export)).collect::<crate::meta::R<Vec<_>>>()?;
            if !async_check {
                let batch = decls.iter().map(|(c, _)| c).collect::<Vec<_>>();
                let core_ctx = super::boundary::lent_core_context(a[2] as O);
                let (_, heartbeats) = super::boundary::core_heartbeat_budget(core_ctx);
                let cancel = core_ctx.erase().field(0).field(10);
                let cancelled = || cancel_token_set(cancel);
                let max_rec_depth = super::boundary::core_recursion_depth(core_ctx).limit.unwrap_or(0);
                let limits = crate::kernel::worker::Limits { heartbeats, max_rec_depth, cancelled: &cancelled };
                if let Err(e) = elab.m.check_declaration_batch(&batch, mutual, &limits) {
                    let report = elab.m.take_kernel_report();
                    let recovered = elab.publish_refused(decls, mutual)?;
                    refused = Some((report, recovered));
                    return Err(e);
                }
            }
            for (c, export) in decls {
                if let Err(e) = elab.publish_lean_const(c, export) {
                    elab.m.retract_declarations(&names)?;
                    return Err(e);
                }
            }
            Ok(())
        })();
        if let Err(e) = result {
            let msg = super::messages::ex_text(rt, &e);
            if let Some((report, recovered)) = refused {
                if let Some(name) = recovered {
                    added_constants(rt, &[name], state);
                }
                return super::kernel_exception::kernel_error(rt, report.as_ref(), &msg, opts);
            }
            return super::boundary::meta_error(rt, &msg);
        }
        if async_check {
            let core_ctx = super::boundary::lent_core_context(a[2] as O);
            let (_, heartbeats) = super::boundary::core_heartbeat_budget(core_ctx);
            let max_rec_depth = super::boundary::core_recursion_depth(core_ctx).limit.unwrap_or(0);
            rt.elab().m.limit_pending_declarations(&names, heartbeats, max_rec_depth);
        }
        added_constants(rt, &names, state);
        return Ok(lean_rt::prims::sys::io_ok(bx(0)) as u64);
    }
    let staged_sync = rt.host.realizing.is_empty() && !async_check;
    if staged_sync {
        if let Some(error) = check_staged_add_decl(rt, a, opts, &mut aux, mutual)? {
            return Ok(error);
        }
    } else if mutual && let Some(report) = mutual_header_error(rt.elab(), &aux) {
        return super::kernel_exception::kernel_error(rt, Some(&report), "", opts);
    }
    // Earlier declarations' realizations are module constants in a file build, retaining their original proofs.
    let mut bindings = Vec::with_capacity(aux.len());
    for x in aux {
        let name = x.name;
        let owns_installation = older.is_none() || rt.elab().m.env_get(name).is_none();
        if let Some(parent) = older {
            let kind = x.const_kind(x.value);
            let needs_reservation = {
                let elab = rt.elab();
                elab.in_file && (elab.async_proof || elab.module_file && elab.m.st_ref().names.is_private(x.name))
            };
            let lean_reserved = if needs_reservation {
                let env = unsafe { ctor_get(*cell_val(a[3] as O), 0) };
                let name = super::syntax::lean_name(&mut rt.host, x.name);
                let f = super::fun(rt, "Lean.isReservedName");
                rt.call_borrowing(f, &[env as u64, name as u64])? != 0
            } else {
                false
            };
            let c = crate::env::Const { name: x.name, lparams: x.lparams, ty: x.ty, kind, unsafe_: x.unsafe_ };
            if let Err(e) = rt.elab().add_realized_const_with_reservation(parent, c, lean_reserved) {
                return super::boundary::meta_error(rt, &format!("{e:?}"));
            }
        } else {
            let kind = x.kind;
            rt.elab().queue_aux_decl(x);
            if !staged_sync {
                rt.elab().fork_on_add(kind, true);
            }
        }
        bindings.push((name, owns_installation));
    }
    bind_constants(rt, bindings.into_iter(), a[3] as O);
    Ok(lean_rt::prims::sys::io_ok(bx(0)) as u64)
}

// `Meta.realizeConst (forConst) (constName) (realize)` and the Meta and Core contexts and states: a memoized
// realization is replayed into the caller's environment, whichever branch made it; otherwise `realize` runs when the
// branch lacks the constant (missing, or taken back with the memo by a restore), in a fresh `Meta.Context` as stock's
// (the default configuration, whatever the caller's transparency, and an empty local context). Stock also gives it a
// fresh Core and Meta state, which a single engine context cannot stand beside; what it adds (through `addDecl`) is the
// same. As stock's, it names auxiliary declarations under the constant's name (`withDeclNameForAuxNaming`, the private
// name under this module for a private constant), and the caller's generator moves past a child (`wrapAsyncAsSnapshot`).
lean_rt::prim! {
    /// `realizeConst (forConst) (constName) (realize : MetaM Unit)` and the Meta and Core contexts and state
    /// references.
    fn realize_const[C: Core](rt: H<C>, for_const: Obj, const_name: Obj, realize: Obj, meta_context: Ref, meta_state: Ref,
        core_context: Ref, core_state: Ref, _w: Erased) -> Obj
    {
        let a = [for_const.borrow().raw() as u64, const_name.borrow().raw() as u64, 0, meta_context.raw() as u64,
            meta_state.raw() as u64, core_context.raw() as u64, core_state.raw() as u64, bx(0) as u64];
        owned(realize_const_in(rt, &a, realize))
    }
}

/// Put `value` (owned) in the reference cell `cell`, releasing what it held.
fn replace_cell(cell: O, value: O) {
    unsafe {
        let old = std::mem::replace(&mut *cell_val(cell), value);
        dec(old);
    }
}

/// `realizeConst` with the arguments `a` (borrowed) but `realize`.
fn realize_const_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], realize: Obj) -> R<u64> {
    super::layers::prepare_caller(rt, a[6] as O)?;
    let view = super::enter_caller(rt, a[6] as O);
    let r = realize_const_body(rt, a, realize);
    super::leave_caller(rt, view);
    r
}

fn realize_const_body<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], realize: Obj) -> R<u64> {
    let n = native_name(&mut rt.host, a[1] as O);
    // On the caller's branch already (Lean's `containsOnBranch`): nothing to realize or report.
    let core_env = unsafe { ctor_get(*cell_val(a[6] as O), 0) };
    if !rt.elab().realizes(n) && !hidden(rt, core_env, n) {
        return Ok(lean_rt::prims::sys::io_ok(bx(0)) as u64);
    }
    // The memoized realization, replayed into the caller's environment: its constants and records are the ones the
    // first request made, whichever branch asks.
    if let Some(made) = rt.elab().memoized_realization(n) {
        replayed_constants(rt, &made, a[6] as O);
        // What the realization logged, reported to this request as to the first.
        if let Some(task) = rt.host.realization_snapshots.get(&n).cloned() {
            let replay = rt.host.fns.realization_state[3];
            let state = a[6] as O;
            let s = State::retain(unsafe { *cell_val(state) });
            let replayed = rt.call_borrowing(replay, &[s.0 as u64, task.borrow().raw() as u64])? as O;
            replace_cell(state, replayed);
        }
        // An enclosing realization's constants include them.
        rt.elab().replayed.extend(made.iter().copied());
        return Ok(lean_rt::prims::sys::io_ok(bx(0)) as u64);
    }
    if !rt.elab().realizes(n) {
        return Ok(lean_rt::prims::sys::io_ok(bx(0)) as u64);
    }
    let for_const = native_name(&mut rt.host, a[0] as O);
    if let Err(error) = rt.elab().check_realization_owner(for_const) {
        return super::boundary::ex_error(rt, error);
    }
    let fresh = rt.find_str("Leap.freshMetaContext").expect("Leap.freshMetaContext");
    let meta_ctx = rt.call(fresh, &[bx(0) as u64])? as O;
    let older = !rt.elab().m.is_hidden(for_const);
    let again = rt.elab().m.find(n).is_some();
    let env0 = unsafe { ctor_get(*cell_val(a[6] as O), 0) };
    inc(env0);
    let caller_gen = unsafe { ctor_get(*cell_val(a[6] as O), 3) };
    inc(caller_gen);
    let prefix = {
        let e = rt.elab();
        if e.m.st_ref().names.is_private(n) { e.mk_private_name(n) } else { n }
    };
    let prefix = super::syntax::lean_name(&mut rt.host, prefix);
    // The realization logs in a state of its own, reported as a snapshot task of the caller's (`realizeAndReport`).
    let state = a[6] as O;
    let outer = State::retain(unsafe { *cell_val(state) });
    let [begin, end, snapshot, _] = rt.host.fns.realization_state;
    replace_cell(state, rt.call_borrowing(begin, &[outer.0 as u64])? as O);
    super::boundary::set_core_decl_ngen(rt, a[6] as O, mk(0, &[prefix, bx(1), bx(0)], 0))?;
    rt.host.realizing.push(older.then_some(for_const));
    let args = [meta_ctx, a[4] as O, a[5] as O, a[6] as O, a[7] as O];
    for &state_or_context in &args[1..4] {
        inc(state_or_context);
    }
    let start = rt.elab().realization_start();
    let layer = super::layers::enter(rt);
    rt.elab().realizing.push(for_const);
    let r = rt.apply(realize.into_raw(), &args);
    rt.elab().realizing.pop();
    let inner = unsafe { *cell_val(state) };
    let ended = rt.call_borrowing(end, &[outer.0 as u64, inner as u64, a[5], bx(0) as u64]);
    let r = match ended {
        Ok(s) => {
            replace_cell(state, s as O);
            rt.call_borrowing(snapshot, &[outer.0 as u64, s]).and_then(|task| {
                let task = State(task as O);
                if !is_scalar(task.0) {
                    let t = unsafe { Ref::from_raw(ctor_get(task.0, 0)) }.to_owned();
                    rt.host.realization_snapshots.insert(n, t);
                }
                r
            })
        }
        Err(e) => Err(e),
    };
    rt.host.realizing.pop();
    let realized = matches!(r, Ok(o) if unsafe { tag(o as O) } == 0);
    let advanced = super::boundary::set_core_decl_ngen(rt, a[6] as O, caller_gen).and_then(|()| advance_decl_ngen(rt, a[6] as O));
    rt.elab().note_realized(n);
    let result = (|| {
        advanced?;
        let r = r?;
        if unsafe { tag(r) } != 0 {
            return Ok(r as u64);
        }
        dec(r);
        if rt.elab().m.find(n).is_none() {
            let s = format!("Lean.Meta.realizeConst: {} was not added to the environment", rt.elab().m.st_ref().names.display(n));
            return super::boundary::meta_error(rt, &s);
        }
        // Command runners capture their extension changes together when the command returns.
        if super::file_build() && !rt.host.command && !again {
            let env1 = unsafe { ctor_get(*cell_val(a[6] as O), 0) };
            let changed = changed_extensions(rt, env0, env1)?;
            let taken: Vec<_> = changed.into_iter().filter(|(name, _, _)|
                matches!(name.as_str(), "Lean.Meta.congrKindsExt" | "Lean.Meta.funIndInfoExt" | "Lean.defeqAttr" | "Lean.backwardDefeqAttr")
            ).collect();
            if !taken.is_empty() {
                let records = super::new_records(rt, &State::retain(env0), env1, &taken)?;
                let pairs: Vec<(String, Obj<lean_rt::view::Array<Any>>)> = records.borrow().iter()
                    .map(|pair| (pair.fst().as_str().to_owned(), pair.snd().to_owned())).collect();
                drop(records);
                for (record, entries) in pairs {
                    let entries = super::frame::Owned(entries.into_raw());
                    let elab = rt.elab();
                    let record = crate::record::Record::from_json(&mut elab.m.st().names, &crate::json::J::parse(&record))
                        .map_err(|e| lean_rt::interp::Trap(format!("realization metadata: {e}")))?;
                    // An enclosing realization can include a nested realization's same map entry.
                    if !elab.effects.entries.contains(&record) && let Some(logged) = elab.take_lean_record(record, &entries) {
                        retain_record_entries(rt, &logged, entries)?;
                    }
                }
            }
        }
        Ok(lean_rt::prims::sys::io_ok(bx(0)) as u64)
    })();
    super::layers::leave_into(rt, layer, state);
    dec(env0);
    // The realization's constants and records, the metadata just taken among them, are its memo.
    if realized {
        rt.elab().memoize_realization(n, start);
        let e = rt.elab();
        let made = e.realized_by[&n].consts.clone();
        for &m in made.iter() { e.note_realization_owner(m, for_const); }
    }
    result
}

/// The generator of the Core state `state` (an `ST.Ref`, borrowed) moved past a child (`wrapAsync`'s `mkChild`).
fn advance_decl_ngen<C: Core>(rt: &mut Rt<H<C>>, state: O) -> R<()> {
    let g = unsafe { ctor_get(*cell_val(state), 3) };
    let (p, idx, parents) = unsafe { (ctor_get(g, 0), ctor_get(g, 1), ctor_get(g, 2)) };
    if !is_scalar(idx) {
        return trap("a declaration name generator's index beyond a small number");
    }
    inc(p);
    inc(parents);
    super::boundary::set_core_decl_ngen(rt, state, mk(0, &[p, bx(unbx(idx) + 1), parents], 0))
}

/// Attribute registration changes an IO reference. Retaining its value makes identity an exact key even
/// for the reference's copy-on-write maps; the sorted arrays depend only on that map and immutable globals.
fn registry_array<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], source_name: &str) -> R<u64> {
    let f = rt.current();
    let source = if let Some(cached) = rt.host.exts.registries.get(&f) {
        cached.source
    } else {
        let name = lean_rt::images::mk_name(source_name);
        let source = rt.find(name).expect("attribute registry reference");
        dec(name);
        source
    };
    let reference = rt.call(source, &[])? as O;
    let input = State::reference_value(reference);
    dec(reference);
    if let Some(cached) = rt.host.exts.registries.get(&f)
        && cached.input == input.0
    {
        let output = cached.output;
        inc(output);
        return Ok(lean_rt::prims::sys::io_ok(output) as u64);
    }
    let result = rt.call_ir(f, a)? as O;
    if unsafe { tag(result) } == 0 {
        let output = unsafe { ctor_get(result, 0) };
        inc(output);
        if let Some(old) = rt.host.exts.registries.insert(f, RegistryArray { source, input: input.into_object(), output }) {
            dec(old.input);
            dec(old.output);
        }
    }
    Ok(result as u64)
}

lean_rt::prim! {
    fn simp_sets[C: Core](rt: H<C>, _w: Erased) -> Obj {
        owned(registry_array(rt, &[bx(0) as u64], "Lean.Meta.simpExtensionMapRef"))
    }
}

lean_rt::prim! {
    fn grind_extensions[C: Core](rt: H<C>, _w: Erased) -> Obj {
        owned(registry_array(rt, &[bx(0) as u64], "Lean.Meta.Grind.extensionMapRef"))
    }
}

lean_rt::prim! {
    /// `importModules (imports) (opts) (trustLevel) (plugins) (leakEnv) (loadExts) (level) (arts)` in a running program:
    /// the environment of `imports` among the build's modules, a context of its own ([`realize::import_root_environment`]).
    /// There are no `.olean` files to load: plugins and import artifacts are refused, and no region is mapped, so
    /// `Environment.freeRegions` frees none.
    fn import_modules[C: Core](rt: H<C>, imports: Obj, opts: Obj, trust_level: u32, plugins: Obj, _leak_env: u8,
        load_exts: u8, level: u8, arts: Obj, _w: Erased) -> Obj<lean_rt::view::IoResult<Any>> {
        let (imports, opts, plugins, arts) = (imports.borrow().raw(), opts.borrow().raw(), plugins.borrow().raw(), arts.borrow().raw());
        import_modules_in(rt, imports, opts, trust_level, plugins, load_exts != 0, level, arts)
    }
}

lean_rt::prim! {
    /// `mkEmptyEnvironment (trustLevel)` in a running program: the engine's environment of no imports, a context of its
    /// own as `importModules`' (Duper's `main` builds its problem's environment from it). Lean's would hold Lean's own
    /// constant map and extension states, which the engine does not take.
    fn mk_empty_environment[C: Core](rt: H<C>, trust_level: u32, _w: Erased) -> Obj<lean_rt::view::IoResult<Any>> {
        if rt.initializing > 0 {
            return Ok(Obj::<lean_rt::view::IoResult<Any>>::error(unsafe { Obj::from_raw(user_error("environment objects cannot be created during initialization")) }));
        }
        let opts = rt.call(rt.host.fns.options_empty, &[])? as O;
        let result = import_root_of(rt, (Vec::new(), OLeanLevel::Private, trust_level, false), opts);
        dec(opts);
        match result? {
            Ok(env) => Ok(Obj::<lean_rt::view::IoResult<Any>>::ok(unsafe { Obj::from_raw(env) })),
            Err(e) => Ok(Obj::<lean_rt::view::IoResult<Any>>::error(unsafe { Obj::from_raw(e) })),
        }
    }
}

lean_rt::prim! {
    /// `IO.processCommandsIncrementally (inputCtx) (parserState) (commandState) (old?)`, the frontend run under
    /// `IO.processCommands` (Lake's `lakefile.lean` elaboration, Lean code's own frontend): an independent run whose
    /// name generator starts again, so its metavariable names are its own (`state::isolated`), not those of the
    /// caller or of earlier runs.
    fn process_commands_incrementally[C: Core](rt: H<C>, input: Obj, parser_state: Obj, command_state: Obj, old: Obj,
        w: Erased) -> Obj<lean_rt::view::IoResult<Any>> {
        super::state::isolated(rt, |rt| rt.fallback_fn((input, parser_state, command_state, old, w)))
    }
}

#[allow(clippy::too_many_arguments)]
fn import_modules_in<C: Core>(rt: &mut Rt<H<C>>, imports: O, opts: O, trust_level: u32, plugins: O, load_exts: bool, level: u8,
    arts: O) -> R<Obj<lean_rt::view::IoResult<Any>>> {
    let fail = |message: String| Ok(Obj::<lean_rt::view::IoResult<Any>>::error(unsafe { Obj::from_raw(user_error(&message)) }));
    if unsafe { array_size(plugins) } != 0 {
        return fail("importModules: leap loads no plugins".into());
    }
    if !is_scalar(arts) {
        return fail("importModules: leap reads no import artifacts".into());
    }
    let level = match level {
        0 => OLeanLevel::Exported,
        1 => OLeanLevel::Server,
        2 => OLeanLevel::Private,
        _ => return trap("importModules: an import level that is not an `OLeanLevel`"),
    };
    let mut list = Vec::new();
    for i in 0..unsafe { array_size(imports) } {
        let import = unsafe { array_get(imports, i) };
        let module = unsafe { ctor_get(import, 0) };
        if is_scalar(module) {
            return fail("import failed, trying to import module with anonymous name".into());
        }
        let (all, exported, meta) = unsafe { (*ctor_scalar(import, 1, 0) != 0, *ctor_scalar(import, 1, 1) != 0, *ctor_scalar(import, 1, 2) != 0) };
        list.push((native_name(&mut rt.host, module), exported, all, meta));
    }
    // As Lean's `withImporting` runs the import: with the importing flag set, and the initializers' permission
    // (`enableInitializersExecution`) used up, whatever the import's outcome.
    let refs = [super::fun(rt, "_private.Lean.ImportingFlag.0.Lean.importingRef"),
        super::fun(rt, "_private.Lean.ImportingFlag.0.Lean.runInitializersRef")]
        .map(|f| rt.call(f, &[]).map(|r| unsafe { Obj::<Any>::from_raw(r as O) }));
    let [importing, run_initializers] = refs;
    let (importing, run_initializers) = (importing?, run_initializers?);
    let enabled = unsafe {
        let v = read_ref(run_initializers.borrow().raw(), false);
        let enabled = unbx(v) != 0;
        dec(v);
        enabled
    };
    if load_exts && !enabled {
        return fail("`enableInitializersExecution` must be run before calling `importModules (loadExts := true)`".into());
    }
    // `IO.Ref.set`: a shared reference's value is taken, then the new one put.
    let set = |rt: &mut Rt<H<C>>, r: &Obj<Any>, v: bool| {
        unsafe { dec(read_ref(r.borrow().raw(), true)); }
        lean_rt::prims::sys::ref_set(rt, r.borrow().raw(), bx(v as usize))
    };
    set(rt, &importing, true)?;
    let result = import_root_of(rt, (list, level, trust_level, load_exts), opts);
    set(rt, &importing, false)?;
    set(rt, &run_initializers, false)?;
    match result? {
        Ok(env) => Ok(Obj::<lean_rt::view::IoResult<Any>>::ok(unsafe { Obj::from_raw(env) })),
        Err(e) => Ok(Obj::<lean_rt::view::IoResult<Any>>::error(unsafe { Obj::from_raw(e) })),
    }
}

/// `IO.userError message`, owned.
fn user_error(message: &str) -> O {
    unsafe {
        let e = alloc_ctor(18, 1, 0);
        ctor_set(e, 0, mk_string(message));
        e
    }
}

/// The environment of import root `key` (`import_modules`): its context's again, or a new root's; an import Lean
/// reports as an error, as its `IO.Error`, owned.
fn import_root_of<C: Core>(rt: &mut Rt<H<C>>, key: realize::ImportKey, opts: O) -> R<Result<O, O>> {
    let env = match realize::reused_import_root(rt, &key, opts)? {
        Some(env) => env,
        None => {
            rt.host.exts.import_roots += 1;
            let root_name = lean_rt::images::mk_name(&format!("_leap_import_root_{}", rt.host.exts.import_roots));
            let root = native_name(&mut rt.host, root_name);
            dec(root_name);
            let import_root = match rt.elab().m.import_root(root, &key.0, key.1 != OLeanLevel::Private, key.1 == OLeanLevel::Server) {
                Ok(r) => r,
                Err(crate::core::ImportRootError::Unknown(m)) => {
                    let m = rt.elab().m.st_ref().names.display(m);
                    return Ok(Err(user_error(&format!("unknown module '{m}': not among the build's modules"))));
                }
                Err(crate::core::ImportRootError::Current(m)) => {
                    let m = rt.elab().m.st_ref().names.display(m);
                    return Ok(Err(user_error(&format!("importModules: the imports reach {m}, the module the program is"))));
                }
                Err(crate::core::ImportRootError::NotLoaded(m)) => {
                    let m = rt.elab().m.st_ref().names.display(m);
                    return Ok(Err(user_error(&format!("importModules: {m} is not loaded in this process, which imports only its own modules' dependencies"))));
                }
            };
            let names = |rt: &mut Rt<H<C>>, v: &[(Name, bool)]| -> Vec<(String, bool)> {
                v.iter().map(|&(n, private)| (rt.elab().m.st_ref().names.display(n), private)).collect()
            };
            let (view, order) = (names(rt, &import_root.view), names(rt, &import_root.order));
            // A module of the dependencies is imported from its image: one this process did not load (a build loads
            // those its modules import) has no entries here.
            module_indices(rt);
            let root_text = rt.elab().m.st_ref().names.display(root);
            if let Some((m, _)) = view.iter().find(|(m, _)| *m != root_text && !rt.host.exts.module_indices.contains_key(m) && !super::is_build_module(m)) {
                return Ok(Err(user_error(&format!("importModules: {m} is not loaded in this process, which imports only its own modules' dependencies"))));
            }
            match realize::import_root_environment(rt, root, import_root.environment, &view, &order, key, opts)? {
                Ok(env) => env,
                Err(e) => return Ok(Err(e)),
            }
        }
    };
    Ok(Ok(env))
}

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    compiler::register(rt);
    let ps: &[(&str, Typed<H<C>>)] = &[
        ("Leap.simpSets", simp_sets::<C>()),
        ("Leap.grindExtensions", grind_extensions::<C>()),
        ("Lean.Environment.find?", find::<C>()),
        ("Lean.Kernel.Environment.find?", kernel_find::<C>()),
        ("Lean.importModules", import_modules::<C>()),
        ("Lean.mkEmptyEnvironment", mk_empty_environment::<C>()),
        ("Lean.Elab.IO.processCommandsIncrementally", process_commands_incrementally::<C>()),
        ("Lean.Environment.contains", contains::<C>()),
        ("Lean.Environment.findConstVal?", find_const_val::<C>()),
        ("Lean.Environment.findTask", find_task::<C>()),
        ("Lean.Environment.findAsync?", find_async::<C>()),
        ("Lean.getOriginalConstKind?", original_kind::<C>()),
        ("Lean.Environment.isImportedConst", is_imported_const::<C>()),
        ("Lean.Environment.containsOnBranch", is_imported::<C>()),
        ("Lean.Environment.getModuleIdxFor?", module_idx::<C>()),
        ("Lean.Environment.getModuleIdx?", module_idx_of_name::<C>()),
        ("Lean.Kernel.isDiagnosticsEnabled", kernel_diag::<C>()),
        ("Lean.Environment.areRealizationsEnabledForConst", realize::enabled::<C>()),
        ("Lean.Environment.enableRealizationsForConst", realize::enable::<C>()),
        ("Lean.Environment.replayConsts", replay_consts::<C>()),
        ("Lean.addDecl", add_decl::<C>()),
        ("Lean.Meta.realizeConst", realize_const::<C>()),
        ("_private.Lean.Environment.0.Lean.EnvExtension.getStateImpl", get_state_impl::<C>()),
        ("_private.Lean.Environment.0.Lean.EnvExtension.getStateUnsafe", get_state_unsafe::<C>()),
        ("_private.Lean.Environment.0.Lean.EnvExtension.getStateUnsafe._redArg", get_state_unsafe_red_arg::<C>()),
        ("_private.Lean.Elab.App.0.Lean.Elab.Term.reverseFieldLookup", reverse_field_lookup::<C>()),
        ("Leap.throwDottedNoExpectedType", throw_dotted_no_expected_type::<C>()),
        ("Lean.PersistentEnvExtension.getState._redArg", persistent_state::<C>()),
        ("Lean.SimplePersistentEnvExtension.getState._redArg", simple_state::<C>()),
        ("Lean.MapDeclarationExtension.find?._redArg", map_declaration_find::<C>()),
        ("Lean.MapDeclarationExtension.contains._redArg", map_declaration_contains::<C>()),
        ("Lean.TagDeclarationExtension.isTagged", tag_declaration_contains::<C>()),
        ("Lean.TagAttribute.hasTag", attribute_has_tag::<C>()),
        ("_private.Lean.Environment.0.Lean.EnvExtension.modifyStateImpl", modify_state_impl::<C>()),
        ("_private.Lean.Environment.0.Lean.EnvExtension.setStateImpl", set_state_impl::<C>()),
    ];
    for &(n, f) in ps {
        rt.over_typed(n, f);
    }
    rt.over_sig(realize::isolated::<C>());
    // Their bodies serve each arity they are called at.
    rt.over("Std.DHashMap.Internal.Raw₀.contains", realize::modules_contains, Own::Borrow);
    rt.over("Lean.compileDecls", compile_decls, Own::Borrow);
    rt.over("_private.Lean.Environment.0.Lean.Kernel.Environment.add", kernel_env_add, Own::Borrow);
    for n in ["Lean.ParametricAttribute.getParamFromExt?", "Lean.ParametricAttribute.getParamFromExt?._redArg"] {
        rt.over(n, parametric_attribute_get, Own::Borrow);
    }
    let specialized: &[(&str, Prim<H<C>>)] =
        &[("Std.DHashMap.Internal.Raw₀.contains._at_.Lean.Environment.realizeValue", realize::modules_contains), ("Lean.Environment.realizeValue", realize::value), ("Lean.SMap.find?", smap_find), ("Lean.SMap.find?'", smap_find), ("Lean.SMap.contains", smap_contains)];
    for (n, f) in specialized {
        rt.over_specialized(n, *f, Own::Borrow);
    }
    for n in ["Lean.SMap.insert", "Lean.SMap.insert'"] {
        rt.over_specialized(n, smap_insert, Own::Decl);
    }
    maps::register(rt);
}

#[cfg(test)]
#[path = "env_tests.rs"]
mod tests;

#[cfg(test)]
mod import_tests {
    use super::*;

    #[test]
    fn find_memo_answers_only_under_the_stamp_of_its_entry() {
        let mut st = crate::env::Store::empty();
        let x = st.names.of("A.x");
        let mut m = crate::meta::Meta::new(st, crate::env::Env::new(Vec::new()), crate::info::Info::default());
        let mut memo = FindMemo::default();
        let bindings = Bindings::default();
        let (name, value) = (mk(0, &[], 0), mk(0, &[], 0));
        let stamp = |memo: &mut FindMemo, m: &crate::meta::Meta, b: &Bindings| {
            let (found, revision) = m.find_revision();
            if memo.stamped(found, revision, b) { memo.generation } else { memo.restamp(found.clone(), revision, b.clone()) }
        };
        let g = stamp(&mut memo, &m, &bindings);
        memo.insert(name, &bindings, false, g, value);
        assert_eq!(stamp(&mut memo, &m, &bindings), g);
        let i = memo.get(name, &bindings, false, g).expect("the entry");
        assert_eq!(memo.slots[i].value, value);
        // A form made for the entry goes with it.
        inc(value);
        memo.slots[i].forms[Form::Info as usize] = some(value);
        assert_eq!(memo.get(name, &bindings, true, g), None);
        // A constants map with other bindings.
        let mut bound = bindings.clone();
        bound.insert(x.0, Binding::new(x, 1, None));
        assert_eq!(memo.get(name, &bound, false, g), None);
        // Other bindings in force, and back to the entry's: the entry stays stale.
        let g1 = stamp(&mut memo, &m, &bound);
        let g2 = stamp(&mut memo, &m, &bindings);
        assert!(g < g1 && g1 < g2);
        assert_eq!(memo.get(name, &bindings, false, g2), None);
        // Another engine state.
        memo.insert(name, &bindings, false, g2, value);
        m.set_hidden_names(&[x]);
        let g3 = stamp(&mut memo, &m, &bindings);
        assert!(g3 > g2);
        assert_eq!(memo.get(name, &bindings, false, g3), None);
        // A new declaration's record of found constants.
        memo.insert(name, &bindings, false, g3, value);
        m.reset();
        assert!(stamp(&mut memo, &m, &bindings) > g3);
        memo.clear();
        for o in [name, value] { dec(o); }
    }

    #[test]
    fn epoch_cache_eviction_keeps_borrowed_maps_until_their_environment_dies() {
        let mut exts = Exts::default();
        let version = exts.push_version(Default::default(), 0);
        let map = mk(0, &[version], 0);
        let payload = Constants { bindings: Default::default(), epoch_scope: 7, extra: None, materialized: std::cell::Cell::new((0, map)), imported: std::cell::Cell::new(std::ptr::null_mut()), async_consts: std::array::from_fn(|_| std::cell::Cell::new((0, std::ptr::null_mut()))), retired: exts.retired_objects.clone(), live: exts.live_epochs.clone(), _scope: None };
        *exts.live_epochs.borrow_mut().entry(realize::epoch(7)).or_insert(0) += 1;
        let consts = unsafe { alloc_external_owned(K_CONSTS, Box::into_raw(Box::new(payload)) as usize, drop_constants) };
        let saved = State(mk(0, &[consts], 0));
        exts.envs.insert(0, saved.clone());
        exts.module_constant_map = Some((0, 7, 0, State::retain(map)));
        exts.envs.clear();
        exts.module_constant_map = None;
        assert!(exts.retired_objects.borrow().is_empty());
        assert_eq!(constants_data(consts), 7);
        // Lean's own constant map, of an environment Lean code made.
        let lean_map = mk(0, &[bx(0), bx(0)], 0);
        assert_eq!(constants_data(lean_map), 0);
        dec(lean_map);
        assert_eq!(unsafe { ctor_get(saved.0, 0) }, consts);
        assert_eq!(constants_ref(consts).materialized.get().1, map);
        drop(saved);
        assert!(exts.live_epochs.borrow().is_empty());
        assert_eq!(exts.retired_objects.borrow().as_slice(), &[map]);
        assert!(exts.free_versions.is_empty());
        exts.end_declaration();
        assert!(exts.retired_objects.borrow().is_empty());
        assert_eq!(exts.free_versions, [1]);
    }

    #[test]
    fn extension_entry_index_preserves_first_match_and_absence() {
        let make = |n, value| mk(0, &[lean_rt::images::mk_name(n), bx(value)], 0);
        let entries = lean_rt::prims::array::mk_array(&[make("A", 1), make("B", 2), make("A", 3)]);
        let root = mk(0, &[bx(0), bx(0), bx(0), bx(0), entries], 0);
        let index = Images::index_entries(entries);
        for name in ["A", "B", "missing"] {
            assert_eq!(index.get(name).copied(), lean_rt::images::Images::entries(root, name));
        }
        dec(root);
    }

    pub(super) fn same(a: O, b: O) -> bool {
        let mut todo = vec![(a, b)];
        while let Some((a, b)) = todo.pop() {
            if a == b { continue; }
            if is_scalar(a) || is_scalar(b) { return false; }
            unsafe {
                if tag(a) != tag(b) { return false; }
                match tag(a) {
                    0..=MAX_CTOR_TAG => {
                        let n = ctor_num_objs(a);
                        if n != ctor_num_objs(b) || (*a).cs_sz != (*b).cs_sz { return false; }
                        let len = (*a).cs_sz as usize - 8 - 8 * n;
                        if std::slice::from_raw_parts(ctor_scalar(a, n, 0), len) != std::slice::from_raw_parts(ctor_scalar(b, n, 0), len) { return false; }
                        for i in 0..n { todo.push((ctor_get(a, i), ctor_get(b, i))); }
                    }
                    ARRAY => {
                        if array_size(a) != array_size(b) { return false; }
                        for i in 0..array_size(a) { todo.push((array_get(a, i), array_get(b, i))); }
                    }
                    STRING => if str_ref(a) != str_ref(b) { return false; },
                    MPZ => if mpz_value(a) != mpz_value(b) { return false; },
                    t => panic!("unexpected extension data tag {t}"),
                }
            }
        }
        true
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn declaration_extension_queries_match_lean_on_imported_and_local_names() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut e = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut e);
            let rt = &mut layer.rt;
            let env_root = environment(rt, Name::ANON).unwrap();
            let env = env_root.0;
            let lt = rt.find(lean_rt::images::mk_name("Lean.Name.quickLt")).unwrap();
            rt.fns[lt as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[lt as usize].host = false;
            for (ext_name, pair) in [("Lean.projectionFnInfoExt", true), ("Lean.noConfusionExt", true), ("Lean.auxRecExt", false), ("Lean.protectedExt", false)] {
                let ext_f = rt.find(lean_rt::images::mk_name(ext_name)).expect("declaration extension");
                let ext = rt.call(ext_f, &[]).unwrap() as O;
                let queries: &[(&str, Typed<MetaHost<Native>>, bool)] = if pair { &[
                    ("Lean.MapDeclarationExtension.find?._redArg", map_declaration_find::<Native>(), false),
                    ("Lean.MapDeclarationExtension.contains._redArg", map_declaration_contains::<Native>(), true),
                ] } else { &[("Lean.TagDeclarationExtension.isTagged", tag_declaration_contains::<Native>(), true)] };
                for &(query, native, boolean) in queries {
                    let f = rt.find(lean_rt::images::mk_name(query)).unwrap();
                    for name in ["Prod.fst", "Prod.snd", "Lean.Environment.base", "Nat.noConfusion", "Nat.casesOn", "Nat.add", "Nat.rec", "DeclarationExtensionTest.absent"] {
                        let name = lean_rt::images::mk_name(name);
                        for level in 0..3 {
                            let args = if !pair { vec![ext as u64, env as u64, name as u64, bx(0) as u64] }
                                else if boolean { vec![bx(0) as u64, ext as u64, env as u64, name as u64] }
                                else { vec![bx(0) as u64, ext as u64, env as u64, name as u64, bx(0) as u64, level] };
                            assert_eq!(rt.arity(f), Some(args.len()));
                            rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                            rt.fns[f as usize].host = false;
                            let expected = rt.call_borrowing(f, &args).unwrap();
                            rt.fns[f as usize].kind = lean_rt::interp::Kind::Prim(native.imp, Own::Typed(native.sig));
                            rt.fns[f as usize].host = true;
                            let actual = rt.call_borrowing(f, &args).unwrap();
                            if boolean { assert_eq!(actual, expected, "{ext_name} {query}"); }
                            else {
                                assert!(same(actual as O, expected as O), "{ext_name} {query}");
                                dec(actual as O); dec(expected as O);
                            }
                        }
                        dec(name);
                    }
                }
                dec(ext);
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn constant_cache_preserves_visibility_and_replaced_declarations() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut e = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let name = e.m.st.names.of("CacheTest.identity");
            let prop = e.m.st.prop();
            let var = e.m.st.bvar(0);
            let ty = e.m.st.pi(Name::ANON, crate::expr::BI::Default, prop, prop);
            let value = e.m.st.lam(Name::ANON, crate::expr::BI::Default, prop, var);
            e.m.add_const(crate::env::Const { name, lparams: vec![], ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: crate::env::Block::Alone, partial: false }, unsafe_: false }, crate::modules::Exported::AsIs);
            let original = e.m.env.get(&e.m.st, name).unwrap().clone();
            layer.rt.host.set_test_elab(&mut e);
            let rt = &mut layer.rt;
            let full = constant_info(&mut rt.host, name).unwrap();
            assert_eq!(unsafe { tag(full) }, 1);
            let env = environment(rt, Name::ANON).unwrap();
            let query = lean_name(&mut rt.host, name);
            assert_eq!(environment_contains(rt, env.0, query, false).unwrap(), 1);
            assert_eq!(environment_contains(rt, env.0, query, false).unwrap(), 1);
            e.async_realized.insert(name);
            assert_eq!(environment_contains(rt, env.0, query, true).unwrap(), 0);
            assert_eq!(environment_contains(rt, env.0, query, false).unwrap(), 1);
            e.branch_realized.insert(name);
            assert_eq!(environment_contains(rt, env.0, query, true).unwrap(), 1);
            e.async_realized.clear();
            e.branch_realized.clear();
            e.m.aux.push(crate::env::Const { kind: Kind::Axiom, ..original }, crate::modules::Exported::AsIs);
            let axiom = constant_info(&mut rt.host, name).unwrap();
            assert_eq!(unsafe { tag(axiom) }, 0);
            e.m.aux.clear();
            rt.host.hs.end_declaration();
            enter_module(rt, &[], &[], |_| true);
            assert_eq!(constant_info(&mut rt.host, name), Some(full));
            e.m.set_hidden_names(&[name]);
            assert!(constant_info(&mut rt.host, name).is_none());
            e.m.set_hidden_names(&[]);
            e.m.env.forget(name);
            e.m.add_const(crate::env::Const { name, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false }, crate::modules::Exported::AsIs);
            let replacement = constant_info(&mut rt.host, name).unwrap();
            assert_eq!(unsafe { tag(replacement) }, 0);
            let replacement_ty = unsafe { ctor_get(ctor_get(ctor_get(replacement, 0), 0), 2) };
            assert_eq!(super::super::handles::to_expr(&mut rt.host, unsafe { Ref::from_raw(replacement_ty) }).unwrap(), e.m.st.persist(prop).unwrap());
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn scoped_import_prefixes_equal_lean_import_callback() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut e = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut e);
            let rt = &mut layer.rt;
            let r = rt.call(rt.host.fns.pexts_ref, &[]).unwrap() as O;
            let registered = unsafe { *cell_val(r) };
            for extension in [".Lean.Meta.Grind.symbolPrioExt", "reducibilityExtra"] {
                let p = (0..unsafe { array_size(registered) }).map(|k| unsafe { array_get(registered, k) })
                    .find(|&p| lean_rt::name::name_string(unsafe { ctor_get(p, 1) }).ends_with(extension)).expect("test extension");
                let i = ext_idx(unsafe { ctor_get(p, 0) });
                let descr = scoped_descr(rt, i).unwrap().expect("scoped descriptor");
                let env_root = environment(rt, Name::ANON).unwrap();
                let env = env_root.0;
                let opts = rt.call(rt.host.fns.options_empty, &[]).unwrap() as O;
                inc(env);
                let ctx = mk(0, &[env, opts], 0);
                let symbol = lean_rt::images::mk_name("ImportTest.symbol");
                let ns = lean_rt::images::mk_name("ImportTest.scoped");
                let a = lean_rt::prims::array::mk_array(&[
                    mk(0, &[mk(0, &[symbol, bx(0)], 0)], 0),
                    mk(1, &[ns, mk(0, &[symbol, bx(2)], 0)], 0),
                ]);
                let b = lean_rt::prims::array::mk_array(&[mk(0, &[mk(0, &[symbol, bx(1)], 0)], 0)]);
                inc(a);
                inc(b);
                let entries = lean_rt::prims::array::mk_array(&[a, b]);
                let first = rt.host.exts.imports.extend(0, ImportSource::Image(0, false));
                let second = rt.host.exts.imports.extend(first, ImportSource::Image(1, false));
                let alternate = rt.host.exts.imports.extend(0, ImportSource::Image(0, true));
                let gap = rt.host.exts.imports.extend(alternate, ImportSource::Image(2, false));
                let after_gap = rt.host.exts.imports.extend(gap, ImportSource::Image(1, true));
                let reverse = rt.host.exts.imports.extend(0, ImportSource::Image(1, false));
                let reverse = rt.host.exts.imports.extend(reverse, ImportSource::Image(0, false));
                inc(a);
                inc(b);
                let dependency_entries = lean_rt::prims::array::mk_array(&[a, b, lean_rt::prims::array::mk_array(&[])]);
                let mut first_state = None;
                for (target, arrays) in [(first, vec![a]), (second, vec![a, b]), (alternate, vec![a]),
                    (after_gap, vec![a, b]), (reverse, vec![b, a])] {
                    for &es in &arrays { inc(es); }
                    let expected_entries = lean_rt::prims::array::mk_array(&arrays);
                    rt.host.exts.dependency_layer = target;
                    let got = scoped_state(rt, p, descr, ctx, target, |_, m, _| Ok(unsafe { array_get(dependency_entries, m) })).unwrap();
                    if target == first { first_state = Some(got); }
                    if target == alternate { assert_eq!(Some(got), first_state); }
                    let add = unsafe { ctor_get(p, 2) };
                    for o in [add, expected_entries, ctx] { inc(o); }
                    let out = rt.apply(add, &[expected_entries, ctx, bx(0)]).unwrap();
                    let expected = est_value(rt, out, "reference import").unwrap();
                    assert!(same(got, expected));
                    dec(expected_entries);
                    dec(got);
                    dec(expected);
                }
                assert_eq!(rt.host.exts.scoped_imports[&i].states.len(), 4);
                assert_eq!(rt.host.exts.scoped_imports[&i].finalized.len(), 3);
                let mut prefixes = vec![0];
                for k in 0..128 {
                    let next = rt.host.exts.imports.extend(*prefixes.last().unwrap(), ImportSource::Image(k % 2, false));
                    prefixes.push(next);
                }
                let branch = rt.host.exts.imports.extend(prefixes[99], ImportSource::Image(0, true));
                for (target, count, extra) in [(prefixes[128], 128, false), (prefixes[103], 103, false), (branch, 99, true)] {
                    let mut arrays: Vec<_> = (0..count).map(|k| if k % 2 == 0 { a } else { b }).collect();
                    if extra { arrays.push(a); }
                    for &es in &arrays { inc(es); }
                    let expected_entries = lean_rt::prims::array::mk_array(&arrays);
                    let got = scoped_state(rt, p, descr, ctx, target, |_, m, _| Ok(unsafe { array_get(dependency_entries, m) })).unwrap();
                    let add = unsafe { ctor_get(p, 2) };
                    for o in [add, ctx] { inc(o); }
                    let out = rt.apply(add, &[expected_entries, ctx, bx(0)]).unwrap();
                    let expected = est_value(rt, out, "reference long import").unwrap();
                    assert!(same(got, expected));
                    dec(got);
                    dec(expected);
                }
                assert!(rt.host.exts.scoped_imports[&i].states.len() < 12);
                let extension = lean_rt::name::name_string(unsafe { ctor_get(p, 1) });
                let ext_id = rt.host.exts.ext_names.intern(&extension);
                let module = rt.host.exts.intern_module("ImportTest.project");
                rt.host.exts.module_entries.insert(module,
                    [Box::from([(ext_id, b)]), Box::from([]), Box::from([])]);
                let project = rt.host.exts.imports.extend(second, ImportSource::Entries(module, false));
                let got = scoped_state(rt, p, descr, ctx, project, |_, m, _| Ok(unsafe { array_get(dependency_entries, m) })).unwrap();
                let dependency = rt.host.exts.dependency_states[&(second, i)];
                for o in [a, b, b] { inc(o); }
                let expected_entries = lean_rt::prims::array::mk_array(&[a, b, b]);
                let add = unsafe { ctor_get(p, 2) };
                for o in [add, ctx] { inc(o); }
                let out = rt.apply(add, &[expected_entries, ctx, bx(0)]).unwrap();
                let expected = est_value(rt, out, "reference project import").unwrap();
                rt.host.exts.forget_project_imports();
                assert_eq!(rt.host.exts.dependency_states[&(second, i)], dependency);
                assert!(!rt.host.exts.dependency_states.contains_key(&(project, i)));
                assert!(same(got, expected));
                let rebuilt = scoped_state(rt, p, descr, ctx, project, |_, m, _| Ok(unsafe { array_get(dependency_entries, m) })).unwrap();
                assert!(same(rebuilt, expected));
                for o in [got, rebuilt, expected] { dec(o); }
                dec(dependency_entries);
                dec(entries);
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn sorted_extension_registries_follow_reference_updates() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            for (name, source) in [("Leap.simpSets", "Lean.Meta.simpExtensionMapRef"), ("Leap.grindExtensions", "Lean.Meta.Grind.extensionMapRef")] {
                let f = rt.find(lean_rt::images::mk_name(name)).unwrap();
                let source = rt.find(lean_rt::images::mk_name(source)).unwrap();
                let reference = rt.call(source, &[]).unwrap() as O;
                unsafe {
                    let original = *cell_val(reference);
                    inc(original);
                    for phase in 0..3 {
                        if phase == 1 {
                            // A registry with no registered attributes, retaining its bucket count.
                            let empty = copy_ctor(original);
                            dec(ctor_get(empty, 0));
                            ctor_set(empty, 0, bx(0));
                            let buckets = ctor_get(empty, 1);
                            let n = array_size(buckets);
                            dec(buckets);
                            ctor_set(empty, 1, lean_rt::prims::array::mk_array(&vec![bx(0); n]));
                            dec(*cell_val(reference));
                            *cell_val(reference) = empty;
                        } else if phase == 2 {
                            dec(*cell_val(reference));
                            *cell_val(reference) = original;
                        }
                        let expected = rt.call_ir(f, &[bx(0) as u64]).unwrap() as O;
                        let expected = est_value(rt, expected, "sorted registry").unwrap();
                        for _ in 0..2 {
                            let actual = rt.call(f, &[bx(0) as u64]).unwrap() as O;
                            let actual = est_value(rt, actual, "cached sorted registry").unwrap();
                            assert_eq!(array_size(expected), array_size(actual));
                            for j in 0..array_size(expected) {
                                let (a, b) = (array_get(expected, j), array_get(actual, j));
                                assert!(lean_rt::name::name_eq(Ref::from_raw(ctor_get(a, 0)), Ref::from_raw(ctor_get(b, 0))));
                                assert_eq!(ctor_get(a, 1), ctor_get(b, 1));
                            }
                            assert_eq!(rt.host.exts.registries[&f].input, *cell_val(reference));
                            // A consumer may mutate its returned array without changing the cached one.
                            let actual = lean_rt::containers::exclusive_array(actual, 0);
                            for j in 0..array_size(actual) { dec(array_get(actual, j)); }
                            set_array_size(actual, 0);
                            dec(actual);
                        }
                        dec(expected);
                    }
                }
                dec(reference);
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    fn ir_owners_single_multi_and_lane_layering() {
        let mut owners = IrOwners::default();
        let k_a = ir_name_key_str("Foo.a");
        let k_b = ir_name_key_str("Foo.b");
        let k_c = ir_name_key_str("Foo.c");
        owners.insert("Foo.a", ModuleId(1));
        owners.insert("Foo.a", ModuleId(1)); // idempotent
        owners.insert("Foo.b", ModuleId(2));
        owners.insert("Foo.b", ModuleId(3));
        assert_eq!(owners.get(k_a).unwrap().as_slice(), &[ModuleId(1)]);
        assert_eq!(owners.get(k_b).unwrap().as_slice(), &[ModuleId(2), ModuleId(3)]);

        // Remove module 2 before fork.
        owners.remove_module(ModuleId(2));
        assert_eq!(owners.get(k_b).unwrap().as_slice(), &[ModuleId(3)]);
        owners.insert("Foo.b", ModuleId(4));
        assert_eq!(owners.get(k_b).unwrap().as_slice(), &[ModuleId(3), ModuleId(4)]);

        // Freeze for a forked lane: zygote maps become read-only and lane inserts shadow without mutating zygote.
        owners.layer_for_lane();
        assert_eq!(owners.zygote.len(), 2);
        assert!(owners.own.is_empty());
        assert_eq!(owners.get(k_a).unwrap().as_slice(), &[ModuleId(1)]);
        assert_eq!(owners.get(k_b).unwrap().as_slice(), &[ModuleId(3), ModuleId(4)]);

        owners.insert("Foo.a", ModuleId(5));
        owners.insert("Foo.b", ModuleId(6));
        owners.insert("Foo.c", ModuleId(7));
        assert_eq!(owners.get(k_a).unwrap().as_slice(), &[ModuleId(1), ModuleId(5)]);
        assert_eq!(owners.get(k_b).unwrap().as_slice(), &[ModuleId(3), ModuleId(4), ModuleId(6)]);
        assert_eq!(owners.get(k_c).unwrap().as_slice(), &[ModuleId(7)]);
        // Zygote layer stayed completely untouched.
        assert_eq!(owners.zygote.len(), 2);
        assert_eq!(owners.zygote_multi.len(), 1);
        assert_eq!(owners.zygote_multi[0], vec![ModuleId(3), ModuleId(4)]);
    }

    #[test]
    fn exts_import_cache_lane_layering() {
        let mut exts = Exts::default();
        let dep1 = exts.imports.extend(0, ImportSource::Image(0, false));
        let dep2 = exts.imports.extend(dep1, ImportSource::Image(1, false));
        let proj = exts.imports.extend(dep2, ImportSource::Entries(ModuleId(0), false));
        exts.dependency_state_insert((dep1, 10), bx(100));
        exts.dependency_state_insert((dep2, 20), bx(200));
        exts.cache_entry_key(10, dep1, 7);
        exts.entry_sources.push((0, bx(1), 1));
        assert_eq!(exts.dependency_state_get((dep1, 10)), Some(bx(100)));
        assert_eq!(exts.cached_entry_key(10, dep1), Some(7));

        exts.imports.freeze();
        exts.layer_for_lane();
        // Lane writes go to overlays; zygote tables stay untouched.
        exts.dependency_state_insert((dep1, 10), bx(101));
        exts.dependency_state_insert((proj, 10), bx(103));
        exts.cache_entry_key(10, dep2, 9);
        exts.lane_entry_sources.push((1, bx(2), 2));
        assert_eq!(exts.dependency_state_get((dep1, 10)), Some(bx(101)));
        assert_eq!(exts.dependency_state_get((dep2, 20)), Some(bx(200)));
        assert_eq!(exts.dependency_state_get((proj, 10)), Some(bx(103)));
        assert_eq!(exts.cached_entry_key(10, dep1), Some(7));
        assert_eq!(exts.cached_entry_key(10, dep2), Some(9));
        assert_eq!(exts.entry_source(1), (0, bx(1), 1));
        assert_eq!(exts.entry_source(2), (1, bx(2), 2));
        assert_eq!(exts.dependency_states.len(), 2);
        assert_eq!(exts.dependency_states[&(dep1, 10)], bx(100));
        assert_eq!(exts.entry_sources.len(), 1);

        // Per-extension invalidation hides zygote entries for that extension without mutating zygote.
        exts.lane_invalidated_deps.insert(20);
        assert_eq!(exts.dependency_state_get((dep2, 20)), None);
        assert_eq!(exts.dependency_state_get((dep1, 10)), Some(bx(101)));
        assert_eq!(exts.dependency_states.len(), 2);

        // `forget_project_imports` in lane mode drops project layers and retains non-project lane overlays.
        exts.forget_project_imports();
        assert_eq!(exts.dependency_state_get((dep1, 10)), Some(bx(101)));
        assert_eq!(exts.dependency_state_get((proj, 10)), None);
        assert_eq!(exts.dependency_states.len(), 2);

        // `lane_ignore_zygote_deps` hides all zygote dependency states without mutating zygote.
        exts.lane_ignore_zygote_deps = true;
        exts.lane_dependency_states.clear();
        assert_eq!(exts.dependency_state_get((dep1, 10)), None);
        exts.dependency_state_insert((dep1, 10), bx(300));
        assert_eq!(exts.dependency_state_get((dep1, 10)), Some(bx(300)));
        assert_eq!(exts.dependency_states.len(), 2);
    }

    #[test]
    fn pending_module_entries_lane_layering_and_overwrite() {
        let mut exts = Exts::default();
        let m1 = exts.intern_module("Test.Mod1");
        let m2 = exts.intern_module("Test.Mod2");
        let p1 = PendingModuleEntries {
            path: std::path::PathBuf::from("/tmp/m1.oleap"),
            offset: 4096,
            len: 8192,
            hash: [1u8; 32],
            immutable: Some(true),
        };
        let p2 = PendingModuleEntries {
            path: std::path::PathBuf::from("/tmp/m2.oleap"),
            offset: 8192,
            len: 4096,
            hash: [2u8; 32],
            immutable: Some(false),
        };
        exts.pending_module_entries.insert(m1, p1);
        exts.pending_module_entries.insert(m2, p2);
        assert!(exts.module_entries.get(&m1).is_none());
        assert_eq!(exts.pending_module_entries.get(&m1).unwrap().offset, 4096);

        // Freeze for a forked lane: pending descriptors stay read-only in zygote layer,
        // and lane-mapped entries insert into lane `own` layer without mutating zygote.
        exts.layer_for_lane();
        assert_eq!(exts.pending_module_entries.get(&m1).unwrap().offset, 4096);
        assert_eq!(exts.pending_module_entries.get(&m2).unwrap().offset, 8192);

        let empty_parts: [ModuleEntryPart; 3] = [Box::new([]), Box::new([]), Box::new([])];
        exts.module_entries.insert(m1, empty_parts);
        assert!(exts.module_entries.get(&m1).is_some());
        assert!(exts.module_entries.get(&m2).is_none());

        // Overwriting a module in lane mode shadows its pending descriptor.
        let p1_new = PendingModuleEntries {
            path: std::path::PathBuf::from("/tmp/m1_new.oleap"),
            offset: 16384,
            len: 4096,
            hash: [3u8; 32],
            immutable: Some(true),
        };
        exts.module_entries.remove_own(&m1);
        exts.pending_module_entries.insert(m1, p1_new);
        assert!(exts.module_entries.get(&m1).is_none());
        assert_eq!(exts.pending_module_entries.get(&m1).unwrap().offset, 16384);
    }

    #[test]
    fn cold_entry_classification_and_lane_layering() {
        for ext in [
            "Lean.Compiler.LCNF.monoExt",
            "Lean.Compiler.LCNF.baseExt",
            "Lean.Compiler.LCNF.impureSigExt",
            "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt",
            "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt",
            "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt",
            "Lean.Compiler.inlineAttrs",
            "Lean.declRangeExt",
            "Lean.docStringExt",
            "_private.Lean.DocString.Extension.0.Lean.moduleDocExt",
            "Lean.versoDocStringExt",
            "Lean.Meta.completionBlackListExt",
        ] {
            assert!(is_cold_entry_ext(ext), "expected cold: {ext}");
        }
        for ext in [
            "Lean.Meta.simpExtension",
            "Lean.Meta.Match.Extension.extension",
            "Lean.Meta.Grind.grindExt",
            "Lean.builtinInitAttr",
            "Lean.regularInitAttr",
            "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt",
            "_private.Lean.Compiler.MetaAttr.0.Lean.declMetaExt",
            "Lean.IR.declMapExt",
        ] {
            assert!(!is_cold_entry_ext(ext), "expected hot: {ext}");
        }

        let mut exts = Exts::default();
        let m1 = exts.intern_module("Test.Cold1");
        let mono_id = exts.ext_names.intern("Lean.Compiler.LCNF.monoExt");
        exts.pending_module_cold_entries.insert(m1, StoredPendingIr {
            path: std::path::PathBuf::from("/tmp/cold1.oleap"),
            offset: 8192,
            len: 4096,
            hash: [9u8; 32],
            immutable: Some(true),
            exts: Some(Box::new([mono_id])),
        });
        exts.layer_for_lane();
        assert_eq!(exts.pending_module_cold_entries.get(&m1).unwrap().offset, 8192);
        assert!(exts.module_cold_entries.get(&m1).is_none());
        exts.module_cold_entries.insert(m1, [Box::new([]), Box::new([]), Box::new([])]);
        assert!(exts.module_cold_entries.get(&m1).is_some());
    }
}
