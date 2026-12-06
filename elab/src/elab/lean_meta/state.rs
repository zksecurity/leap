//! Lean's metavariable and local contexts, kept by Lean code as Lean objects, and the engine's.
//!
//! Lean code reads and updates `MetavarContext` and `LocalContext` through their fields, often in code the
//! compiler specialized, so they stay Lean's objects. The engine is brought in line with them at each engine
//! call ([`sync`]): the persistent hash maps of the context Lean holds are compared with those of the last
//! context synchronized, skipping shared subtrees, and what Lean added (metavariables, assignments, universe
//! metavariables, depth) is added to the engine. Contexts synchronized before are versions with an engine
//! point, so that a context Lean restores (`saveState`/`restore`, `observing?`) restores the engine: the contexts
//! from the frame's base to the current one, and the others Lean code still holds, which it can restore at any time.
//! What the engine adds during a call is written back as Lean's `MetavarContext` updates would make it
//! ([`write_back`]).
use crate::elab::lean_meta::lend::Lend as _;
use super::MetaHost;
use super::handles::{expr, fvar_name, mvar_name, to_expr};
use super::phm::Keys as _;
use super::syntax::{lean_name, native_name_ref};
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::level::LNode;
use crate::meta::{Ctx, MKind};
use std::{cell::RefCell, rc::Rc};
use lean_rt::interp::{R, Rt, Trap, trap};
use lean_rt::name::NameKey;
use lean_rt::obj::*;
use lean_rt::view::{Array, Nat, Opt};
use lean_rt::views::{LocalDeclView, PersistentArray, PersistentArrayNode, PersistentArrayNodeView, PhmNode};
use lean_rt::views as lean;
use rustc_hash::{FxHashMap, FxHashSet};

/// `MetavarContext`'s fields.
pub(super) mod mctx {
    pub const LDECLS: usize = 4;
    pub const DECLS: usize = 5;
    pub const LASSIGNMENT: usize = 7;
    pub const EASSIGNMENT: usize = 8;
    pub const DASSIGNMENT: usize = 9;
}

/// A set of native (universe) metavariable IDs, as bits of words that the versions holding it share: a version's
/// copy writes one word per ID it adds or removes, and extending the ID range writes one word per 64 IDs, instead of
/// a path of a persistent hash trie per ID. The words start at the lowest one it covers (`base`): a set made for a
/// context of a long run holds no words for the IDs below its own.
#[derive(Clone, Default)]
pub struct IdSet {
    words: im::Vector<u64>,
    base: usize,
    len: usize,
}

impl IdSet {
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn contains(&self, id: &u32) -> bool {
        let i = *id as usize / 64;
        i >= self.base && self.words.get(i - self.base).is_some_and(|word| word & (1 << (id % 64)) != 0)
    }

    /// The position of word `i` in `words`, which then covers it: an empty set starts at it, and a lower or higher
    /// word extends the range with zero words.
    fn cover(&mut self, i: usize) -> usize {
        if self.words.is_empty() {
            self.base = i;
            self.words.push_back(0);
            return 0;
        }
        if i < self.base {
            for _ in i..self.base { self.words.push_front(0); }
            self.base = i;
            return 0;
        }
        let k = i - self.base;
        while self.words.len() <= k { self.words.push_back(0); }
        k
    }

    /// Add `id`; whether the set lacked it.
    pub fn insert(&mut self, id: u32) -> bool {
        let bit = 1u64 << (id % 64);
        let k = self.cover(id as usize / 64);
        let word = self.words[k];
        if word & bit != 0 { return false; }
        self.words.set(k, word | bit);
        self.len += 1;
        true
    }

    /// Add the IDs from `start` up to `end`.
    fn insert_range(&mut self, start: u32, end: u32) {
        if start >= end { return }
        let first = start as usize / 64;
        let last = (end as usize - 1) / 64;
        for i in first..=last {
            let low = if i == first { start % 64 } else { 0 };
            let high = if i == last { (end - 1) % 64 + 1 } else { 64 };
            let mask = (u64::MAX << low) & (u64::MAX >> (64 - high));
            let k = self.cover(i);
            let word = self.words[k];
            if word | mask != word {
                self.len += (mask & !word).count_ones() as usize;
                self.words.set(k, word | mask);
            }
        }
    }

    /// Remove `id`; whether the set had it.
    pub fn remove(&mut self, id: &u32) -> bool {
        let i = *id as usize / 64;
        if i < self.base { return false; }
        let Some(&word) = self.words.get(i - self.base) else { return false };
        let value = word & !(1 << (id % 64));
        if value == word { return false; }
        self.words.set(i - self.base, value);
        self.len -= 1;
        true
    }

    /// The IDs in ascending order.
    pub fn iter(&self) -> impl Iterator<Item = u32> + '_ {
        let base = self.base;
        self.words.iter().enumerate().flat_map(move |(i, &word)| {
            let mut rest = word;
            std::iter::from_fn(move || {
                if rest == 0 { return None; }
                let bit = rest.trailing_zeros();
                rest &= rest - 1;
                Some((base + i) as u32 * 64 + bit)
            })
        })
    }
}

/// A metavariable context synchronized with the engine.
pub struct Version<P> {
    /// The Lean context, retained while this version can be restored.
    pub obj: Option<Obj<lean::MetavarContext>>,
    pub point: Option<P>,
    /// When it was synchronized, in the order of `Sync::seq`.
    pub(super) seq: u64,
    /// The engine's metavariables below `mvars` it may declare, those it declares without an assignment, and
    /// its depth.
    pub mvars: usize,
    pub open: IdSet,
    /// The engine's universe metavariables it declares, those it declares without an assignment, and how many
    /// of the engine's named ones (`named_levels.log`) it has seen.
    pub lmvars: IdSet,
    pub lopen: IdSet,
    pub llog: usize,
    pub depth: usize,
    /// The engine's metavariables below `mvars` that Lean's context declares. Those below `mvars` it lacks are
    /// skipped: none of Lean's terms reached them when it was written (`Version::skipped`).
    pub declared: IdSet,
    /// The names it has seen (`Handles::renamed`).
    pub renamed: super::handles::Renames,
}

impl<P: Clone> Version<P> {
    pub(super) fn context(&self) -> Ref<'_, lean::MetavarContext> {
        self.obj.as_ref().expect("a live synchronized context").borrow()
    }

    fn raw(&self) -> O { self.context().raw() }

    /// Whether the version skips the engine's metavariable `j` (`declared`).
    fn skipped(&self, j: u32) -> bool {
        skipped(self.mvars, &self.declared, j)
    }

    /// The version with a reference of its own to its context.
    fn retained(&self) -> Self {
        Version { obj: self.obj.clone(), point: self.point.clone(), seq: self.seq, mvars: self.mvars, open: self.open.clone(),
            lmvars: self.lmvars.clone(), lopen: self.lopen.clone(), llog: self.llog, depth: self.depth,
            declared: self.declared.clone(), renamed: self.renamed.clone() }
    }
}

/// Whether a version with `mvars` and `declared` skips the engine's metavariable `j`: one below `mvars` that its
/// context does not declare.
fn skipped(mvars: usize, declared: &IdSet, j: u32) -> bool {
    (j as usize) < mvars && !declared.contains(&j)
}

/// Contexts left by simp callbacks, ordered by depth. A rewrite attempt restores the context from before its
/// `withNewMCtxDepth`, so inner callbacks must leave the preceding outer context available.
struct Chain<P> {
    entries: Vec<CallbackVersion<P>>,
}

struct CallbackVersion<P> {
    version: Version<P>,
    undone: crate::meta::UndoneBelow,
    scope: Option<u64>,
}

impl<P> Default for Chain<P> {
    fn default() -> Self {
        Chain { entries: Vec::new() }
    }
}

impl<P> Chain<P> {
    fn push(&mut self, entry: CallbackVersion<P>) {
        while self.entries.last().is_some_and(|e| e.version.depth >= entry.version.depth) {
            self.entries.pop();
        }
        self.entries.push(entry);
    }

    /// A live ancestor of the engine's state. Distinct rewrite attempts can share a depth and trail position.
    fn newest<C: Core<Point = P>>(&mut self, m: &C) -> Option<&Version<P>> {
        let depth = m.mctx_depth() as usize;
        while let Some(entry) = self.entries.last() {
            let v = &entry.version;
            if v.depth <= depth && entry.scope.is_none_or(|id| m.has_native_mctx_scope(id))
                && v.point.as_ref().is_some_and(|p| m.grew_since(C::point_saved(p), &entry.undone))
            {
                break;
            }
            self.entries.pop();
        }
        self.entries.last().map(|e| &e.version)
    }
}

/// The contexts of a simp run or nested step. Its entry context stays live while callbacks add versions above it.
struct RunContext<P> {
    env: usize,
    base: usize,
    entry: Obj<lean::MetavarContext>,
    chain: Chain<P>,
}

/// The enclosing native depth and the context handed to the Lean callback.
pub(super) struct CallbackCheckpoint {
    depth: usize,
    seq: u64,
}

/// The synchronized contexts of a suspended Lean caller.
pub(super) struct FrameVersions<P> {
    versions: Vec<Version<P>>,
    held: FxHashMap<usize, Version<P>>,
    depth: usize,
}

pub struct Sync<C: Core> {
    /// The contexts from the frame's base to the current one, in the order they were synchronized.
    pub versions: Vec<Version<C::Point>>,
    /// The synchronized contexts off that path that Lean code still holds, by address.
    held: FxHashMap<usize, Version<C::Point>>,
    /// The native simp runs whose Lean callbacks run, innermost last.
    runs: Vec<RunContext<C::Point>>,
    /// The next version's `seq`.
    seq: u64,
    until_collection: usize,
    /// No declared, unassigned metavariable gained an assignment at this native revision.
    pub(super) scanned_revision: Option<u64>,
    /// The synchronized metavariable context depth (the engine's `restore` keeps the depth).
    pub depth: usize,
    expr_indices: DeclarationIndices,
    level_indices: DeclarationIndices,
    /// Lean local contexts of engine contexts, and back by address (each holding its context, so that its `decls`
    /// slots, and so their addresses, stay its own).
    lctx_of: FxHashMap<u32, Obj<lean::LocalContext>>,
    ctx_of: FxHashMap<usize, (Obj<lean::LocalContext>, Ctx)>,
    /// The Lean local contexts of `ctx_of` by the address of their last `decls` slot.
    by_last_slot: FxHashMap<usize, Vec<usize>>,
    /// The variables engine contexts give IDs with several declarations, at a generation of `Handles::fvar_alts`.
    alternatives: FxHashMap<u32, (u64, Vec<(NameKey, u32)>)>,
    /// Converted context prefixes, shared by their predecessor and immutable declaration ID.
    converted: Vec<Converted>,
    converted_step: FxHashMap<(Option<usize>, u32, crate::name::Name, crate::expr::BI), usize>,
    converted_ctx: FxHashMap<u32, Option<usize>>,
    insts_of: FxHashMap<u32, Obj<Array<lean::LocalInstance>>>,
    /// IR functions building Lean's objects.
    pub f: Fns,
    /// The contexts a native simp tactic's callback frames left, which the next continues (`callback_context`).
    callbacks: Chain<C::Point>,
    /// By version (`Version::seq`), the universe metavariables the last write-back from it added ([`LevelExtension`]).
    level_extensions: FxHashMap<u64, LevelExtension>,
}

/// What a write-back from a version added to its context's universe maps from the engine's named universe
/// metavariables (`Handles::named_levels.log`). Lean code that keeps going back to one context (a frame's base) writes back from
/// that version again and again, and each write-back would declare every named universe metavariable anew, which the
/// next return drops: a later write-back from the version, while the caller's universe maps are the version's, starts
/// from this one's when the engine still has the assignments it wrote and the depths it declared.
struct LevelExtension {
    /// The addresses of the version's universe maps (`lDecls`, `lAssignment`) it extends.
    base: (usize, usize),
    l_decls: Obj,
    l_assignment: Obj,
    lmvars: IdSet,
    lopen: IdSet,
    llog: usize,
    lcounter: usize,
    /// The universe metavariables it declares beyond the version's, with their depths.
    declared: Vec<(u32, u32)>,
    /// The assignments it wrote.
    assigned: Vec<(u32, crate::level::Level)>,
}

/// The addresses of context `m`'s universe maps (`lDecls`, `lAssignment`).
fn level_maps(m: Ref<lean::MetavarContext>) -> (usize, usize) {
    (m.l_decls().raw() as usize, m.l_assignment().raw() as usize)
}

/// Lean gives a metavariable the index its context's counter has when it declares it
/// (`MetavarContext.addExprMVarDecl`), and the counter goes back with the context; Lean code tells the metavariables
/// a step made by their indices against the counter before it (`filterOldMVars`). Both a frame's base and its
/// write-back number native metavariables in creation order, past indices reserved by nested projections. A
/// declaration that a restore undid takes the index before the counter without moving it. Declarations already
/// numbered by a projection or imported from Lean keep their indices without advancing the counter again.
#[derive(Clone, Default)]
struct DeclarationIndices {
    /// The index of each native ID, `NO_INDEX` for one that has none. Tasks share these indices with the
    /// expressions they return, so restoring a task's context reuses the ID in its native expressions.
    by_id: Rc<RefCell<IdIndices>>,
    /// An isolated context's indices (`isolate`): it reads its caller's `by_id` and numbers the declarations that has
    /// no index here, so that the caller's numbering stays as if the isolated context had not run.
    own: Option<Rc<RefCell<OwnIndices>>>,
    /// Every native ID below has an index.
    reserved: usize,
    /// One past the largest index seen or reserved in the running task.
    next: usize,
    /// The numbering the last context isolated in this one gave its unreserved declarations.
    memo: IsolatedMemo,
}

const NO_INDEX: usize = usize::MAX;

/// `DeclarationIndices::by_id`, with the number of writes to it.
#[derive(Default)]
struct IdIndices {
    ids: Vec<usize>,
    writes: u64,
}

/// The numbering a context isolated in a caller gives the caller's declarations past its `reserved`, kept for the next
/// context it isolates (`DeclarationIndices::isolated`): it depends on the caller's `reserved`, `next`, `by_id` and own
/// layer (`key`) and on which declarations are undone, so the next one keeps it below the lowest ID whose undone status
/// changed since (`Undone::low_since`) and numbers on from there. A context is isolated for each message (a trace's
/// every node), and a long search between them makes declarations without reserving them.
#[derive(Default)]
struct IsolatedMemo(Option<MemoNumbering>);

struct MemoNumbering {
    /// The caller's `reserved` and `next`, the writes to its `by_id` and own layer, and the undone IDs' history its
    /// epoch counts in.
    key: (usize, usize, u64, u64, u64),
    /// The undone IDs' epoch it is numbered at.
    epoch: u64,
    /// The numbering, dense from the caller's `reserved`: the isolated contexts' layer under their own.
    layer: Rc<RefCell<OwnIndices>>,
    /// The counter after each ID of the numbering.
    counters: Vec<usize>,
}

/// A copy of the indices does not isolate contexts in the original's place.
impl Clone for IsolatedMemo {
    fn clone(&self) -> Self { IsolatedMemo(None) }
}

/// The index Lean's counter gives a declaration: one undone takes the index before `counter` and leaves it, a live
/// one the counter or `next` past it, and moves the counter past that.
fn number(counter: &mut usize, next: usize, undone: bool) -> usize {
    if undone {
        counter.saturating_sub(1)
    } else {
        let index = (*counter).max(next);
        *counter = index + 1;
        index
    }
}

/// An isolated context's own indices, layered on those of the isolated context it runs in (`parent`, read and not
/// copied: the parent is suspended while it runs): dense from `base`, its caller's `reserved` when it was isolated,
/// where it numbers the declarations its caller has not, and the few below that it sets itself. A context is isolated
/// for each message (a trace's every node), so making one costs no copy of its caller's numbering.
#[derive(Default)]
struct OwnIndices {
    parent: Option<Rc<RefCell<OwnIndices>>>,
    base: usize,
    dense: Vec<usize>,
    below: rustc_hash::FxHashMap<u32, usize>,
    /// The number of writes to it.
    writes: u64,
}

impl OwnIndices {
    fn get(&self, id: u32) -> Option<usize> {
        let index = match (id as usize).checked_sub(self.base) {
            Some(k) => self.dense.get(k).copied(),
            None => self.below.get(&id).copied(),
        };
        match index.filter(|&index| index != NO_INDEX) {
            Some(index) => Some(index),
            None => self.parent.as_ref().and_then(|parent| parent.borrow().get(id)),
        }
    }

    fn insert(&mut self, id: u32, index: usize) {
        self.writes += 1;
        match (id as usize).checked_sub(self.base) {
            Some(k) => {
                if self.dense.len() <= k { self.dense.resize(k + 1, NO_INDEX); }
                self.dense[k] = index;
            }
            None => { self.below.insert(id, index); }
        }
    }
}

impl DeclarationIndices {
    fn get(&self, id: u32) -> Option<usize> {
        if let Some(own) = &self.own && let Some(index) = own.borrow().get(id) { return Some(index); }
        self.by_id.borrow().ids.get(id as usize).copied().filter(|&index| index != NO_INDEX)
    }

    /// The indices of a context isolated in this one when `count` declarations exist, `undone` of them undone: this
    /// one's, which it reads, and its own past them, those up to `count` numbered as its `reserve` numbers them
    /// (through the memo) and reserved.
    fn isolated(&mut self, count: usize, undone: &crate::meta::Undone) -> Self {
        let layer = |parent: Option<Rc<RefCell<OwnIndices>>>, base: usize| Some(Rc::new(RefCell::new(OwnIndices { parent, base, ..Default::default() })));
        if count <= self.reserved {
            self.memo.0 = None;
            return DeclarationIndices { by_id: self.by_id.clone(), own: layer(self.own.clone(), self.reserved), reserved: self.reserved, next: self.next, memo: Default::default() };
        }
        let key = (self.reserved, self.next, self.by_id.borrow().writes, self.own.as_ref().map_or(0, |own| own.borrow().writes), undone.history());
        let mut memo = match self.memo.0.take() {
            // A layer an isolated context still holds stays as it is.
            Some(mut memo) if memo.key == key && Rc::strong_count(&memo.layer) == 1 => {
                let changed = undone.low_since(memo.epoch).map_or(usize::MAX, |low| (low as usize).saturating_sub(self.reserved));
                let keep = changed.min(count - self.reserved).min(memo.counters.len());
                memo.counters.truncate(keep);
                memo.layer.borrow_mut().dense.truncate(keep);
                memo
            }
            _ => MemoNumbering { key, epoch: 0, layer: layer(self.own.clone(), self.reserved).expect("a layer"), counters: Vec::new() },
        };
        memo.epoch = undone.epoch();
        {
            let by_id = self.by_id.borrow();
            let mut own = memo.layer.borrow_mut();
            let mut counter = memo.counters.last().copied().unwrap_or(self.next);
            for id in self.reserved + memo.counters.len()..count {
                if !(by_id.ids.get(id).is_some_and(|&index| index != NO_INDEX) || own.get(id as u32).is_some()) {
                    let index = number(&mut counter, self.next, undone.contains(id as u32));
                    own.insert(id as u32, index);
                }
                memo.counters.push(counter);
            }
        }
        let counter = memo.counters.last().copied().unwrap_or(self.next);
        let isolated = DeclarationIndices {
            by_id: self.by_id.clone(), own: layer(Some(memo.layer.clone()), count), reserved: count, next: self.next.max(counter), memo: Default::default(),
        };
        self.memo.0 = Some(memo);
        isolated
    }

    /// Number new native declarations in creation order and return the context's updated counter. Live declarations
    /// follow indices already reserved by nested projections, whose counters may be ahead of the caller's. An undone
    /// declaration takes the index before the context's counter and leaves it unchanged.
    fn reserve(&mut self, count: usize, mut counter: usize, undone: impl Fn(u32) -> bool) -> usize {
        let from = self.reserved.min(count);
        match &self.own {
            None => {
                let mut by_id = self.by_id.borrow_mut();
                by_id.writes += 1;
                if by_id.ids.len() < count { by_id.ids.resize(count, NO_INDEX); }
                for id in from..count {
                    if by_id.ids[id] != NO_INDEX { continue; }
                    by_id.ids[id] = number(&mut counter, self.next, undone(id as u32));
                }
            }
            Some(own) => {
                let by_id = self.by_id.borrow();
                let mut own = own.borrow_mut();
                for id in from..count {
                    if by_id.ids.get(id).is_some_and(|&index| index != NO_INDEX) || own.get(id as u32).is_some() { continue; }
                    let index = number(&mut counter, self.next, undone(id as u32));
                    own.insert(id as u32, index);
                }
            }
        }
        self.reserved = self.reserved.max(count);
        self.next = self.next.max(counter);
        counter
    }

    fn set(&mut self, id: u32, index: usize) {
        match &self.own {
            None => {
                let id = id as usize;
                let mut by_id = self.by_id.borrow_mut();
                by_id.writes += 1;
                if by_id.ids.len() <= id { by_id.ids.resize(id + 1, NO_INDEX); }
                by_id.ids[id] = index;
            }
            Some(own) => { own.borrow_mut().insert(id, index); }
        }
        self.next = self.next.max(index + 1);
    }

    /// The index of native metavariable `id` declared in a context whose counter is `counter`, which moves past it.
    fn declare(&mut self, id: u32, counter: &mut usize) -> usize {
        let index = self.get(id).expect("a native metavariable numbered when its step was written back");
        *counter = (*counter).max(index + 1);
        index
    }
}

/// A converted persistent context prefix.
struct Converted {
    lctx: Obj<lean::LocalContext>,
}

#[derive(Default, Clone, Copy)]
pub struct Fns {
    pub add_mvar_decl: u32,
    pub assign: u32,
    pub mk_local_decl: u32,
    pub mk_let_decl: u32,
    pub mk_aux_decl: u32,
    pub lctx_empty: u32,
    /// The empty `MetavarContext` (`default`), persistent: a base version is made without running Lean code, also in
    /// a switch between tasks.
    pub mctx_empty: Option<Ref<'static, lean::MetavarContext>>,
    pub phm_insert: u32,
    pub add_lmvar_decl: u32,
    pub assign_level: u32,
    pub beq_mvar: u32,
    pub hash_mvar: u32,
}

impl Fns {
    /// An owned reference to the persistent empty metavariable context.
    fn empty_mctx(self) -> Obj<lean::MetavarContext> {
        self.mctx_empty.expect("the empty metavariable context is initialized").to_owned()
    }
}

impl<C: Core> Sync<C> {
    pub(super) fn memory_counts(&self) -> serde_json::Value {
        serde_json::json!({"versions": self.versions.len(), "heldVersions": self.held.len(), "localContexts": self.lctx_of.len(),
            "convertedContexts": self.converted.len(), "contextSteps": self.converted_step.len(), "instanceArrays": self.insts_of.len()})
    }
    pub fn new(f: Fns) -> Self {
        Sync {
            versions: Vec::new(),
            held: FxHashMap::default(),
            runs: Vec::new(),
            seq: 0,
            until_collection: 0,
            scanned_revision: None,
            depth: 0,
            expr_indices: Default::default(),
            level_indices: Default::default(),
            lctx_of: FxHashMap::default(),
            ctx_of: FxHashMap::default(),
            by_last_slot: FxHashMap::default(),
            alternatives: FxHashMap::default(),
            converted: Vec::new(),
            converted_step: FxHashMap::default(),
            converted_ctx: FxHashMap::default(),
            insts_of: FxHashMap::default(),
            f,
            callbacks: Chain::default(),
            level_extensions: FxHashMap::default(),
        }
    }
    /// The synchronization of a task starts with its creator's versions and their name bindings.
    /// Context conversions and the log of native universe metavariables named by the task start anew.
    pub(super) fn fork(&self) -> Self {
        let mut s = Sync::new(self.f);
        let fork = |v: &Version<C::Point>| {
            Version { obj: v.obj.clone(), point: v.point.clone(), seq: v.seq, mvars: v.mvars, open: v.open.clone(), lmvars: v.lmvars.clone(),
                lopen: v.lopen.clone(), llog: 0, depth: v.depth, declared: v.declared.clone(), renamed: v.renamed.clone() }
        };
        s.versions = self.versions.iter().map(fork).collect();
        s.held = self.held.iter().map(|(&k, v)| (k, fork(v))).collect();
        s.seq = self.seq;
        s.until_collection = self.until_collection;
        s.depth = self.depth;
        s.expr_indices = self.expr_indices.clone();
        s.level_indices = self.level_indices.clone();
        s
    }
    pub(super) fn suspend(&mut self) -> FrameVersions<C::Point> {
        self.scanned_revision = None;
        FrameVersions { versions: std::mem::take(&mut self.versions), held: std::mem::take(&mut self.held), depth: std::mem::take(&mut self.depth) }
    }

    pub(super) fn resume(&mut self, caller: FrameVersions<C::Point>) {
        self.clear();
        self.versions = caller.versions;
        self.held = caller.held;
        self.depth = caller.depth;
        // A nested frame scanned its own open metavariables. Recheck the caller's assignments.
        self.scanned_revision = None;
    }

    /// The reverse context map holds each Lean context it maps, which keeps its `decls` slots, and so their addresses,
    /// its own.
    fn cache_context(&mut self, lctx: Ref<'_, lean::LocalContext>, ctx: Ctx) {
        let address = lctx.addr();
        if self.ctx_of.insert(address, (lctx.to_owned(), ctx)).is_some() { return; }
        if let Some(last) = pa_last(lctx.decls()) && !last.is_scalar() {
            self.by_last_slot.entry(last.addr()).or_default().push(address);
        }
    }

    /// The longest prefix of Lean's `decls` slots `slots` that are the slots of a converted Lean context: its length
    /// and engine context.
    fn converted_prefix(&self, slots: &[Ref<'_, Opt<lean::LocalDecl>>]) -> Option<(usize, Ctx)> {
        for k in (1..=slots.len()).rev() {
            let Some(ls) = self.by_last_slot.get(&slots[k - 1].addr()) else { continue };
            if let Some(l) = ls.iter().rev().find(|l| pa_is(self.ctx_of[l].0.borrow().decls(), &slots[..k])) {
                return Some((k, self.ctx_of[l].1));
            }
        }
        None
    }
    /// Drop every version.
    pub(super) fn clear(&mut self) {
        self.versions.clear();
        self.held.clear();
        self.level_extensions.clear();
    }

    /// Leave the versions after the first `n`: those Lean code still holds stay restorable.
    fn release_above(&mut self, n: usize) {
        self.scanned_revision = None;
        for v in self.versions.drain(n..) {
            if v.obj.as_ref().is_some_and(|o| held(o.borrow().raw())) {
                let other = self.held.insert(v.raw() as usize, v);
                debug_assert!(other.is_none(), "a context is one version");
            } else {
                self.level_extensions.remove(&v.seq);
            }
        }
    }

    /// Put the context a callback left back on the path. The engine already extends it.
    fn continue_version(&mut self, v: Version<C::Point>) {
        if self.versions.last().is_some_and(|last| last.raw() == v.raw()) {
            return;
        }
        self.held.remove(&(v.raw() as usize));
        self.versions.push(v);
        self.scanned_revision = None;
    }

    fn record(&mut self, mut version: Version<C::Point>) {
        debug_assert!(version.declared.iter().all(|j| (j as usize) < version.mvars), "a version declares only metavariables below its count");
        version.seq = self.seq;
        self.seq += 1;
        self.versions.push(version);
        if self.until_collection == 0 {
            self.collect_versions();
            self.until_collection = self.versions.len().max(4096);
        }
        self.until_collection -= 1;
    }

    /// Keep the base, current context, and contexts Lean or a native callback can still restore.
    fn collect_versions(&mut self) {
        let last = self.versions.len().saturating_sub(1);
        for v in self.versions.iter_mut().take(last).skip(1) {
            if v.obj.as_ref().is_none_or(|o| held(o.borrow().raw())) { continue; }
            self.level_extensions.remove(&v.seq);
            v.obj = None;
            v.point = None;
            v.open = IdSet::default();
            v.lmvars = IdSet::default();
            v.lopen = IdSet::default();
            v.declared = IdSet::default();
        }
        let extensions = &mut self.level_extensions;
        self.held.retain(|_, v| {
            let kept = held(v.raw());
            if !kept { extensions.remove(&v.seq); }
            kept
        });
    }

    /// Forget everything of the declaration.
    pub fn end_declaration(&mut self) {
        debug_assert!(self.runs.is_empty(), "a native simp run's callback context outlives its run");
        self.expr_indices = Default::default();
        self.level_indices = Default::default();
        self.scanned_revision = None;
        self.until_collection = 0;
        self.clear();
        crate::shared::clear_vec(&mut self.versions);
        crate::shared::clear_map(&mut self.held);
        crate::shared::clear_map(&mut self.lctx_of);
        crate::shared::clear_vec(&mut self.converted);
        crate::shared::clear_map(&mut self.converted_step);
        crate::shared::clear_map(&mut self.converted_ctx);
        crate::shared::clear_map(&mut self.insts_of);
        crate::shared::clear_map(&mut self.ctx_of);
        crate::shared::clear_map(&mut self.by_last_slot);
        crate::shared::clear_map(&mut self.alternatives);
        self.callbacks.entries.clear();
    }
}

/// A natural number read through a view, as a machine integer, or the trap `message` when it is too large.
fn nat_of<T: TryFrom<u64>>(n: Ref<'_, lean_rt::view::Nat>, message: &str) -> R<T> {
    n.to_machine().ok_or_else(|| lean_rt::interp::Trap(message.into()))
}

/// Whether Lean code holds the context `obj` besides the version's reference.
pub(super) fn held(obj: O) -> bool {
    !is_scalar(obj) && unsafe { ref_count(obj) != 1 }
}

fn kind_byte(k: MKind) -> u64 {
    match k {
        MKind::Natural => 0,
        MKind::Synthetic => 1,
        MKind::SyntheticOpaque => 2,
    }
}
fn kind_of(b: u8) -> MKind {
    match b {
        0 => MKind::Natural,
        1 => MKind::Synthetic,
        _ => MKind::SyntheticOpaque,
    }
}

fn call<C: Core>(rt: &mut Rt<MetaHost<C>>, f: u32, args: &[u64]) -> R<O> {
    rt.call(f, args).map(|r| r as O)
}

/// The Lean `LocalContext` of engine context `c`, owned independently of the cache.
pub fn lean_lctx<C: Core>(rt: &mut Rt<MetaHost<C>>, c: Ctx) -> R<Obj<lean::LocalContext>> {
    if let Some(l) = rt.host.sync.lctx_of.get(&c.0) {
        return Ok(l.clone());
    }
    let mut suffix = Vec::new();
    let mut prefix = c;
    while !rt.host.sync.converted_ctx.contains_key(&prefix.0) {
        let Some((prev, x)) = rt.elab().m.ctx_tail(prefix) else { break; };
        suffix.push((prefix, x));
        prefix = prev;
    }
    let mut prev = rt.host.sync.converted_ctx.get(&prefix.0).copied().flatten();
    let mut l = match prev {
        Some(e) => rt.host.sync.converted[e].lctx.clone(),
        None => lean_rt::calls::lctx_empty(rt)?,
    };
    for (ctx, x) in suffix.into_iter().rev() {
        // The variable's user name in this context (`LocalDecl.userName`).
        let name = rt.elab().m.local_name(ctx, x);
        // And its binder info in this context (`LocalDecl.binderInfo`).
        let local_bi = rt.elab().m.local_bi(ctx, x);
        if let Some(&e) = rt.host.sync.converted_step.get(&(prev, x, name, local_bi)) {
            l = rt.host.sync.converted[e].lctx.clone();
            prev = Some(e);
            rt.host.sync.converted_ctx.insert(ctx.0, prev);
            continue;
        }
        let d = rt.elab().m.fdecl(x).clone();
        let id = fvar_name(&mut rt.host, x);
        let un = super::syntax::lean_name_owned(&mut rt.host, name);
        let ty = super::handles::term(&mut rt.host, d.ty);
        let bi = match local_bi {
            crate::expr::BI::Default => 0,
            crate::expr::BI::Implicit => 1,
            crate::expr::BI::StrictImplicit => 2,
            crate::expr::BI::Inst => 3,
        };
        // A recursive declaration's own local (`withAuxDecl`): `LocalDeclKind.auxDecl`, with its full name.
        l = match (d.val, d.kind) {
            (None, crate::meta::LocalKind::AuxDecl(Some(full))) => {
                let full = super::syntax::lean_name_owned(&mut rt.host, full);
                lean_rt::calls::lctx_mk_aux_decl(rt, l, id, un, ty, full)?
            }
            (None, kind) => lean_rt::calls::lctx_mk_local_decl(rt, l, id, un, ty, bi, kind.lean_index() as u8)?,
            (Some(v), kind) => {
                let v = super::handles::term(&mut rt.host, v);
                lean_rt::calls::lctx_mk_let_decl(rt, l, id, un, ty, v, d.nondep, kind.lean_index() as u8)?
            }
        };
        let e = rt.host.sync.converted.len();
        rt.host.sync.converted.push(Converted { lctx: l.clone() });
        rt.host.sync.converted_step.insert((prev, x, name, local_bi), e);
        prev = Some(e);
        rt.host.sync.converted_ctx.insert(ctx.0, prev);
    }
    rt.host.sync.lctx_of.insert(c.0, l.clone());
    rt.host.sync.cache_context(l.borrow(), c);
    Ok(l)
}

/// The Lean `LocalInstances` of engine context `c`, with its own reference.
pub fn lean_insts<C: Core>(rt: &mut Rt<MetaHost<C>>, c: Ctx) -> R<Obj<Array<lean::LocalInstance>>> {
    if let Some(a) = rt.host.sync.insts_of.get(&c.0) {
        return Ok(a.clone());
    }
    let mut xs = rt.elab().m.ctx_insts(c);
    xs.reverse();
    let mut v = Vec::new();
    for x in xs {
        let d = rt.elab().m.fdecl(x).clone();
        if !d.inst {
            continue;
        }
        let saved = rt.elab().m.lctx();
        rt.elab().m.set_lctx(c);
        let cls = rt.elab().m.is_class(d.ty);
        rt.elab().m.set_lctx(saved);
        // A local instance's class: `isClass?` answered when the local was declared one.
        let Ok(Some(cls)) = cls else { continue };
        let fv = rt.elab().m.st().fvar(x);
        v.push(Obj::<lean::LocalInstance>::new(super::syntax::lean_name_owned(&mut rt.host, cls), unsafe { expr(&mut rt.host, fv).cast() }));
    }
    let a = Obj::<Array<lean::LocalInstance>>::array_of(v.into_iter());
    rt.host.sync.insts_of.insert(c.0, a.clone());
    Ok(a)
}

/// The elements of a `PersistentArray`, in order.
pub(super) fn pa_elems<'a, T>(pa: Ref<'a, PersistentArray<T>>, out: &mut Vec<Ref<'a, T>>) {
    fn node<'a, T>(n: Ref<'a, PersistentArrayNode<T>>, out: &mut Vec<Ref<'a, T>>) {
        match n.view() {
            PersistentArrayNodeView::Node(n) => n.cs().iter().for_each(|c| node(c, out)),
            PersistentArrayNodeView::Leaf(n) => out.extend(n.vs().iter()),
        }
    }
    node(pa.root(), out);
    out.extend(pa.tail().iter());
}

/// The last element of a `PersistentArray`.
fn pa_last<T>(pa: Ref<'_, PersistentArray<T>>) -> Option<Ref<'_, T>> {
    if let Some(x) = pa.tail().iter().next_back() {
        return Some(x);
    }
    let mut n = pa.root();
    loop {
        match n.view() {
            PersistentArrayNodeView::Node(c) => n = c.cs().iter().next_back()?,
            PersistentArrayNodeView::Leaf(l) => return l.vs().iter().next_back(),
        }
    }
}

/// Whether the elements of a `PersistentArray` are `xs`, by address.
fn pa_is<T>(pa: Ref<'_, PersistentArray<T>>, xs: &[Ref<'_, T>]) -> bool {
    fn node<T>(n: Ref<'_, PersistentArrayNode<T>>, xs: &[Ref<'_, T>], i: &mut usize) -> bool {
        match n.view() {
            PersistentArrayNodeView::Node(n) => n.cs().iter().all(|c| node(c, xs, i)),
            PersistentArrayNodeView::Leaf(n) => n.vs().iter().all(|x| {
                let ok = xs.get(*i).is_some_and(|y| y.same(x));
                *i += 1;
                ok
            }),
        }
    }
    if pa.size().small() != Some(xs.len()) { return false; }
    let mut i = 0;
    node(pa.root(), xs, &mut i) && pa.tail().iter().all(|x| { let ok = xs.get(i).is_some_and(|y| y.same(x)); i += 1; ok })
}

/// A Lean local declaration's fields.
struct DeclParts<'a> {
    id: Ref<'a, lean::Name>,
    user_name: Ref<'a, lean::Name>,
    ty: Ref<'a, lean::Expr>,
    val: Option<Ref<'a, lean::Expr>>,
    /// The binder info: a let variable's is the default.
    bi: crate::expr::BI,
    nondep: bool,
    kind: u8,
}

fn decl_parts(d: Ref<'_, lean::LocalDecl>) -> DeclParts<'_> {
    match d.view() {
        LocalDeclView::Cdecl(d) => DeclParts {
            id: d.fvar_id(), user_name: d.user_name(), ty: d.type_(), val: None,
            bi: match d.bi() {
                0 => crate::expr::BI::Default,
                1 => crate::expr::BI::Implicit,
                2 => crate::expr::BI::StrictImplicit,
                _ => crate::expr::BI::Inst,
            },
            nondep: false, kind: d.kind(),
        },
        LocalDeclView::Ldecl(d) => DeclParts {
            id: d.fvar_id(), user_name: d.user_name(), ty: d.type_(), val: Some(d.value()),
            bi: crate::expr::BI::Default, nondep: d.nondep(), kind: d.kind(),
        },
    }
}

/// The `LocalDeclKind` of Lean's local declaration `d` of local context `l`, an auxiliary declaration's with the full
/// name `l` maps it to (`auxDeclToFullName`).
fn local_kind<C: Core>(rt: &mut Rt<MetaHost<C>>, l: Ref<'_, lean::LocalContext>, d: &DeclParts<'_>) -> R<crate::meta::LocalKind> {
    use crate::meta::LocalKind;
    match d.kind {
        0 => Ok(LocalKind::Default),
        1 => Ok(LocalKind::ImplDetail),
        _ => {
            let ds = lean_rt::calls::aux_decls(rt, l)?;
            // An `FVarId`, a structure of one field, is its `Name`.
            let full = ds.borrow().iter().find(|p| p.fst().eq(d.id)).map(|p| p.snd());
            Ok(LocalKind::AuxDecl(full.map(|n| native_name_ref(&mut rt.host, n))))
        }
    }
}

/// The engine context of a Lean `LocalContext`: its variables in Lean's order, those Lean added becoming the
/// engine's. A context whose declarations extend those of a converted one extends its engine context, and one that
/// starts with a subsequence of an engine context shares that context's nodes.
pub fn to_ctx<C: Core>(rt: &mut Rt<MetaHost<C>>, l: Ref<'_>) -> R<Ctx> {
    // SAFETY: the caller's value is a `LocalContext`.
    let l: Ref<'_, lean::LocalContext> = unsafe { l.cast() };
    if let Some(&(_, c)) = rt.host.sync.ctx_of.get(&l.addr()) {
        name_alternatives(rt, c);
        return Ok(c);
    }
    let mut slots = Vec::new();
    pa_elems(l.decls(), &mut slots);
    let c = match rt.host.sync.converted_prefix(&slots) {
        // Lean's contexts are persistent: one that extends a converted context shares its declarations.
        Some((k, base)) => {
            name_alternatives(rt, base);
            extend_ctx(rt, l, base, &slot_decls(&slots[k..]))?
        }
        None => convert_ctx(rt, l, &slot_decls(&slots))?,
    };
    rt.host.sync.cache_context(l, c);
    Ok(c)
}
/// An ID with several declarations names the one of engine context `c`.
fn name_alternatives<C: Core>(rt: &mut Rt<MetaHost<C>>, c: Ctx) {
    if rt.host.hs.fvar_alts().is_empty() {
        return;
    }
    let generation = rt.host.hs.alts_generation();
    if rt.host.sync.alternatives.get(&c.0).is_none_or(|(g, _)| *g != generation) {
        // The IDs to look at are those with several declarations, or those of `c`'s variables, whichever are fewer.
        let m = &rt.host.elab_ref().m;
        let alts = rt.host.hs.fvar_alts();
        let mapped: Vec<(NameKey, u32)> = if alts.len() <= m.ctx_len(c) as usize {
            alts.iter().filter_map(|(&k, xs)| xs.iter().find(|&&x| m.ctx_contains(c, x)).map(|&x| (k, x))).collect()
        } else {
            let have = m.ctx_fvars(c);
            let here: FxHashSet<u32> = have.iter().copied().collect();
            let mut ids = FxHashSet::default();
            have.iter().filter_map(|x| {
                let id = NameKey(*rt.host.hs.fvar_name.get(x)?);
                let y = *alts.get(&id)?.iter().find(|y| here.contains(y))?;
                ids.insert(id).then_some((id, y))
            }).collect()
        };
        rt.host.sync.alternatives.insert(c.0, (generation, mapped));
    }
    let MetaHost { sync, hs, .. } = &mut rt.host;
    for &(id, x) in &sync.alternatives[&c.0].1 {
        if hs.fvar_of.get(&id) != Some(&x) {
            hs.map_fvar(id, x);
        }
    }
}

/// The local declarations of `decls` slots, in order.
fn slot_decls<'a>(slots: &[Ref<'a, Opt<lean::LocalDecl>>]) -> Vec<Ref<'a, lean::LocalDecl>> {
    slots.iter().filter_map(|d| d.get()).collect()
}

/// The engine context of Lean's local declarations `decls` of local context `l`, converted from none.
fn convert_ctx<C: Core>(rt: &mut Rt<MetaHost<C>>, l: Ref<'_, lean::LocalContext>, decls: &[Ref<'_, lean::LocalDecl>]) -> R<Ctx> {
    let mut known = Vec::new();
    let mut i = 0;
    while i < decls.len() {
        match known_decl(rt, l, decls[i])? {
            Some(x) => known.push(x),
            None => break,
        }
        i += 1;
    }
    // Lean's user names of the known variables in this context (`LocalDecl.userName`; `MVarId.rename` changes one
    // context's).
    let names: Vec<crate::name::Name> = decls[..i].iter()
        .map(|&d| native_name_ref(&mut rt.host, decl_parts(d).user_name)).collect();
    // And their binder infos (`LocalDecl.binderInfo`, which Lean code changes per context: `setBinderInfosD`).
    let bis: Vec<crate::expr::BI> = decls[..i].iter().map(|&d| decl_parts(d).bi).collect();
    let mut c = match known.last() {
        None => Ctx(0),
        Some(&last) => {
            let home = rt.elab().m.fdecl(last).home;
            let have = rt.elab().m.ctx_fvars(home);
            if have == known {
                home
            } else {
                // `known` must be a subsequence of the home context's variables.
                let mut k = 0;
                let mut drop = Vec::new();
                for &x in &have {
                    if k < known.len() && known[k] == x { k += 1 } else { drop.push(x) }
                }
                if k < known.len() {
                    // Variables of different engine contexts, or in another order: a context of their own.
                    Ctx(0)
                } else {
                    rt.elab().m.ctx_erase(home, &drop)
                }
            }
        }
    };
    let named: Vec<(u32, crate::name::Name)> = known.iter().copied().zip(names.iter().copied()).collect();
    let rebinds = known.iter().zip(&bis).any(|(&x, &bi)| rt.elab().m.local_bi(c, x) != bi);
    if rebinds || rt.elab().m.ctx_named(c) != named {
        // Another order, other engine contexts, or variables Lean code renamed or rebound: a context of their own.
        c = Ctx(0);
        for (&(x, n), &bi) in named.iter().zip(&bis) {
            c = rt.elab().m.ctx_push_bi(c, x, n, bi);
        }
    }
    extend_ctx(rt, l, c, &decls[i..])
}

/// Engine context `c` extended by Lean's local declarations `decls` of local context `l`: a known variable is the next
/// of its home context when that extends `c` under the same user name and binder info, and those Lean added become
/// the engine's.
fn extend_ctx<C: Core>(rt: &mut Rt<MetaHost<C>>, l: Ref<'_, lean::LocalContext>, mut c: Ctx, decls: &[Ref<'_, lean::LocalDecl>]) -> R<Ctx> {
    if decls.is_empty() {
        return Ok(c);
    }
    let saved = rt.elab().m.lctx();
    for &d in decls {
        let parts = decl_parts(d);
        let id = parts.id;
        if let Some(x) = known_decl(rt, l, d)? {
            let n = native_name_ref(&mut rt.host, parts.user_name);
            let bi = parts.bi;
            let m = &mut rt.elab().m;
            let home = m.fdecl(x).home;
            c = if m.ctx_tail(home) == Some((c, x)) && m.local_name(home, x) == n && m.local_bi(home, x) == bi {
                home
            } else {
                m.ctx_push_bi(c, x, n, bi)
            };
            continue;
        }
        rt.elab().m.set_lctx(c);
        let un = native_name_ref(&mut rt.host, parts.user_name);
        let ty = to_expr(&mut rt.host, parts.ty.erase())?;
        let (bi, nondep) = (parts.bi, parts.nondep);
        let val = match parts.val {
            Some(v) => Some(to_expr(&mut rt.host, v.erase())?),
            None => None,
        };
        let key = NameKey::of(id);
        // A variable Lean's terms mentioned before a context declared it gets its declaration here.
        if let Some(&x) = rt.host.hs.fvar_of.get(&key)
            && rt.elab().m.fdecl(x).home == crate::meta::UNDECLARED
        {
            let kind = local_kind(rt, l, &parts)?;
            rt.elab().m.declare_fvar(x, un, ty, val, bi, nondep, kind);
            rt.host.hs.set_fvar_decl(x, d.erase());
            c = rt.elab().m.lctx();
            continue;
        }
        let kind = local_kind(rt, l, &parts)?;
        let fv = rt.elab().m.push_lean_local(un, ty, val, bi, nondep, kind);
        let x = rt.elab().m.fvar_id(fv);
        rt.host.hs.retain_variable_name(id.erase());
        rt.host.hs.fvar_name.insert(x, key.0);
        // Lean replaced the declaration of a known ID (`replaceLocalDeclDefEq`): both stay, each in its contexts.
        if let Some(old) = rt.host.hs.map_fvar(key, x) {
            rt.host.hs.add_fvar_alt(key, old, x);
            let st = rt.elab().m.st();
            let root = st.fvar_root(old);
            st.fvar_alias.insert(x, root);
        }
        rt.host.hs.set_fvar_decl(x, d.erase());
        c = rt.elab().m.lctx();
    }
    rt.elab().m.set_lctx(saved);
    Ok(c)
}

/// The engine's free variable for Lean's local declaration `d` of local context `l`: one of its ID with the same
/// kind, type and value, which the ID names from now on.
fn known_decl<C: Core>(rt: &mut Rt<MetaHost<C>>, l: Ref<'_, lean::LocalContext>, d: Ref<'_, lean::LocalDecl>) -> R<Option<u32>> {
    let key = NameKey::of(decl_parts(d).id);
    let Some(&x) = rt.host.hs.fvar_of.get(&key) else { return Ok(None) };
    // The ID's variable, then its others newest first. Conversions only append to them.
    let n = rt.host.hs.fvar_alts().get(&key).map_or(0, |xs| xs.len());
    for i in 0..=n {
        let y = if i == 0 { x } else { rt.host.hs.fvar_alts()[&key][n - i] };
        if (i == 0 || y != x) && same_decl(rt, l, y, d)? {
            rt.host.hs.map_fvar(key, y);
            return Ok(Some(y));
        }
    }
    Ok(None)
}

/// Whether the engine's free variable `x` has the kind, type and value of Lean's local declaration `d` of local
/// context `l`.
fn same_decl<C: Core>(rt: &mut Rt<MetaHost<C>>, l: Ref<'_, lean::LocalContext>, x: u32, d: Ref<'_, lean::LocalDecl>) -> R<bool> {
    if rt.host.hs.fvar_decl.get(&x).is_some_and(|o| o.borrow().same(d)) {
        return Ok(true);
    }
    let parts = decl_parts(d);
    let ty = to_expr(&mut rt.host, parts.ty.erase())?;
    let val = match parts.val { None => None, Some(v) => Some(to_expr(&mut rt.host, v.erase())?) };
    let kind = local_kind(rt, l, &parts)?;
    let m = &mut rt.elab().m;
    let native = m.fdecl(x).clone();
    let same = native.kind == kind && m.instantiate_mvars(native.ty) == m.instantiate_mvars(ty)
        && native.val.map(|v| m.instantiate_mvars(v)) == val.map(|v| m.instantiate_mvars(v));
    if same { rt.host.hs.set_fvar_decl(x, d.erase()); }
    Ok(same)
}


/// Materialize an exception's captured native declarations without modifying the engine state.
pub(super) fn captured_context<C: Core>(rt: &mut Rt<MetaHost<C>>, ctx: &crate::meta::projection::DiagnosticContext) -> R<Obj<lean::MetavarContext>> {
    let mut m = empty_context(rt)?.into_mut();
    m.set_depth(Obj::<lean_rt::view::Nat>::of_u64(ctx.depth as u64));
    let mut m = m.into_obj();
    let (mut counter, mut lcounter) = (
        nat_of(m.borrow().mvar_counter(), "metavariable index out of range")?,
        nat_of(m.borrow().lmvar_counter(), "metavariable index out of range")?,
    );
    for &(i, depth, value) in &ctx.levels {
        let id = super::handles::lmvar_name(&mut rt.host, i);
        let index = rt.host.sync.level_indices.declare(i, &mut lcounter);
        m = add_level_decl(m, id.borrow(), depth, index);
        if let Some(v) = value {
            let value = super::handles::level(&mut rt.host, v);
            m = assign_level(m, id.borrow(), value);
        }
    }
    for (i, decl, value, delayed) in &ctx.exprs {
        let index = rt.host.sync.expr_indices.declare(*i, &mut counter);
        m = add_captured_decl(rt, m, *i, decl, index)?;
        if let Some(d) = delayed {
                m = add_delayed_value(rt, m, *i, d)?;
        }
        if let Some(v) = value {
            let id = mvar_name(&mut rt.host, *i);
            let value = super::boundary::lean_expr(&mut rt.host, *v);
            m = assign_expr(m, id.borrow(), value);
        }
    }
    Ok(with_counters(m, counter, lcounter))
}

/// The counters of a frame's base context: every native metavariable made so far has its index.
fn projection_counters<C: Core>(rt: &mut Rt<MetaHost<C>>) -> (usize, usize) {
    let (el, sync) = rt.host.elab_and_sync();
    (
        sync.expr_indices.reserve(el.m.num_mvars(), sync.expr_indices.next, |i| el.m.undone_mvar(i)),
        sync.level_indices.reserve(el.m.num_lmvars(), sync.level_indices.next, |i| el.m.undone_lmvar(i)),
    )
}

/// Finish numbering the retained declarations, then switch the counters without changing their indices.
pub(super) fn replace_projection_counters<C: Core>(rt: &mut Rt<MetaHost<C>>, counters: (usize, usize)) -> (usize, usize) {
    let previous = projection_counters(rt);
    rt.host.sync.expr_indices.next = counters.0;
    rt.host.sync.level_indices.next = counters.1;
    previous
}

/// An empty projection at the native depth, with the next indices available to Lean.
fn empty_context<C: Core>(rt: &mut Rt<MetaHost<C>>) -> R<Obj<lean::MetavarContext>> {
    let (exprs, levels) = projection_counters(rt);
    let empty = rt.host.sync.f.empty_mctx();
    let depth = rt.elab().m.mctx_depth() as usize;
    let m = with_counters(empty, exprs, levels);
    if m.borrow().depth().to_machine::<usize>() == Some(depth) { return Ok(m); }
    let mut m = m.into_mut();
    m.set_depth(Obj::<lean_rt::view::Nat>::of_u64(depth as u64));
    Ok(m.into_obj())
}

/// Run an independent Lean MetaM without letting its context restores undo the suspended caller's work.
pub(super) fn isolated<C: Core, T>(rt: &mut Rt<MetaHost<C>>, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> R<T>) -> R<T> {
    isolate(rt, super::handles::Handles::swap_context, f)
}

/// `isolated` for Lean code run in the live declaration (formatting a message as it is made): its own metavariable
/// state, the live local context's variable handles kept, which its terms name.
pub(super) fn isolated_metavariables<C: Core, T>(rt: &mut Rt<MetaHost<C>>, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> R<T>) -> R<T> {
    isolate(rt, super::handles::Handles::swap_metavariable_context, f)
}

fn isolate<C: Core, T>(rt: &mut Rt<MetaHost<C>>, swap: fn(&mut super::handles::Handles, &mut super::handles::Handles), f: impl FnOnce(&mut Rt<MetaHost<C>>) -> R<T>) -> R<T> {
    let el = rt.elab();
    let (saved, lctx, depth) = (el.m.save(), el.m.lctx(), el.m.mctx_depth());
    let pending = el.pending.clone();
    let pending_diagnostics = std::mem::take(&mut el.pending_diagnostics);
    let mut names = super::handles::Handles::default();
    swap(&mut rt.host.hs, &mut names);
    let mut fresh = Sync::new(rt.host.sync.f);
    // The native metavariables keep their indices: the isolated context numbers only those its caller has not.
    let (el, sync) = rt.host.elab_and_sync();
    let (exprs, levels) = el.m.undone_ids();
    fresh.expr_indices = sync.expr_indices.isolated(el.m.num_mvars(), exprs);
    fresh.level_indices = sync.level_indices.isolated(el.m.num_lmvars(), levels);
    let outer = std::mem::replace(&mut rt.host.sync, fresh);
    let result = initial(rt, &[]).and_then(|base| { drop(base); f(rt) });
    super::messages::freeze(rt);
    rt.host.sync.end_declaration();
    rt.host.sync = outer;
    swap(&mut rt.host.hs, &mut names);
    names.end_declaration();
    let el = rt.elab();
    el.m.restore(saved);
    while el.m.mctx_depth() < depth { el.m.enter_depth(); }
    while el.m.mctx_depth() > depth { el.m.exit_depth(); }
    el.m.set_lctx(lctx);
    el.pending = pending;
    el.pending_diagnostics = pending_diagnostics;
    result
}

/// The context version `top` (owned) left, for the next callback that continues it: with what of the metavariables
/// of its state has been undone now.
fn chain_entry<C: Core>(rt: &Rt<MetaHost<C>>, top: Version<C::Point>) -> Option<CallbackVersion<C::Point>> {
    match &top.point {
        Some(p) => {
            let m = &rt.host.elab_ref().m;
            let undone = m.undone_below(C::point_saved(p));
            Some(CallbackVersion { version: top, undone, scope: m.native_mctx_scope() })
        }
        None => None,
    }
}

/// End a native simp callback's frame, its last version the context the next callback continues (`callback_context`),
/// and go back to the caller's frame (`Sync::resume`). The contexts Lean code still holds are dropped with the frame's
/// other versions, as a frame of their own would drop them.
pub(super) fn stash_callback<C: Core>(rt: &mut Rt<MetaHost<C>>, caller: FrameVersions<C::Point>) {
    let sync = &mut rt.host.sync;
    let mut versions = std::mem::take(&mut sync.versions);
    sync.held.clear();
    let top = if versions.len() > 1 { versions.pop() } else { None };
    drop(versions);
    if let Some(entry) = top.and_then(|top| chain_entry(rt, top)) {
        rt.host.sync.callbacks.push(entry);
    }
    let sync = &mut rt.host.sync;
    sync.versions = caller.versions;
    sync.held = caller.held;
    sync.depth = caller.depth;
    sync.scanned_revision = None;
}

/// The context `m` (owned), the top version, at the engine's depth when that is deeper: a context of its own as
/// `MetavarContext.incDepth` makes it (Lean code in a rewrite attempt's `withNewMCtxDepth`), a version with the engine's
/// save point now, and the synchronized depth. The top version stays at its depth, which the callbacks after the
/// attempt continue. Also returns the synchronized depth before, which the caller's frame goes back to when the
/// callback ends.
fn at_engine_depth<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Obj<lean::MetavarContext>) -> R<(Obj<lean::MetavarContext>, usize)> {
    let before = rt.host.sync.depth;
    let depth = rt.elab().m.mctx_depth() as usize;
    let current: u32 = nat_of(m.borrow().depth(), "metavariable depth out of range")?;
    let current = current as usize;
    if current >= depth {
        rt.host.sync.depth = depth;
        return Ok((m, before));
    }
    let mut c = m.borrow().copy_ctor().into_mut();
    drop(m);
    c.set_depth(Obj::<lean_rt::view::Nat>::of_u64(depth as u64));
    let c = c.into_obj();
    record_now(rt, c.borrow())?;
    // The native caller has already raised the engine's depth.
    rt.host.sync.depth = depth;
    Ok((c, before))
}

/// The metavariable context of a native simp callback's frame: the newest a callback left that the engine still
/// extends at a depth no deeper than its own (`Chain::newest`), continued, else `initial`'s. Continued, the frame's base
/// is now (a context Lean makes from nothing goes back to this callback's start), with the context's counters, and the
/// context is that one with what the engine added since that the roots reach, at the engine's depth
/// (`at_engine_depth`), as a version of its own. The continued context is no version of the frame: Lean code that kept
/// it gives it as a context made from nothing, as with a frame of its own.
pub fn callback_context<C: Core>(rt: &mut Rt<MetaHost<C>>, roots: &[Expr]) -> R<Obj<lean::MetavarContext>> {
    debug_assert!(rt.host.sync.versions.is_empty(), "a callback's frame starts in a suspended caller's");
    let (el, sync) = rt.host.elab_and_sync();
    let Some(last) = sync.callbacks.newest(&el.m) else { return initial(rt, roots) };
    let last_ctx = last.context();
    let (exprs, levels) = (
        nat_of(last_ctx.mvar_counter(), "metavariable index out of range")?,
        nat_of(last_ctx.lmvar_counter(), "metavariable index out of range")?,
    );
    let last = last.retained();
    let depth = last.depth;
    let empty = rt.host.sync.f.empty_mctx();
    let mut base = with_counters(empty, exprs, levels).into_mut();
    base.set_depth(Obj::<lean_rt::view::Nat>::of_u64(depth as u64));
    let base = base.into_obj();
    let point = rt.elab().m.point();
    let n = rt.elab().m.num_mvars();
    let obj = last.context().to_owned();
    let sync = &mut rt.host.sync;
    sync.depth = depth;
    sync.record(Version { obj: Some(base), point: Some(point), seq: 0, mvars: n, open: IdSet::default(), lmvars: IdSet::default(),
        lopen: IdSet::default(), llog: 0, depth, declared: IdSet::default(), renamed: rt.host.hs.renames() });
    rt.host.sync.versions.push(last);
    rt.host.sync.scanned_revision = None;
    let r = hand_over(rt, obj, roots)?;
    rt.host.sync.versions.remove(1);
    // The frame's synchronized depth ends with it (`stash_callback`).
    Ok(at_engine_depth(rt, r)?.0)
}

/// A native step that Lean code called (`Simp.Methods.discharge?` from a simproc) runs in its caller's context, the
/// top version: stock threads one metavariable context through the caller, the step and the Lean callbacks the step
/// makes. The step's native simp callbacks continue that context, as a callback continues the last one's
/// (`callback_context`): it is the newest of the callback frames' contexts. Returns its `seq`, which the contexts the
/// step's callbacks leave come after (`callback_context_after`).
pub(super) fn continue_caller_in_callbacks<C: Core>(rt: &mut Rt<MetaHost<C>>) -> u64 {
    let top = rt.host.sync.versions.last().expect("the caller's frame").retained();
    let seq = top.seq;
    if let Some(entry) = chain_entry(rt, top) {
        rt.host.sync.callbacks.push(entry);
    }
    seq
}

/// After a step that `continue_caller_in_callbacks` started (the caller's frame cut back to its versions at the
/// call): the newest context the step's callbacks left (after `caller`, the caller's `seq`) that the engine still
/// extends, made the caller's frame's top version. The step's write-back adds to it what the engine did since, so the
/// caller gets what the callbacks' Lean code declared and assigned and has not dropped itself. `None` when no callback
/// left one: the caller's context at the call is the one to add to.
pub(super) fn callback_context_after<C: Core>(rt: &mut Rt<MetaHost<C>>, caller: u64) -> Option<Obj<lean::MetavarContext>> {
    let (el, sync) = rt.host.elab_and_sync();
    let last = sync.callbacks.newest(&el.m).filter(|v| v.seq > caller)?.retained();
    let m = last.context().to_owned();
    sync.continue_version(last);
    Some(m)
}

/// Start a simp run or a nested step of a run. Its callbacks start above the current versions.
pub(super) fn run_entered<C: Core>(rt: &mut Rt<MetaHost<C>>, env: usize) {
    let sync = &mut rt.host.sync;
    let base = sync.versions.len();
    let entry = sync.versions.last().expect("the simp run's entry context").context().to_owned();
    sync.runs.push(RunContext { env, base, entry, chain: Chain::default() });
}

fn run_index<C: Core>(rt: &Rt<MetaHost<C>>, env: usize) -> usize {
    rt.host.sync.runs.iter().rposition(|r| r.env == env).expect("a native simp run's callback context")
}

/// The context run `env` goes on from, its frame cut back to the versions its callbacks start above (owned): the
/// newest a callback left that the engine still extends at a depth no deeper than its own (`Chain::newest`), a version
/// of the frame again (Lean code may restore it); else the context the callbacks start above.
fn run_continued<C: Core>(rt: &mut Rt<MetaHost<C>>, env: usize) -> Obj<lean::MetavarContext> {
    let i = run_index(rt, env);
    let base = rt.host.sync.runs[i].base;
    truncate(rt, base);
    let (el, sync) = rt.host.elab_and_sync();
    let next = sync.runs[i].chain.newest(&el.m).map(|v| v.retained());
    match next {
        Some(last) => {
            let obj = last.context().to_owned();
            sync.continue_version(last);
            obj
        }
        None => sync.runs[i].entry.clone(),
    }
}

/// The metavariable context a callback of run `env` runs in: the context the run goes on from (`run_continued`) with
/// what the engine added since that `roots` reach, at the engine's depth (`at_engine_depth`); and the synchronized
/// depth to go back to when it ends (`run_callback_left`).
pub(super) fn run_callback_context<C: Core>(rt: &mut Rt<MetaHost<C>>, env: usize, roots: &[Expr]) -> R<(Obj<lean::MetavarContext>, CallbackCheckpoint)> {
    let m = run_continued(rt, env);
    let r = hand_over(rt, m, roots)?;
    let (r, depth) = at_engine_depth(rt, r)?;
    let seq = rt.host.sync.versions.last().expect("the callback's entry context").seq;
    Ok((r, CallbackCheckpoint { depth, seq }))
}

/// Resume the enclosing depth and retain changes to the callback's Lean context for later callbacks.
pub(super) fn run_callback_left<C: Core>(rt: &mut Rt<MetaHost<C>>, env: usize, entry: CallbackCheckpoint, synced: bool) {
    rt.host.sync.depth = entry.depth;
    let top = rt.host.sync.versions.last().expect("the callback's context");
    // Metavariables projected for the callback's arguments are local to that call. An unchanged context
    // has no Lean state to carry to the next callback.
    if synced && top.seq != entry.seq && let Some(version) = chain_entry(rt, top.retained()) {
        let i = run_index(rt, env);
        rt.host.sync.runs[i].chain.push(version);
    }
}

/// Run `env` ends: the context its caller's write-back adds to (owned), as `run_continued`.
pub(super) fn run_left<C: Core>(rt: &mut Rt<MetaHost<C>>, env: usize) -> Obj<lean::MetavarContext> {
    let m = run_continued(rt, env);
    run_dropped(rt, env);
    m
}

/// A callback frame of its own ends with run `env` (a native simp tactic's callback, `native_callback`), which
/// `stash_callback` continues.
pub(super) fn run_dropped<C: Core>(rt: &mut Rt<MetaHost<C>>, env: usize) {
    rt.host.sync.runs.remove(run_index(rt, env));
}

/// The engine's metavariable state as a Lean `MetavarContext`, made the first version.
pub fn initial<C: Core>(rt: &mut Rt<MetaHost<C>>, roots: &[Expr]) -> R<Obj<lean::MetavarContext>> {
    let m = record_base(rt)?;
    write_back(rt, m, roots)
}

/// Record the engine's current state as a base version: an empty Lean context that the engine's metavariables are
/// not in. Returns that context (owned).
pub(super) fn record_base<C: Core>(rt: &mut Rt<MetaHost<C>>) -> R<Obj<lean::MetavarContext>> {
    // Each saved base has an identity of its own, even at depth zero with both counters zero.
    let m = empty_context(rt)?.into_mut().into_obj();
    let depth: u32 = nat_of(m.borrow().depth(), "metavariable depth out of range")?;
    let depth = depth as usize;
    rt.host.sync.depth = depth;
    let n = rt.elab().m.num_mvars();
    let point = rt.elab().m.point();
    // A version that declares nothing: the write-back adds what Lean's terms reach.
    let retained = m.clone();
    rt.host.sync.record(Version { obj: Some(retained), point: Some(point), seq: 0, mvars: n, open: IdSet::default(), lmvars: IdSet::default(), lopen: IdSet::default(), llog: 0, depth, declared: IdSet::default(), renamed: rt.host.hs.renames() });
    rt.host.sync.scanned_revision = None;
    Ok(m)
}

/// The engine's metavariables Lean code reaches from `roots` and from the values of `fresh` (new assignments):
/// through occurrences, assignments, types, local contexts and delayed assignments.
fn reachable<C: Core>(rt: &mut Rt<MetaHost<C>>, roots: &[Expr], fresh: &[u32]) -> (FxHashSet<u32>, FxHashSet<u32>) {
    let version = rt.host.sync.versions.last().expect("synchronized context");
    let (known, declared) = (version.mvars, version.declared.clone());
    crate::meta::projection::reachable(&mut rt.elab().m, roots.to_vec(), fresh, |j| {
        j as usize >= known || skipped(known, &declared, j)
    })
}

/// Add to `m` (consumed) the engine's universe metavariables Lean code has seen (those with Lean names) since
/// the version, and the assignments of those it declares without one.
/// `MVarId` and `LMVarId` keys: the name, hashed as their derived `Hashable` (`mixHash 0 (hash name)`).
struct IdKeys;
impl super::phm::Keys<lean::Name> for IdKeys {
    type Error = std::convert::Infallible;
    fn hash(&mut self, key: Ref<lean::Name>) -> Result<u64, Self::Error> { Ok(lean_rt::name::mix_hash(0, lean_rt::name::name_hash(key.erase()))) }
    fn equal(&mut self, a: Ref<lean::Name>, b: Ref<lean::Name>) -> Result<bool, Self::Error> { Ok(lean_rt::name::name_eq(a.erase(), b.erase())) }
}

/// `Name` keys (`userNames`).
struct NameKeys;
impl super::phm::Keys<lean::Name> for NameKeys {
    type Error = std::convert::Infallible;
    fn hash(&mut self, key: Ref<lean::Name>) -> Result<u64, Self::Error> { Ok(lean_rt::name::name_hash(key.erase())) }
    fn equal(&mut self, a: Ref<lean::Name>, b: Ref<lean::Name>) -> Result<bool, Self::Error> { Ok(lean_rt::name::name_eq(a.erase(), b.erase())) }
}

fn insert_map<K, V, S: super::phm::Keys<K, Error = std::convert::Infallible>>(
    map: Obj<lean::PersistentHashMap<K, V>>, mut keys: S, key: Obj<K>, value: Obj<V>,
) -> Obj<lean::PersistentHashMap<K, V>> {
    let hash = keys.hash(key.borrow()).unwrap();
    super::phm::phm_insert(&mut keys, map, hash, 1, key, value).unwrap()
}

/// Declare `id` (borrowed) in `m` (owned) by `decl`.
pub(super) fn add_decl_of(m: Obj<lean::MetavarContext>, id: Ref<'_, lean::Name>, decl: Obj<lean::MetavarDecl>) -> Obj<lean::MetavarContext> {
    let mut m = m.into_mut();
    m.update_decls(|map| insert_map(map, IdKeys, id.to_owned(), decl));
    m.into_obj()
}

/// Assign universe metavariable `id` (borrowed) in `m` (owned).
pub(super) fn assign_level(m: Obj<lean::MetavarContext>, id: Ref<'_, lean::Name>, value: Obj<lean::Level>) -> Obj<lean::MetavarContext> {
    let mut m = m.into_mut();
    m.update_l_assignment(|map| insert_map(map, IdKeys, id.to_owned(), value));
    m.into_obj()
}

/// Assign metavariable `id` (borrowed) in `m` (owned).
pub(super) fn assign_expr(m: Obj<lean::MetavarContext>, id: Ref<'_, lean::Name>, value: Obj<lean::Expr>) -> Obj<lean::MetavarContext> {
    let mut m = m.into_mut();
    m.update_e_assignment(|map| insert_map(map, IdKeys, id.to_owned(), value));
    m.into_obj()
}

/// Delay-assign metavariable `id` (borrowed) in `m` (owned).
pub(super) fn assign_delayed(m: Obj<lean::MetavarContext>, id: Ref<'_, lean::Name>, value: Obj<lean::DelayedMetavarAssignment>) -> Obj<lean::MetavarContext> {
    let mut m = m.into_mut();
    m.update_d_assignment(|map| insert_map(map, IdKeys, id.to_owned(), value));
    m.into_obj()
}

/// Erase the binding of `id` (borrowed) from `field` of `m` (owned).
pub(super) fn erase_field(m: Obj<lean::MetavarContext>, field: usize, id: Ref<'_, lean::Name>) -> Obj<lean::MetavarContext> {
    let mut m = m.into_mut();
    let hash = IdKeys.hash(id).unwrap();
    match field {
        mctx::LDECLS => { m.update_l_decls(|map| super::phm::phm_erase(&mut IdKeys, map, hash, id).unwrap()); }
        mctx::DECLS => { m.update_decls(|map| super::phm::phm_erase(&mut IdKeys, map, hash, id).unwrap()); }
        mctx::LASSIGNMENT => { m.update_l_assignment(|map| super::phm::phm_erase(&mut IdKeys, map, hash, id).unwrap()); }
        mctx::EASSIGNMENT => { m.update_e_assignment(|map| super::phm::phm_erase(&mut IdKeys, map, hash, id).unwrap()); }
        mctx::DASSIGNMENT => { m.update_d_assignment(|map| super::phm::phm_erase(&mut IdKeys, map, hash, id).unwrap()); }
        _ => panic!("a metavariable map field"),
    }
    m.into_obj()
}

pub(super) fn add_user_name(m: Obj<lean::MetavarContext>, user_name: Obj<lean::Name>, id: Ref<'_, lean::Name>) -> Obj<lean::MetavarContext> {
    let mut m = m.into_mut();
    m.update_user_names(|map| insert_map(map, NameKeys, user_name, id.to_owned()));
    m.into_obj()
}

/// Use the user-name table of `source` in `m` (owned).
pub(super) fn with_user_names(m: Obj<lean::MetavarContext>, source: Ref<'_, lean::MetavarContext>) -> Obj<lean::MetavarContext> {
    let mut m = m.into_mut();
    m.set_user_names(source.user_names().to_owned());
    m.into_obj()
}

pub(super) fn with_depth(m: Obj<lean::MetavarContext>, depth: u32) -> Obj<lean::MetavarContext> {
    if m.borrow().depth().to_machine::<u32>() == Some(depth) { return m; }
    let mut m = m.into_mut();
    m.set_depth(Obj::<lean_rt::view::Nat>::of_u64(depth as u64));
    m.into_obj()
}

/// Insert the level declaration of `id` (borrowed) into `m` (owned) at its original depth and index.
pub(super) fn add_level_decl(m: Obj<lean::MetavarContext>, id: Ref<'_, lean::Name>, depth: u32, index: usize) -> Obj<lean::MetavarContext> {
    let mut m = m.into_mut();
    let decl = Obj::ctor(0, [Obj::<lean_rt::view::Nat>::of_u64(depth as u64).erase(), Obj::<lean_rt::view::Nat>::of_u64(index as u64).erase()], 0);
    m.update_l_decls(|map| insert_map(map, IdKeys, id.to_owned(), decl));
    m.into_obj()
}

/// Insert the expression declaration at its original depth and index. Consumes the context and
/// declaration fields, borrowing only the metavariable ID.
/// `MetavarDecl.numScopeArgs` of Lean declaration `d`: how many arguments of the metavariable's applications come
/// from `elimMVarDeps`, which `isDefEqMVarSelf`'s constant approximation needs.
fn num_scope_args(d: Ref<'_, lean::MetavarDecl>) -> R<u32> {
    small(d.num_scope_args(), "metavariable scope argument count out of range")
}

/// Natural number `n`, which `message` names when it is out of `T`'s range.
fn small<T: TryFrom<u64>>(n: Ref<'_, Nat>, message: &str) -> R<T> {
    n.to_machine().ok_or_else(|| Trap(message.into()))
}

/// Declare `id` (borrowed) in `m` (owned) by `decl`, its user name in the user-name table.
pub(super) fn add_expr_decl(m: Obj<lean::MetavarContext>, id: Ref<'_, lean::Name>, decl: Obj<lean::MetavarDecl>) -> Obj<lean::MetavarContext> {
    let name = decl.borrow().user_name();
    let for_table = (!name.is_scalar()).then(|| name.to_owned());
    let m = add_decl_of(m, id, decl);
    match for_table {
        Some(name) => add_user_name(m, name, id),
        None => m,
    }
}

/// `MetavarDecl` of its parts.
#[allow(clippy::too_many_arguments)]
pub(super) fn expr_decl(user_name: Obj<lean::Name>, lctx: Obj<lean::LocalContext>, insts: Obj<lean_rt::view::Array<lean::LocalInstance>>,
    ty: Obj<lean::Expr>, kind: u8, num_scope_args: usize, depth: u32, index: usize) -> Obj<lean::MetavarDecl> {
    let nat = |n: usize| Obj::<lean_rt::view::Nat>::small(n);
    Obj::<lean::MetavarDecl>::new(user_name, lctx, ty, nat(depth as usize), insts, kind, nat(num_scope_args), nat(index))
}

/// Declare the universe metavariables named since the version `v` describes, at indices from the context's universe
/// counter `counter`, and write the assignments of `check`, its open ones assigned since, and of those named.
fn add_levels<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Obj<lean::MetavarContext>, v: (IdSet, IdSet, usize), mut check: Vec<u32>, counter: &mut usize,
    written: &mut LevelWrites) -> R<(Obj<lean::MetavarContext>, IdSet, IdSet, usize)> {
    let (mut m, (mut lmvars, mut lopen, mut llog)) = (m, v);
    // Assigned values may name further universe metavariables, which the log then lists.
    loop {
        while llog < rt.host.hs.named_levels.log.len() {
            let i = rt.host.hs.named_levels.log[llog];
            llog += 1;
            if lmvars.insert(i) {
                let depth = rt.elab().m.lmvar_depth(i);
                let index = rt.host.sync.level_indices.declare(i, counter);
                let name = super::handles::lmvar_name(&mut rt.host, i);
                m = add_level_decl(m, name.borrow(), depth, index);
                written.declared.push((i, depth));
                lopen.insert(i);
                check.push(i);
            }
        }
        if check.is_empty() {
            return Ok((m, lmvars, lopen, llog));
        }
        for i in std::mem::take(&mut check) {
            if let Some(l) = rt.elab().m.lassignment(i) {
                let name = super::handles::lmvar_name(&mut rt.host, i);
                let mut todo = vec![l];
                let mut seen = FxHashSet::default();
                while let Some(u) = todo.pop() {
                    if !rt.elab().m.st_ref().lv.has_mvar(u) || !seen.insert(u) { continue; }
                    match rt.elab().m.st_ref().lv.get(u) {
                        LNode::MVar(j) => { super::handles::lmvar_name(&mut rt.host, j); }
                        LNode::Succ(u) => todo.push(u),
                        LNode::Max(a, b) | LNode::IMax(a, b) => todo.extend([a, b]),
                        _ => {}
                    }
                }
                let v = super::handles::level(&mut rt.host, l);
                m = assign_level(m, name.borrow(), v);
                written.assigned.push((i, l));
                lopen.remove(&i);
            }
        }
    }
}

/// The universe declarations and assignments [`add_levels`] writes.
#[derive(Default)]
struct LevelWrites {
    declared: Vec<(u32, u32)>,
    assigned: Vec<(u32, crate::level::Level)>,
}

/// Start a write-back from version `seq`'s context `m` (consumed), whose universe maps are the version's (`v` its
/// universe metavariables, `fresh` its open ones assigned since), from the universe metavariables the last write-back
/// from the version added ([`LevelExtension`]), when the engine still has what it wrote.
fn continue_levels<C: Core>(rt: &mut Rt<MetaHost<C>>, seq: u64, m: Obj<lean::MetavarContext>, v: (IdSet, IdSet, usize), fresh: Vec<u32>,
    counter: &mut usize, written: &mut LevelWrites) -> (Obj<lean::MetavarContext>, (IdSet, IdSet, usize), Vec<u32>) {
    let base = level_maps(m.borrow());
    let logged = rt.host.hs.named_levels.log.len();
    let (el, sync) = rt.host.elab_and_sync();
    let Some(x) = sync.level_extensions.get(&seq) else { return (m, v, fresh) };
    let holds = x.base == base && x.llog <= logged
        && x.assigned.iter().all(|&(i, l)| el.m.lassignment(i) == Some(l))
        && x.declared.iter().all(|&(i, d)| el.m.lmvar_depth(i) == d);
    if !holds { return (m, v, fresh) }
    // Its open universe metavariables the engine has assigned since are written now.
    let fresh: Vec<u32> = x.lopen.iter().filter(|&i| el.m.lassignment(i).is_some()).collect();
    *counter = (*counter).max(x.lcounter);
    written.declared.extend_from_slice(&x.declared);
    written.assigned.extend_from_slice(&x.assigned);
    let mut m = m.into_mut();
    m.set_l_decls(unsafe { x.l_decls.clone().cast() });
    m.set_l_assignment(unsafe { x.l_assignment.clone().cast() });
    ((m.into_obj()), (x.lmvars.clone(), x.lopen.clone(), x.llog), fresh)
}

/// Add engine metavariable `i`'s delayed assignment to `m` (consumed): `{ fvars, mvarIdPending }`.
fn add_delayed<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Obj<lean::MetavarContext>, i: u32) -> R<Obj<lean::MetavarContext>> {
    let d = rt.elab().m.delayed(i).unwrap().clone();
    add_delayed_value(rt, m, i, &d)
}

fn add_delayed_value<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Obj<lean::MetavarContext>, i: u32, d: &crate::meta::Delayed) -> R<Obj<lean::MetavarContext>> {
    let xs: Vec<_> = d.fvars.iter().map(|&x| {
        let e = rt.elab().m.st().fvar(x);
        super::boundary::lean_expr(&mut rt.host, e)
    }).collect();
    let pending = mvar_name(&mut rt.host, d.pending);
    let name = mvar_name(&mut rt.host, i);
    let da = Obj::<lean::DelayedMetavarAssignment>::new(Obj::array_of(xs.into_iter()), pending);
    Ok(assign_delayed(m, name.borrow(), da))
}

/// Add engine metavariable `i`'s declaration to `m` (consumed) at `index`.
fn add_decl<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Obj<lean::MetavarContext>, i: u32, index: usize) -> R<Obj<lean::MetavarContext>> {
    let d = rt.elab().m.mdecl(i).clone();
    add_captured_decl(rt, m, i, &d, index)
}

fn add_captured_decl<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Obj<lean::MetavarContext>, i: u32, d: &crate::meta::MVarDecl, index: usize) -> R<Obj<lean::MetavarContext>> {
    let name = mvar_name(&mut rt.host, i);
    let un = super::syntax::lean_name_owned(&mut rt.host, d.user_name);
    let lctx = lean_lctx(rt, d.lctx)?;
    let insts = lean_insts(rt, d.lctx)?;
    let ty = super::boundary::lean_expr(&mut rt.host, d.ty);
    let decl = expr_decl(un, lctx, insts, ty, kind_byte(d.kind) as u8, d.num_scope_args as usize, d.depth, index);
    Ok(add_expr_decl(m, name.borrow(), decl))
}

/// The entries of map `new` that map `old` lacks or maps to another value (keys are names, with `old`'s value, held:
/// its version may be restored before the entry is read); `removed` when `old` has keys `new` lacks.
fn phm_added<'m, V>(old: Ref<'_, PhmNode<lean::Name, V>>, new: Ref<'m, PhmNode<lean::Name, V>>, out: &mut Vec<Change<'m, V>>, removed: &mut bool) {
    let mut changes = Vec::new();
    super::phm::phm_diff(Some(old), new, &|x, y| x.eq(y), &mut changes, removed);
    out.extend(changes.into_iter().map(|(k, v, o)| (k, v, o.map(Ref::to_owned))));
}

/// Whether metavariable declaration `d` of engine metavariable `j` declares one of another type: a context
/// that starts over from an earlier one can reuse both a name and its declaration index.
fn retyped<C: Core>(rt: &mut Rt<MetaHost<C>>, j: u32, old: Ref<'_, lean::MetavarDecl>, d: Ref<'_, lean::MetavarDecl>, moved: &FxHashMap<Expr, Expr>) -> R<bool> {
    if old.type_().same(d.type_()) {
        return Ok(false);
    }
    let ctx = rt.elab().m.mdecl(j).lctx;
    let ty = to_expr_moved(rt, ctx, d.type_().erase(), moved)?;
    let m = &mut rt.elab().m;
    let a = m.mdecl(j).ty;
    let (a, b) = (m.instantiate_mvars(a), m.instantiate_mvars(ty));
    Ok(a != b)
}

/// The store term of `o` with the metavariables `moved` maps replaced: terms made through a name before this
/// synchronization gave it a metavariable of its own.
fn to_expr_moved<C: Core>(rt: &mut Rt<MetaHost<C>>, ctx: Ctx, o: Ref<'_>, moved: &FxHashMap<Expr, Expr>) -> R<Expr> {
    let e = to_expr(&mut rt.host, o)?;
    let e = rt.elab().m.fvars_in_context(ctx, e);
    if moved.is_empty() {
        return Ok(e);
    }
    Ok(rt.elab().m.st().replace(e, &mut |st, sub, _| match st.get(sub) {
        E::MVar(_) => moved.get(&sub).copied(),
        _ => None,
    }))
}

/// Field `i` of `o`, a natural number.
fn nat_field(o: Ref<'_>, i: usize) -> R<Ref<'_, Nat>> {
    o.field(i).downcast::<Nat>().map_err(Trap)
}

fn meta_depth(n: Ref<'_, Nat>) -> R<u32> {
    small(n, "metavariable depth out of range")
}

fn meta_index(n: Ref<'_, Nat>) -> R<usize> {
    small(n, "metavariable index out of range")
}

/// Put the engine at the synchronized depth `d`.
fn set_depth<C: Core>(rt: &mut Rt<MetaHost<C>>, d: usize) {
    while rt.host.sync.depth < d {
        rt.elab().m.enter_depth();
        rt.host.sync.depth += 1;
    }
    while rt.host.sync.depth > d {
        rt.elab().m.exit_depth();
        rt.host.sync.depth -= 1;
    }
}

/// Restore a version's engine state, depth and names, including after an interrupted synchronization.
/// The later versions leave the path.
pub fn restore_version<C: Core>(rt: &mut Rt<MetaHost<C>>, i: usize) {
    rt.host.sync.release_above(i + 1);
    enter_version(rt, i);
}

/// Return to the frame's base as its Lean code ends, dropping the other versions.
pub fn restore_base<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    let sync = &mut rt.host.sync;
    sync.versions.truncate(1);
    sync.held.clear();
    enter_version(rt, 0);
}

/// Restore a held version, which becomes the current one: the versions after those synchronized before it leave the
/// path.
fn restore_held<C: Core>(rt: &mut Rt<MetaHost<C>>, v: Version<C::Point>) {
    let sync = &mut rt.host.sync;
    let keep = sync.versions.partition_point(|w| w.seq < v.seq);
    sync.release_above(keep);
    sync.versions.push(v);
    let i = sync.versions.len() - 1;
    enter_version(rt, i);
}

/// Bring the engine, the depth and the names to version `i`, the last of the path.
/// `MetavarContext` restores (`Meta.setMCtx`, `Meta.SavedState.restore`, `base_of`) do not touch
/// `Term.State`: native term state follows Lean's `Term.State` versions in `boundary::TermStates`.
fn enter_version<C: Core>(rt: &mut Rt<MetaHost<C>>, i: usize) {
    let v = &rt.host.sync.versions[i];
    let (point, depth, renamed) = (v.point.clone().expect("a live synchronized context"), v.depth, v.renamed.clone());
    if rt.elab().m.goto_point(&point) {
        // The trail holds its state again: a point on it restores it without replaying.
        let point = rt.elab().m.point();
        rt.host.sync.versions[i].point = Some(point);
    }
    set_depth(rt, depth);
    rt.host.hs.rename_to(&renamed);
    rt.host.sync.scanned_revision = None;
}

/// The metavariable context and postponed constraints are separate fields of Meta.State.
fn with_postponed<C: Core, T>(rt: &mut Rt<MetaHost<C>>, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> T) -> T {
    let postponed = rt.elab().m.replace_postponed_levels(Vec::new());
    let r = f(rt);
    rt.elab().m.replace_postponed_levels(postponed);
    r
}

/// What a metavariable context adds to a version's: the entries of its maps the version lacks or maps otherwise.
/// An entry a metavariable context adds to a version's: its name, its value and the version's value, if any.
type Change<'m, V> = (Ref<'m, lean::Name>, Ref<'m, V>, Option<Obj<V>>);

struct Added<'m> {
    decls: Vec<Change<'m, lean::MetavarDecl>>,
    assigns: Vec<Change<'m, lean::Expr>>,
    delayed: Vec<Change<'m, lean::DelayedMetavarAssignment>>,
    /// `{ depth, index }` of a universe metavariable.
    ldecls: Vec<Change<'m, Any>>,
    lassigns: Vec<Change<'m, lean::Level>>,
}

/// Whether context `m` is a context made from nothing: its counters at zero and its maps empty. Every declaration
/// counts, so a context with a nonzero counter is decided at once, and a non-empty map at its first entry.
fn is_empty(m: Ref<'_, lean::MetavarContext>) -> bool {
    use super::phm::phm_empty as none;
    m.mvar_counter().to_machine::<u64>() == Some(0) && m.lmvar_counter().to_machine::<u64>() == Some(0)
        && none(m.decls()) && none(m.e_assignment()) && none(m.d_assignment()) && none(m.l_decls()) && none(m.l_assignment())
}

/// What `m` adds to the version context `base`, when `m` extends it: it has every entry `base` has.
fn extension<'m>(base: Ref<'_, lean::MetavarContext>, m: Ref<'m, lean::MetavarContext>) -> Option<Added<'m>> {
    let mut a = Added { decls: Vec::new(), assigns: Vec::new(), delayed: Vec::new(), ldecls: Vec::new(), lassigns: Vec::new() };
    let mut removed = false;
    phm_added(base.decls(), m.decls(), &mut a.decls, &mut removed);
    phm_added(base.e_assignment(), m.e_assignment(), &mut a.assigns, &mut removed);
    phm_added(base.d_assignment(), m.d_assignment(), &mut a.delayed, &mut removed);
    phm_added(base.l_decls(), m.l_decls(), &mut a.ldecls, &mut removed);
    phm_added(base.l_assignment(), m.l_assignment(), &mut a.lassigns, &mut removed);
    (!removed).then_some(a)
}

impl Added<'_> {
    /// Whether it gives a metavariable the version assigns another value.
    fn reassigns(&self) -> bool {
        self.assigns.iter().any(|c| c.2.is_some()) || self.delayed.iter().any(|c| c.2.is_some()) || self.lassigns.iter().any(|c| c.2.is_some())
    }
}

/// The version `m` (borrowed) continues from, and what `m` adds to it. Lean's assignments only grow along a branch,
/// and the engine's state at a version holds what follows from its assignments (assignments that `instantiateMVars`
/// compressed, which write-back leaves out of Lean's contexts): a context that assigns a metavariable a version
/// assigns another value is of a sibling branch (or Lean code assigned the metavariable again), so it continues from
/// a version whose assignments it keeps. That is the newest such one on the path after the frame's empty base, which
/// the caller restores; else the newest such held one, restored here; else the frame's base, restored here for a
/// context that extends a later version, and kept for a context made from nothing, which extends only the base.
fn base_of<'m, C: Core>(rt: &mut Rt<MetaHost<C>>, m: Ref<'m, lean::MetavarContext>, top: usize) -> Option<(usize, Added<'m>)> {
    let mut sibling = false;
    for i in (1..=top).rev() {
        let Some(base) = rt.host.sync.versions[i].obj.as_ref() else { continue };
        // Every context extends an empty one: only the frame's base stands for a context made from nothing.
        if is_empty(base.borrow()) { continue; }
        let Some(a) = extension(base.borrow(), m) else { continue };
        if !a.reassigns() {
            return Some((i, a));
        }
        sibling = true;
    }
    let root = extension(rt.host.sync.versions[0].context(), m)?;
    if !sibling {
        return Some((0, root));
    }
    let mut held: Vec<(u64, usize)> = rt.host.sync.held.iter().map(|(&k, v)| (v.seq, k)).collect();
    held.sort_unstable_by(|a, b| b.cmp(a));
    for (_, k) in held {
        if let Some(a) = extension(rt.host.sync.held[&k].context(), m)
            && !a.reassigns()
        {
            let v = rt.host.sync.held.remove(&k).expect("a held version");
            with_postponed(rt, |rt| restore_held(rt, v));
            return Some((rt.host.sync.versions.len() - 1, a));
        }
    }
    with_postponed(rt, |rt| restore_version(rt, 0));
    Some((0, root))
}

/// Lean declaration `d`'s context, type (with the metavariables `moved` maps replaced), user name and kind.
fn declared_as<C: Core>(rt: &mut Rt<MetaHost<C>>, d: Ref<'_, lean::MetavarDecl>, moved: &FxHashMap<Expr, Expr>) -> R<(Ctx, Expr, crate::name::Name, MKind)> {
    let c = to_ctx(rt, d.lctx().erase())?;
    let ty = to_expr_moved(rt, c, d.type_().erase(), moved)?;
    let user_name = native_name_ref(&mut rt.host, d.user_name());
    Ok((c, ty, user_name, kind_of(d.kind())))
}

/// Bring the engine in line with Lean's metavariable context `m` (borrowed).
pub fn sync<C: Core>(rt: &mut Rt<MetaHost<C>>, m: O) -> R<()> {
    if rt.profile.is_none() { return sync_go(rt, m); }
    let t = crate::instr::count();
    let r = sync_go(rt, m);
    rt.host.sync_instr += crate::instr::count() - t;
    r
}

fn sync_go<C: Core>(rt: &mut Rt<MetaHost<C>>, m: O) -> R<()> {
    // SAFETY: the caller's borrowed context, alive through the synchronization.
    let mc: Ref<'_, lean::MetavarContext> = unsafe { Ref::from_raw(m).cast() };
    {
        let counter = meta_index(mc.mvar_counter())?;
        let lcounter = meta_index(mc.lmvar_counter())?;
        let sync = &mut rt.host.sync;
        sync.expr_indices.next = sync.expr_indices.next.max(counter);
        sync.level_indices.next = sync.level_indices.next.max(lcounter);
    }
    // Every context Lean code synchronizes extends a version: a native frame's base, or a task's (`switch_task`). A
    // program's own Lean code (its `main` running MetaM, as stock's metadata exporter does) runs outside every native
    // frame: its contexts, made from nothing, extend a base recorded for it as a frame's is.
    if rt.host.sync.versions.is_empty() {
        if !super::running_program() {
            return trap("Lean code synchronized a metavariable context outside any native frame or task");
        }
        drop(record_base(rt)?);
    }
    let top = rt.host.sync.versions.len() - 1;
    if rt.host.sync.versions[top].raw() == m {
        return Ok(());
    }
    if let Some(i) = rt.host.sync.versions.iter().rposition(|v| v.obj.as_ref().is_some_and(|o| o.borrow().raw() == m)) {
        if rt.trace_frames {
            eprintln!("[sync] restore version {i} of {top}");
        }
        // A context Lean restored.
        with_postponed(rt, |rt| restore_version(rt, i));
        return Ok(());
    }
    if let Some(v) = rt.host.sync.held.remove(&(m as usize)) {
        if rt.trace_frames {
            eprintln!("[sync] restore a held version ({} others held)", rt.host.sync.held.len());
        }
        // A context Lean held while it went back to an earlier one.
        with_postponed(rt, |rt| restore_held(rt, v));
        return Ok(());
    }
    let Some((i, added)) = base_of(rt, mc, top) else {
        return trap("a metavariable context that extends none synchronized before");
    };
    let Added { decls, ldecls, assigns, delayed, lassigns } = added;
    let depth = meta_depth(mc.depth())? as usize;
    // A declaration's type may mention an earlier metavariable.
    let mut expr_decls = decls.iter().map(|(k, d, old)| Ok((*k, *d, old.as_ref().map(Obj::borrow), meta_index(d.index_())?, meta_depth(d.depth())?)))
        .collect::<R<Vec<_>>>()?;
    expr_decls.sort_by_key(|&(_, _, _, index, _)| index);
    let level_decls = ldecls.iter().map(|&(k, d, _)| Ok((k, meta_index(nat_field(d, 1)?)?, meta_depth(nat_field(d, 0)?)?)))
        .collect::<R<Vec<_>>>()?;
    // A context Lean made from nothing (an independent `MetaM` run: a realization's, LazyDiscrTree's indexer's)
    // extends only the frame's empty base. It is a branch of its own: the engine keeps the state the later
    // versions have, which the contexts Lean still holds go back to, and the branch is the newest version. A
    // context that extends only the base and declares the engine's metavariables is no such run: another frame wrote
    // it (a message's context, formatted after that frame ended), and it does not keep what the later versions
    // assigned them, so it continues from the base.
    let top = rt.host.sync.versions.len() - 1;
    let names_engine = |hs: &super::handles::Handles| {
        decls.iter().any(|(k, _, _)| hs.mvar_bindings().contains_key(&NameKey::of(*k)))
            || ldecls.iter().any(|(k, _, _)| hs.lmvar_bindings().contains_key(&NameKey::of(*k)))
    };
    if i < top && (i != 0 || names_engine(&rt.host.hs)) {
        with_postponed(rt, |rt| restore_version(rt, i));
    }
    let mut open = rt.host.sync.versions[i].open.clone();
    let (mut lmvars, mut lopen, llog) = {
        let v = &rt.host.sync.versions[i];
        (v.lmvars.clone(), v.lopen.clone(), v.llog)
    };
    // The engine keeps the declarations of metavariables made after the base version, which Lean lacks; those the
    // synchronization makes are Lean's.
    let mut declared = rt.host.sync.versions[i].declared.clone();
    let made_from = rt.elab().m.num_mvars();
    set_depth(rt, depth);
    if rt.trace_frames {
        eprintln!("[sync] base {i} of {top}: {} decls, {} assignments, {} universe decls, {} universe assignments, depth {depth}", expr_decls.len(), assigns.len(), level_decls.len(), lassigns.len());
    }
    for (key, index, lean_depth) in level_decls {
        let k = key.raw();
        if let Some(&j) = rt.host.hs.lmvar_bindings().get(&NameKey(k)) {
            let engine = &mut rt.elab().m;
            if engine.lmvar_depth(j) == lean_depth || engine.lassignment(j).is_none() {
                if engine.lmvar_depth(j) != lean_depth {
                    engine.redeclare_lmvar(j, lean_depth);
                }
                // The native caller may have assigned this universe since Lean captured the declaration.
                let binding = super::phm::id_value(mc.l_assignment(), key);
                let value = binding.map(|v| super::handles::to_level(&mut rt.host, v.erase())).transpose()?;
                rt.elab().m.set_level_assignment(j, value);
                rt.host.sync.level_indices.set(j, index);
                lmvars.insert(j);
                if value.is_some() { lopen.remove(&j); } else { lopen.insert(j); }
                continue;
            }
        }
        // A universe metavariable is its name, as an expression metavariable is: a name a restore retired keeps its
        // engine universe metavariable, which the engine's terms made through the name mention, declared anew.
        if let Some(j) = rt.host.hs.retired_lmvar(k)
            && rt.elab().m.lassignment(j).is_none()
        {
            if rt.elab().m.lmvar_depth(j) != lean_depth {
                rt.elab().m.redeclare_lmvar(j, lean_depth);
            }
            rt.host.hs.retain_variable_name(key.erase());
            rt.host.hs.lmvar_name.insert(j, k);
            rt.host.sync.level_indices.set(j, index);
            rt.host.hs.bind_lean_mvar(k, j, true);
            lmvars.insert(j);
            lopen.insert(j);
            continue;
        }
        let lean_name = super::syntax::native_name(&mut rt.host, k);
        let order = super::handles::lmvar_order(&mut rt.host, lean_name);
        set_depth(rt, lean_depth as usize);
        let l = rt.elab().m.new_lean_lmvar(order);
        set_depth(rt, depth);
        let j = match rt.elab().m.st_ref().lv.get(l) {
            crate::level::LNode::MVar(j) => j,
            _ => unreachable!(),
        };
        rt.host.hs.retain_variable_name(key.erase());
        rt.host.hs.lmvar_name.insert(j, k);
        rt.host.hs.named_levels.seen.insert(j);
        rt.host.sync.level_indices.set(j, index);
        rt.host.hs.bind_lean_mvar(k, j, true);
        lmvars.insert(j);
        lopen.insert(j);
    }
    for (k, v, _) in lassigns {
        let Some(&j) = rt.host.hs.lmvar_bindings().get(&NameKey::of(k)) else {
            return trap(format!("assignment of unknown universe metavariable {}", k.to_string()));
        };
        let v = super::handles::to_level(&mut rt.host, v.erase())?;
        if rt.elab().m.lassignment(j) != Some(v) {
            rt.elab().m.lassign_set(j, v);
        }
        lopen.remove(&j);
    }
    // Engine metavariables of names declared anew, and theirs now.
    let mut moved: FxHashMap<Expr, Expr> = FxHashMap::default();
    for (key, d, old, lean_index, mdepth) in expr_decls {
        let k = key.raw();
        let before = rt.host.hs.mvar_bindings().get(&NameKey(k)).copied();
        let undeclared = before.is_some_and(|j| !rt.elab().m.mdecl(j).declared());
        if let Some(j) = before
            && let Some(old) = old
            && !undeclared
            && old.index_().same(d.index_())
            && !retyped(rt, j, old, d, &moved)?
        {
            let md = rt.elab().m.mdecl(j).clone();
            let same_ctx = old.lctx().same(d.lctx());
            let ctx = if same_ctx { md.lctx } else { to_ctx(rt, d.lctx().erase())? };
            let ty = if ctx == md.lctx && old.type_().same(d.type_()) {
                md.ty
            } else {
                to_expr_moved(rt, ctx, d.type_().erase(), &moved)?
            };
            let user_name = native_name_ref(&mut rt.host, d.user_name());
            let kind = kind_of(d.kind());
            if (ctx, ty, user_name, kind, mdepth) != (md.lctx, md.ty, md.user_name, md.kind, md.depth) {
                rt.elab().m.redeclare_mvar(j, ty, ctx, kind, mdepth, user_name);
            }
            rt.elab().m.set_num_scope_args(j, num_scope_args(d)?);
            continue;
        }
        // Declared in place: a metavariable Lean's terms mentioned before its declaration reached the engine, one
        // of the engine's names (only the engine makes them; the type Lean has may be the engine's under other
        // assignments, from a context the engine wrote back to before), and the declaration the engine
        // metavariable was made for entering a context again (its `index`; a context Lean restored, as
        // gcongr's `setMCtx`, then extended). A new declaration must enter the write-back set, and any
        // assignment of its name's previous binding stays with that binding.
        if let Some(j) = before
            && (old.is_some() || (rt.elab().m.assignment(j).is_none() && rt.elab().m.delayed(j).is_none()))
            && (undeclared || rt.host.hs.generated_mvar_name(j, key.erase()) || rt.host.sync.expr_indices.get(j) == Some(lean_index))
        {
            let (c, ty, user_name, kind) = declared_as(rt, d, &moved)?;
            rt.elab().m.redeclare_mvar(j, ty, c, kind, mdepth, user_name);
            rt.elab().m.set_num_scope_args(j, num_scope_args(d)?);
            rt.host.sync.expr_indices.set(j, lean_index);
            open.insert(j);
            declared.insert(j);
            continue;
        }
        if before.is_none()
            && let Some(j) = rt.host.hs.retired_mvar(k)
            && rt.elab().m.assignment(j).is_none()
            && rt.elab().m.delayed(j).is_none()
        {
            // A metavariable is its name: Lean's terms that mention the name, and the engine's terms made through
            // it, mean this declaration, so the name keeps its engine metavariable, declared anew where it differs
            // (a restarted name generator declares a name again for another metavariable). Comparing types
            // cannot tell a re-declaration of the same metavariable (Aesop's proof extraction) from another
            // metavariable (universe metavariables, bare-metavariable types), so the name alone decides.
            rt.host.sync.expr_indices.set(j, lean_index);
            let (c, ty, user_name, kind) = declared_as(rt, d, &moved)?;
            let m = &mut rt.elab().m;
            let old = m.mdecl(j).clone();
            if (old.lctx, old.kind, old.depth, old.user_name) != (c, kind, mdepth, user_name) || m.instantiate_mvars(old.ty) != m.instantiate_mvars(ty) {
                m.redeclare_mvar(j, ty, c, kind, mdepth, user_name);
            }
            m.set_num_scope_args(j, num_scope_args(d)?);
            // A redeclaration can carry a fresh, equal name; the mapping outlives its context.
            rt.host.hs.retain_variable_name(key.erase());
            rt.host.hs.bind_lean_mvar(k, j, false);
            // Lean declares it again, so native assignments must be written back.
            open.insert(j);
            declared.insert(j);
            continue;
        }
        let (c, ty, user_name, kind) = declared_as(rt, d, &moved)?;
        let saved = rt.elab().m.lctx();
        rt.elab().m.set_lctx(c);
        // At the depth Lean declared it (`MetavarDecl.depth`), not the version's: an earlier depth's metavariable
        // that a deeper context first mentions stays assignable at its own depth.
        set_depth(rt, mdepth as usize);
        let mv = rt.elab().m.new_mvar_named(ty, kind, user_name);
        set_depth(rt, depth);
        rt.elab().m.set_lctx(saved);
        let idx = match rt.elab().m.st_ref().get(mv) {
            crate::expr::E::MVar(j) => j,
            _ => unreachable!(),
        };
        rt.elab().m.set_num_scope_args(idx, num_scope_args(d)?);
        rt.host.hs.retain_variable_name(key.erase());
        rt.host.hs.mvar_name.insert(idx, k);
        rt.host.sync.expr_indices.set(idx, lean_index);
        let prev = rt.host.hs.bind_lean_mvar(k, idx, false);
        if let Some(prev) = prev {
            let (a, b) = (rt.elab().m.st().mvar(prev), rt.elab().m.st().mvar(idx));
            moved.insert(a, b);
        }
        open.insert(idx);
    }
    if !moved.is_empty() {
        // Conversions of Lean's terms that mention the names are the earlier metavariables'.
        rt.host.hs.release_conversions();
    }
    for (key, v, _) in assigns {
        let k = key.raw();
        let Some(&j) = rt.host.hs.mvar_bindings().get(&NameKey(k)) else {
            if super::info::is_fvar_only_mvar(key) {
                continue;
            }
            return trap(format!("assignment of unknown metavariable {}", key.to_string()));
        };
        let ctx = rt.elab().m.mdecl(j).lctx;
        rt.host.hs.lean_assigned_values |= !v.is_external();
        let v = to_expr_moved(rt, ctx, v.erase(), &moved)?;
        rt.elab().m.set_assignment(j, v);
        open.remove(&j);
    }
    // `DelayedMetavarAssignment { fvars, mvarIdPending }`, for a metavariable the engine has unassigned.
    for (k, v, _) in delayed {
        let Some(&j) = rt.host.hs.mvar_bindings().get(&NameKey::of(k)) else {
            return trap(format!("delayed assignment of unknown metavariable {}", k.to_string()));
        };
        if rt.elab().m.delayed(j).is_some() {
            continue;
        }
        if rt.elab().m.assignment(j).is_some() {
            return trap(format!("delayed assignment of assigned metavariable {}", k.to_string()));
        }
        let pending = v.mvar_id_pending();
        let Some(&p) = rt.host.hs.mvar_bindings().get(&NameKey::of(pending)) else {
            return trap(format!("delayed assignment to unknown metavariable {}", pending.to_string()));
        };
        let mut fvars = Vec::new();
        for x in v.fvars().iter() {
            let x = to_expr(&mut rt.host, x.erase())?;
            match rt.elab().m.st_ref().get(x) {
                E::FVar(id) => fvars.push(id),
                _ => return trap("a delayed assignment over a term that is not a free variable"),
            }
        }
        rt.elab().m.assign_delayed(j, fvars, p);
        open.remove(&j);
    }
    let point = rt.elab().m.point();
    let mvars = rt.elab().m.num_mvars();
    declared.insert_range(made_from as u32, mvars as u32);
    let renamed = rt.host.hs.renames();
    rt.host.sync.record(Version { obj: Some(mc.to_owned()), point: Some(point), seq: 0, mvars, open, lmvars, lopen, llog, depth, declared, renamed });
    rt.host.sync.scanned_revision = None;
    Ok(())
}

/// Take the versions after the first `n` off the path: the engine continues from the `n`-th (a native step that
/// called Lean code may have undone what later ones hold).
pub fn truncate<C: Core>(rt: &mut Rt<MetaHost<C>>, n: usize) {
    rt.host.sync.release_above(n);
}

/// The metavariable context for Lean code that a native step calls and continues after: `write_back`'s, as a
/// version of its own with the engine's save point now, also when there is nothing to add. A context Lean code
/// then makes from it (or restores to it) brings the engine back to this point; were it an earlier version's
/// object, the engine would go back to that version's save point and lose what the native step did since
/// (assignments Lean code does not reach, which the native step still relies on).
pub fn hand_over<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Obj<lean::MetavarContext>, roots: &[Expr]) -> R<Obj<lean::MetavarContext>> {
    let n0 = rt.host.sync.versions.len();
    let r = write_back(rt, m, roots)?;
    if rt.host.sync.versions.len() > n0 {
        return Ok(r);
    }
    let c = r.borrow().copy_ctor();
    drop(r);
    record_now(rt, c.borrow())?;
    Ok(c)
}

/// Record `c` (borrowed), a context with what the top version declares, as a version with the engine's save point now.
fn record_now<C: Core>(rt: &mut Rt<MetaHost<C>>, c: Ref<lean::MetavarContext>) -> R<()> {
    let top = rt.host.sync.versions.last().expect("synchronized context");
    let (open, lmvars, lopen, llog, declared) = (top.open.clone(), top.lmvars.clone(), top.lopen.clone(), top.llog, top.declared.clone());
    let depth: u32 = nat_of(c.depth(), "metavariable depth out of range")?;
    let depth = depth as usize;
    let n = rt.elab().m.num_mvars();
    let point = rt.elab().m.point();
    let retained = c.to_owned();
    let renamed = rt.host.hs.renames();
    rt.host.sync.record(Version { obj: Some(retained), point: Some(point), seq: 0, mvars: n, open, lmvars, lopen, llog, depth, declared, renamed });
    rt.host.sync.scanned_revision = None;
    Ok(())
}

/// `m` (consumed) with the counters `exprs` and `levels`.
pub(super) fn with_counters(m: Obj<lean::MetavarContext>, exprs: usize, levels: usize) -> Obj<lean::MetavarContext> {
    let current = m.borrow();
    if current.mvar_counter().to_machine::<usize>() == Some(exprs)
        && current.lmvar_counter().to_machine::<usize>() == Some(levels) { return m; }
    let mut m = m.into_mut();
    m.set_mvar_counter(Obj::<lean_rt::view::Nat>::of_u64(exprs as u64));
    m.set_lmvar_counter(Obj::<lean_rt::view::Nat>::of_u64(levels as u64));
    m.into_obj()
}

/// After an engine call, add what the caller reaches while retaining each declaration's index.
pub fn write_back<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Obj<lean::MetavarContext>, roots: &[Expr]) -> R<Obj<lean::MetavarContext>> {
    let t = rt.profile.is_some().then(crate::instr::count);
    // The native metavariables the step made take their indices after those of the context it ran in and of the last
    // context the engine synchronized (Lean code the step called may have made metavariables since its entry context).
    let (exprs, levels) = { let m = &rt.elab().m; (m.num_mvars(), m.num_lmvars()) };
    let sync = &rt.host.sync;
    let m = if exprs <= sync.expr_indices.reserved && levels <= sync.level_indices.reserved {
        m
    } else {
        let last = sync.versions.last().expect("synchronized context").context();
        let counter = nat_of::<usize>(m.borrow().mvar_counter(), "metavariable index out of range")?.max(nat_of(last.mvar_counter(), "metavariable index out of range")?);
        let lcounter = nat_of::<usize>(m.borrow().lmvar_counter(), "metavariable index out of range")?.max(nat_of(last.lmvar_counter(), "metavariable index out of range")?);
        let (el, sync) = rt.host.elab_and_sync();
        with_counters(m, sync.expr_indices.reserve(exprs, counter, |i| el.m.undone_mvar(i)),
            sync.level_indices.reserve(levels, lcounter, |i| el.m.undone_lmvar(i)))
    };
    let r = write_back_go(rt, m, roots)?;
    // A version stands for the full native metavariable state, including metavariables not exported in Lean's
    // `MetavarContext` (e.g. outer tactic metavariables assigned by `synthesizeSyntheticMVarsNoPostponing` inside
    // a custom `term_elab`): if the engine moved away from `last.point` without modifying Lean's exported subset,
    // give the caller a fresh `MetavarContext` wrapper so later syncs do not revert the unexported assignments.
    let (el, sync) = rt.host.elab_and_sync();
    let last = sync.versions.last().expect("synchronized context");
    let changed = last.raw() != r.borrow().raw();
    let meta_changed = !last.point.as_ref().is_some_and(|p| el.m.at_point(p))
        || last.depth != el.m.mctx_depth() as usize;
    let r = if changed || meta_changed {
        let new = if changed { r } else { r.into_mut().into_obj() };
        record_now(rt, new.borrow())?;
        new
    } else {
        r
    };
    if let Some(t) = t { rt.host.sync_instr += crate::instr::count() - t; }
    Ok(r)
}

fn write_back_go<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Obj<lean::MetavarContext>, roots: &[Expr]) -> R<Obj<lean::MetavarContext>> {
    let top = rt.host.sync.versions.len() - 1;
    let revision = rt.elab().m.assignment_revision();
    let scanned = rt.host.sync.scanned_revision == Some(revision);
    let known = rt.host.sync.versions[top].mvars;
    let n = rt.elab().m.num_mvars();
    let assigned_now = |rt: &Rt<MetaHost<C>>, i: u32| {
        let el = rt.host.elab_ref();
        el.m.assignment(i).is_some() || el.m.delayed(i).is_some()
    };
    // The open metavariables assigned since the version: from the engine's trail past the lowest point it went down
    // to since, or by looking at each when they are fewer.
    let since = if scanned { None } else {
        let el = rt.host.elab_ref();
        let v = &rt.host.sync.versions[top];
        v.point.as_ref().and_then(|p| el.m.assigned_since(C::point_saved(p), v.open.len()))
    };
    let mut fresh: Vec<u32> = if scanned { Vec::new() } else if let Some(ids) = since {
        let open = &rt.host.sync.versions[top].open;
        ids.into_iter().filter(|i| open.contains(i)).filter(|&i| assigned_now(rt, i)).collect()
    } else {
        rt.host.sync.versions[top].open.iter().filter(|&i| assigned_now(rt, i)).collect()
    };
    fresh.sort_unstable();
    fresh.dedup();
    // The open universe metavariables assigned since the version, found as the open metavariables are.
    let lfresh: Vec<u32> = if scanned { Vec::new() } else {
        let (v, el) = (&rt.host.sync.versions[top], rt.host.elab_ref());
        let assigned = |i: &u32| el.m.lassignment(*i).is_some();
        match v.point.as_ref().and_then(|p| el.m.lassigned_since(C::point_saved(p), v.lopen.len())) {
            Some(mut ids) => {
                ids.sort_unstable();
                ids.dedup();
                ids.into_iter().filter(|i| v.lopen.contains(i)).filter(assigned).collect()
            }
            None => v.lopen.iter().filter(assigned).collect(),
        }
    };
    let mut levels_new = rt.host.hs.named_levels.log.len() > rt.host.sync.versions[top].llog || !lfresh.is_empty();
    if fresh.is_empty() && !levels_new { rt.host.sync.scanned_revision = Some(revision); }
    if fresh.is_empty() && !levels_new && roots.iter().all(|&e| !rt.elab().m.st_ref().ex.has_any_mvar(e)) {
        return Ok(m);
    }
    let (reach, universe) = reachable(rt, roots, &fresh);
    // Native handles project their fields lazily. Declare universes before Lean can project a level
    // out of the returned term, a metavariable type, or its local context.
    let mut universe: Vec<_> = universe.into_iter().collect();
    universe.sort_unstable();
    for i in universe { super::handles::lmvar_name(&mut rt.host, i); }
    levels_new |= rt.host.hs.named_levels.log.len() > rt.host.sync.versions[top].llog;
    // Lean's own metavariables the engine has no declaration of (`meta::UNDECLARED`) keep Lean's.
    let mut decls: Vec<u32> = reach.iter().copied()
        .filter(|&i| i as usize >= known || rt.host.sync.versions[top].skipped(i))
        .collect();
    decls.retain(|&i| rt.elab().m.mdecl(i).declared());
    decls.sort_unstable();
    if decls.is_empty() && fresh.is_empty() && !levels_new {
        return Ok(m);
    }
    let (mut open, lv) = {
        let v = &rt.host.sync.versions[top];
        (v.open.clone(), (v.lmvars.clone(), v.lopen.clone(), v.llog))
    };
    let mut declared = rt.host.sync.versions[top].declared.clone();
    for i in &decls {
        declared.insert(*i);
    }
    let mut m = m;
    let (mut counter, mut lcounter) = (
        nat_of(m.borrow().mvar_counter(), "metavariable index out of range")?,
        nat_of(m.borrow().lmvar_counter(), "metavariable index out of range")?,
    );
    for &i in &decls {
        let index = rt.host.sync.expr_indices.declare(i, &mut counter);
        m = add_decl(rt, m, i, index)?;
    }
    for &i in &decls {
        open.insert(i);
    }
    let writes: Vec<u32> = fresh.iter().copied().chain(decls.iter().copied().filter(|&i| assigned_now(rt, i))).collect();
    if rt.trace_frames {
        eprintln!("[write] declares {decls:?}, assigns {writes:?}");
    }
    for i in writes {
        open.remove(&i);
        if rt.elab().m.delayed(i).is_some() {
            m = add_delayed(rt, m, i)?;
            continue;
        }
        let v = rt.elab().m.assignment(i).unwrap();
        let name = mvar_name(&mut rt.host, i);
        let v = super::boundary::lean_expr(&mut rt.host, v);
        m = assign_expr(m, name.borrow(), v);
    }
    let seq = rt.host.sync.versions[top].seq;
    let base = level_maps(m.borrow());
    let extends_version = rt.host.sync.versions[top].obj.as_ref().is_some_and(|o| level_maps(o.borrow()) == base);
    let mut written = LevelWrites::default();
    let (m, lv, lfresh) = if extends_version {
        continue_levels(rt, seq, m, lv, lfresh, &mut lcounter, &mut written)
    } else {
        (m, lv, lfresh)
    };
    let (m, lmvars, lopen, llog) = add_levels(rt, m, lv, lfresh, &mut lcounter, &mut written)?;
    if extends_version {
        let x = LevelExtension { base, l_decls: m.borrow().l_decls().to_owned().erase(), l_assignment: m.borrow().l_assignment().to_owned().erase(),
            lmvars: lmvars.clone(), lopen: lopen.clone(), llog, lcounter, declared: written.declared, assigned: written.assigned };
        rt.host.sync.level_extensions.insert(seq, x);
    }
    let m = with_counters(m, counter, lcounter);
    let depth = rt.host.sync.versions[top].depth;
    let point = rt.elab().m.point();
    let retained = m.clone();
    let renamed = rt.host.hs.renames();
    rt.host.sync.record(Version { obj: Some(retained), point: Some(point), seq: 0, mvars: n, open, lmvars, lopen, llog, depth, declared, renamed });
    rt.host.sync.scanned_revision = None;
    Ok(m)
}


#[cfg(test)]
#[path = "state_tests.rs"]
mod tests;

#[cfg(test)]
mod prefix_tests {
    use super::*;

    /// The local declarations of Lean's local context `l` (borrowed), in order.
    fn local_decls(l: Ref<'_, lean::LocalContext>) -> Vec<Ref<'_, lean::LocalDecl>> {
        let mut slots = Vec::new();
        pa_elems(l.decls(), &mut slots);
        slot_decls(&slots)
    }

    fn slots(l: Ref<'_, lean::LocalContext>) -> Vec<Ref<'_, Opt<lean::LocalDecl>>> {
        let mut slots = Vec::new();
        pa_elems(l.decls(), &mut slots);
        slots
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn persistent_local_context_prefixes_match_lean() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let empty = lean_lctx(rt, Ctx(0)).unwrap();
            assert!(local_decls(empty.borrow()).is_empty());
            let mut xs = Vec::new();
            let mut contexts = Vec::new();
            for i in 0..64 {
                let ty = rt.elab().m.st.sort(crate::level::Level(0));
                let name = rt.elab().m.n(&format!("x{i}"));
                let v = rt.elab().m.push_local_raw(name, ty, None, crate::expr::BI::Default);
                xs.push(rt.elab().m.fvar_id(v));
                let c = rt.elab().m.lctx;
                contexts.push(c);
                let l = lean_lctx(rt, c).unwrap();
                let decls = local_decls(l.borrow());
                assert_eq!(decls.len(), xs.len());
                for (&d, &x) in decls.iter().zip(&xs) {
                    assert!(decl_parts(d).id.eq(fvar_name(&mut rt.host, x).borrow()));
                }
                assert_eq!(to_ctx(rt, l.borrow().erase()).unwrap(), c);
                assert_eq!(rt.host.sync.converted.len(), xs.len());
            }
            let mut c = Ctx(0);
            for &x in &xs { let n = rt.elab().m.fdecl(x).name; c = rt.elab().m.ctx_push(c, x, n); }
            assert!(lean_lctx(rt, c).unwrap().borrow().same(lean_lctx(rt, *contexts.last().unwrap()).unwrap().borrow()));
            assert_eq!(rt.host.sync.converted.len(), xs.len());
            let c = rt.elab().m.ctx_erase(c, &[xs[20]]);
            let l = lean_lctx(rt, c).unwrap();
            let ds = local_decls(l.borrow());
            assert_eq!(ds.len(), 63);
            let removed = fvar_name(&mut rt.host, xs[20]);
            assert!(!ds.iter().any(|&d| decl_parts(d).id.eq(removed.borrow())));
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn lean_extensions_of_converted_contexts_extend_their_engine_contexts() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let sort = rt.elab().m.st.sort(crate::level::Level(0));
            for i in 0..40 {
                let name = rt.elab().m.n(&format!("x{i}"));
                rt.elab().m.push_local_raw(name, sort, None, crate::expr::BI::Default);
            }
            let c0 = rt.elab().m.lctx;
            let persistent = |s: &str| {
                let n = Obj::<lean::Name>::of_str(s);
                mark_persistent(n.borrow().raw());
                n
            };
            // Lean code declares new variables in the converted context, past the persistent array's first tail.
            let mut l = lean_lctx(rt, c0).unwrap();
            let mut ids = Vec::new();
            for i in 0..30 {
                let id = persistent(&format!("prefixTest.y{i}"));
                let user = persistent(&format!("y{i}"));
                ids.push(id.clone());
                let ty = super::super::handles::term(&mut rt.host, sort);
                l = lean_rt::calls::lctx_mk_local_decl(rt, l, id, user, ty, 0, 0).unwrap();
            }
            assert_eq!(rt.host.sync.converted_prefix(&slots(l.borrow())), Some((40, c0)));
            let c1 = to_ctx(rt, l.borrow().erase()).unwrap();
            let ys: Vec<u32> = ids.iter().map(|id| rt.host.hs.fvar_of[&NameKey::of(id.borrow())]).collect();
            let mut c = c1;
            for &y in ys.iter().rev() {
                let (prev, x) = rt.elab().m.ctx_tail(c).unwrap();
                assert_eq!(x, y);
                c = prev;
            }
            assert_eq!(c, c0);
            // One more declaration extends the converted context, not the declarations from none.
            let id = persistent("prefixTest.z");
            let user = persistent("z");
            let ty = super::super::handles::term(&mut rt.host, sort);
            let l2 = lean_rt::calls::lctx_mk_local_decl(rt, l.clone(), id.clone(), user, ty, 0, 0).unwrap();
            assert_eq!(rt.host.sync.converted_prefix(&slots(l2.borrow())), Some((70, c1)));
            let c2 = to_ctx(rt, l2.borrow().erase()).unwrap();
            assert_eq!(rt.elab().m.ctx_tail(c2), Some((c1, rt.host.hs.fvar_of[&NameKey::of(id.borrow())])));
            // The same declarations in slots of their own are the same variables, converted from none.
            let mut copy = lean_rt::calls::lctx_empty(rt).unwrap();
            let parts: Vec<_> = local_decls(l2.borrow()).into_iter()
                .map(|d| { let p = decl_parts(d); (p.id.to_owned(), p.user_name.to_owned(), p.ty.to_owned()) }).collect();
            for (id, user, ty) in parts {
                copy = lean_rt::calls::lctx_mk_local_decl(rt, copy, id, user, ty, 0, 0).unwrap();
            }
            assert_eq!(rt.host.sync.converted_prefix(&slots(copy.borrow())), None);
            let c3 = to_ctx(rt, copy.borrow().erase()).unwrap();
            assert_eq!(rt.elab().m.ctx_fvars(c3), rt.elab().m.ctx_fvars(c2));
            assert_eq!(rt.elab().m.ctx_named(c3), rt.elab().m.ctx_named(c2));
            // A context that renames an earlier declaration keeps the last slot, and only the prefix before it.
            let w = persistent("w");
            let renamed = lean_rt::calls::lctx_set_user_name(rt, l2.clone(), ids[0].clone(), w).unwrap();
            assert_eq!(rt.host.sync.converted_prefix(&slots(renamed.borrow())), Some((40, c0)));
            let c4 = to_ctx(rt, renamed.borrow().erase()).unwrap();
            let named = rt.elab().m.ctx_named(c4);
            assert_eq!(named[40], (ys[0], rt.elab().m.n("w")));
            assert_eq!(rt.elab().m.ctx_fvars(c4), rt.elab().m.ctx_fvars(c2));
            drop((l, l2, copy, renamed));
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}

#[cfg(test)]
mod isolated_memo_tests {
    use super::*;
    use crate::core::Core as _;
    use crate::meta::{MKind, Meta};

    fn meta() -> Meta {
        Meta::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default())
    }

    fn new_mvars(m: &mut Meta, n: usize) {
        let prop = m.st.prop();
        for _ in 0..n { m.new_mvar(prop, MKind::Natural); }
    }

    /// The indices and counter of a context isolated in `caller` numbered from scratch: a layer of its own over the
    /// caller's `reserved`, reserved up to the metavariables that exist.
    fn from_scratch(caller: &DeclarationIndices, m: &Meta) -> (Vec<Option<usize>>, usize) {
        let own = OwnIndices { parent: caller.own.clone(), base: caller.reserved, ..Default::default() };
        let mut fresh = DeclarationIndices {
            by_id: caller.by_id.clone(), own: Some(Rc::new(RefCell::new(own))), reserved: caller.reserved, next: caller.next, memo: Default::default(),
        };
        let (count, next) = (m.num_mvars(), fresh.next);
        let counter = fresh.reserve(count, next, |i| m.undone_mvar(i));
        ((0..count).map(|i| fresh.get(i as u32)).collect(), counter)
    }

    /// The same through `isolated` and its memo, the isolated context dropped afterwards as `isolate` drops it.
    fn memoized(caller: &mut DeclarationIndices, m: &Meta) -> (Vec<Option<usize>>, usize) {
        let count = m.num_mvars();
        let mut isolated = caller.isolated(count, m.undone_ids().0);
        let next = isolated.next;
        let counter = isolated.reserve(count, next, |i| m.undone_mvar(i));
        ((0..count).map(|i| isolated.get(i as u32)).collect(), counter)
    }

    fn agree(caller: &mut DeclarationIndices, m: &Meta) {
        let scratch = from_scratch(caller, m);
        assert_eq!(memoized(caller, m), scratch);
    }

    /// The memo numbers as an isolated context does from scratch across restores that undo below, at and above its
    /// end, a return to a point that brings undone metavariables back, and the caller's own reservations and writes.
    #[test]
    fn memoized_isolated_numbering_is_the_numbering_from_scratch() {
        let mut m = meta();
        let mut caller = DeclarationIndices::default();
        new_mvars(&mut m, 3);
        caller.reserve(3, 0, |i| m.undone_mvar(i));
        new_mvars(&mut m, 5);
        agree(&mut caller, &m);
        // Above the memo's end: metavariables made and undone past it.
        let above = m.save();
        new_mvars(&mut m, 4);
        m.restore(above);
        new_mvars(&mut m, 2);
        agree(&mut caller, &m);
        // At its end.
        let at = m.save();
        agree(&mut caller, &m);
        new_mvars(&mut m, 3);
        agree(&mut caller, &m);
        m.restore(at);
        agree(&mut caller, &m);
        // Below it, then back to a point that holds the undone ones.
        new_mvars(&mut m, 1);
        let below = m.save();
        new_mvars(&mut m, 2);
        let point = m.point();
        new_mvars(&mut m, 2);
        agree(&mut caller, &m);
        m.restore(below);
        new_mvars(&mut m, 3);
        agree(&mut caller, &m);
        m.goto_point(&point);
        agree(&mut caller, &m);
        // The caller's own index and reservation.
        caller.set(9, 40);
        agree(&mut caller, &m);
        let (count, next) = (m.num_mvars() - 2, caller.next);
        caller.reserve(count, next, |i| m.undone_mvar(i));
        new_mvars(&mut m, 2);
        agree(&mut caller, &m);
        // The engine's undone IDs replaced by a copy, whose epochs count a history of their own.
        let copy = m.undone.0.clone();
        let undo = m.save();
        new_mvars(&mut m, 2);
        m.restore(undo);
        m.undone.0 = copy;
        new_mvars(&mut m, 1);
        agree(&mut caller, &m);
        // A caller that is itself isolated.
        let mut inner = caller.isolated(m.num_mvars(), m.undone_ids().0);
        new_mvars(&mut m, 4);
        agree(&mut inner, &m);
        let undo = m.save();
        new_mvars(&mut m, 2);
        agree(&mut inner, &m);
        m.restore(undo);
        agree(&mut inner, &m);
    }
}
