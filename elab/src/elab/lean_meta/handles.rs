//! Terms between the engine and Lean objects.
//!
//! An `Expr` or `Level` the engine returns is a handle: an external object whose data is the index of its slot,
//! which holds the store id, Lean's constructor index, the `data` once computed and the object fields once
//! projected. The interpreter's `case`, `proj` and `sproj` read it through [`case_tag`], [`proj`] and [`sproj`],
//! so that Lean code sees the inductive type; store terms do not change, so what a slot caches stays right. Lean
//! constructors use ordinary objects or native views with the same fields; ordinary objects become store ids
//! when they reach the engine ([`to_expr`]). A handle's cached `data` is the one Lean computes: it
//! uses the same computed-field functions as the constructors, on the handle's fields.
//!
//! Handles of persistent store terms are cached while referenced by Lean values. Declaration-local handles are reference counted;
//! the cache owns one reference and releases unused handles and their projected fields during the declaration.
//! Handles still referenced when the declaration ends are marked dead, so that a stale use traps.
use crate::elab::lean_meta::lend::Lend as _;
use super::MetaHost;
mod own;
mod images;
mod persistent;
use images::ImageRanges;
pub(crate) use own::Objects;
use super::syntax::{lean_name, native_name};
use crate::core::Core;
use crate::expr::{BI, E, Expr, KV, KVal, ProjIndex};
use crate::level::{LNode, Level, Levels};
use lean_rt::interp::{R, Rt, trap};
use lean_rt::name::{NameKey, mk_cached_name_num, mk_cached_name_str};
use lean_rt::obj::*;
use rustc_hash::{FxHashMap, FxHashSet};

pub const K_EXPR: usize = 1;
pub const K_LEVEL: usize = 2;
pub const K_DEAD: usize = 99;

/// A handle's external kind word: its kind (`K_EXPR`, `K_LEVEL`) in the low byte, the handle table that made it
/// ([`Handles::owner`]) in the next, and its store id in the high half, so that any thread reads which term a handle
/// stands for without the table that made it.
fn handle_word(kind: usize, owner: u8, id: u32) -> usize {
    kind | (owner as usize) << 8 | (id as usize) << 32
}

/// The kind of external object `o`: a handle's without its owner and store id.
#[inline]
pub(super) unsafe fn handle_kind(o: O) -> usize {
    unsafe { external_kind(o) & 0xff }
}

/// Where a handle's term lives: a slot of the current declaration's or a shared one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum HandleSlot {
    Local(usize),
    Global(usize),
}

/// The kind (`K_EXPR`, `K_LEVEL`, `K_DEAD`) and slot of handle `o`, when it is one.
pub(super) fn kind_of(o: Ref<'_>) -> Option<(usize, HandleSlot)> {
    if !o.is_external() { return None; }
    let o = o.raw();
    // SAFETY: an external object's kind and data words.
    let (k, d) = unsafe { (handle_kind(o), external_data(o)) };
    if !matches!(k, K_EXPR | K_LEVEL | K_DEAD) { return None; }
    Some((k, if d & LOCAL != 0 { HandleSlot::Local(d & !LOCAL) } else { HandleSlot::Global(d) }))
}

/// The store id handle `o` stands for.
#[inline]
unsafe fn handle_store_id(o: O) -> u32 {
    unsafe { (external_kind(o) >> 32) as u32 }
}

/// Lean's constructor indices of `Expr` and `Level`.
pub(super) mod tags {
    pub const BVAR: usize = 0;
    pub const FVAR: usize = 1;
    pub const MVAR: usize = 2;
    pub const SORT: usize = 3;
    pub const CONST: usize = 4;
    pub const APP: usize = 5;
    pub const LAM: usize = 6;
    pub const FORALL: usize = 7;
    pub const LET: usize = 8;
    pub const LIT: usize = 9;
    pub const MDATA: usize = 10;
    pub const PROJ: usize = 11;
}

/// Variable-name maps borrow their keys and values until the native context ends; this keeps them.
#[derive(Default)]
struct VariableNames(Vec<Obj>);

impl VariableNames {
    fn retain(&mut self, name: Ref) {
        if !name.is_scalar() && !name.is_persistent() {
            self.0.push(name.to_owned());
        }
    }
    fn clear(&mut self) {
        self.0.clear();
        crate::shared::clear_vec(&mut self.0);
    }
}

/// Names of metavariables (universe ones with `level`) as Lean declared them, newest first, each with the engine
/// metavariable it names from then on and the one it named before: a persistent list, shared by the versions that
/// have seen its entries.
#[derive(Clone, Default)]
pub struct Renames(Option<std::rc::Rc<Rename>>);

struct Rename {
    /// The name (retained by `Handles::retain_variable_name`).
    name: O,
    prev: Option<u32>,
    next: u32,
    level: bool,
    len: usize,
    rest: Renames,
}

impl Renames {
    fn len(&self) -> usize {
        self.0.as_ref().map_or(0, |r| r.len)
    }
    fn push(&mut self, name: O, prev: Option<u32>, next: u32, level: bool) {
        let rest = std::mem::take(self);
        let len = rest.len() + 1;
        self.0 = Some(std::rc::Rc::new(Rename { name, prev, next, level, len, rest }));
    }
    fn same(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (Some(a), Some(b)) => std::rc::Rc::ptr_eq(a, b),
            (a, b) => a.is_none() && b.is_none(),
        }
    }
}

impl Drop for Renames {
    /// Iteratively: a long list would recurse once per entry.
    fn drop(&mut self) {
        let mut next = self.0.take();
        while let Some(r) = next {
            next = match std::rc::Rc::try_unwrap(r) {
                Ok(mut r) => r.rest.0.take(),
                Err(_) => None,
            };
        }
    }
}

/// Names first exposed by the native engine in this Lean task, for context writeback.
#[derive(Default)]
pub(super) struct NamedLevels {
    pub(super) log: Vec<u32>,
    pub(super) seen: FxHashSet<u32>,
}

/// The active Lean context's bindings are materialized in hash maps. A saved context holds the
/// persistent history, so a task switch only changes the names since the two contexts diverged.
#[derive(Default)]
struct MetavariableNames {
    exprs: FxHashMap<NameKey, u32>,
    levels: FxHashMap<NameKey, u32>,
    retired_exprs: FxHashMap<NameKey, u32>,
    retired_levels: FxHashMap<NameKey, u32>,
    history: Renames,
}

impl MetavariableNames {
    fn maps(&mut self, level: bool) -> (&mut FxHashMap<NameKey, u32>, &mut FxHashMap<NameKey, u32>) {
        if level { (&mut self.levels, &mut self.retired_levels) } else { (&mut self.exprs, &mut self.retired_exprs) }
    }
}

pub(super) struct TaskBindings {
    history: Renames,
    levels: NamedLevels,
}

#[derive(Default)]
pub struct Handles {
    /// Which handle table this is: the one of the thread's meta layer, recorded in each handle it makes.
    owner: u8,
    /// The universe metavariables of terms carried past their declaration (`make_lasting`): rigid levels of these
    /// names natively, metavariables of these names to Lean code, as Lean's carry a metavariable no later context
    /// declares.
    retained_lmvars: rustc_hash::FxHashSet<crate::name::Name>,
    /// The objects `make_lasting` went through, whose handles are lasting.
    durable: persistent::Persistent,
    /// Transient objects visited by the current retention traversal.
    local_durable: rustc_hash::FxHashSet<usize>,
    images: ImageRanges,
    /// Recent applications of two engine terms. Results borrow their canonical handle from the
    /// local or lasting table. Clear these rows before removing or replacing those handles.
    applications: Option<Box<[Application; 256]>>,
    /// Handle objects by store id: lasting terms (borrowed from `lasting_objects`), the declaration's terms (one
    /// reference owned each). The sweeps (`collect_unused`) read these handles' reference counts and compare them by
    /// identity with the slots' fields, so the maps hold them raw.
    lasting: FxHashMap<u32, O>,
    local: FxHashMap<u32, O>,
    lasting_lv: FxHashMap<u32, O>,
    local_lv: FxHashMap<u32, O>,
    /// `List Level` objects of level lists, owned by the cache. Projections and info trees own separate references.
    lists: FxHashMap<u32, Obj>,
    /// Literal objects of literal terms, owned likewise.
    lits: FxHashMap<u32, Obj>,
    /// The store terms of the Lean objects converted in this declaration, by address, and those objects (one
    /// reference held each, so that none is freed, its address reused or its fields updated in place).
    conv: FxHashMap<usize, Expr>,
    conv_held: Vec<Obj>,
    /// Live memo roots after the last sweep; doubling bounds the cost of scanning a live DAG.
    conv_collected: usize,
    conv_reclaimed: usize,
    /// The alpha-shared form an alpha-sharing traversal gave each term handle it rebuilt, by the handle's address:
    /// the handle and its form, one reference held each (`terms::sharing`).
    alpha_shared: FxHashMap<usize, (Obj, Obj<lean_rt::views::Expr>)>,
    /// The slots of lasting handles and of the declaration's (index with [`LOCAL`] set).
    slots: Vec<Slot>,
    /// Each lasting slot owns its handle; the id maps borrow it, including when two handles persist to one id.
    lasting_objects: Vec<Option<Obj>>,
    free_lasting_slots: Vec<usize>,
    local_slots: Vec<Slot>,
    /// Reusable slots, whose cached handle has no references outside its table.
    free_slots: Vec<usize>,
    /// Handle allocations before the next cache sweep.
    until_collection: usize,
    variable_names: VariableNames,
    /// Immutable generated names shared across declarations and isolated realization contexts.
    generated_names: [FxHashMap<u32, O>; 3],
    generated_prefixes: [O; 3],
    /// Lean names of the engine's free variables, metavariables and universe metavariables, and back. The names are
    /// borrowed from `variable_names` or `generated_names`.
    pub fvar_name: FxHashMap<u32, O>,
    pub fvar_of: FxHashMap<NameKey, u32>,
    /// A conversion for `known_expr`: a variable the engine has none for fails it.
    known_only: bool,
    /// The engine's free variables of an ID Lean declared again with another type or value, oldest first.
    fvar_alts: FxHashMap<NameKey, Vec<u32>>,
    /// Changes with every variable `fvar_alts` gains, unique among all handles' (`next_alts_generation`).
    alts_generation: u64,
    /// The Lean local declaration each free variable last matched.
    pub fvar_decl: FxHashMap<u32, Obj>,
    pub mvar_name: FxHashMap<u32, O>,
    metavariable_names: MetavariableNames,
    /// Lean can declare a metavariable name after a term has already mentioned it. External handles for terms of
    /// another context resolve their native IDs against the current name binding on entry.
    rebound_names: bool,
    /// The metavariables and universe metavariables of each term `remap_external_expr` resolved in the declaration.
    term_mvars: FxHashMap<Expr, std::rc::Rc<(Vec<u32>, Vec<u32>)>>,
    level_seen: Option<(Option<u64>, std::rc::Rc<FxHashSet<u32>>)>,
    scoped_aliases: Option<ScopedAliases>,
    /// Whether the declaration's synchronizations took up a value Lean code assigned to a metavariable: until one
    /// has, no term Lean code instantiates can hold a value of its own whose identity Lean's `instantiateMVars` keeps.
    pub lean_assigned_values: bool,
    pub lmvar_name: FxHashMap<u32, O>,
    pub(super) named_levels: NamedLevels,
    /// Lean's constructors of `Expr` (by tag) and `Level`, which compute `data`.
    pub expr_ctor: [u32; 12],
    pub level_ctor: [u32; 6],
    pub level_data_fn: u32,
}

#[derive(Clone, Copy, Default)]
struct Application {
    fun: u32,
    arg: u32,
    persisted: usize,
    result: O,
}

#[derive(Clone, Default)]
struct Aliases {
    exprs: FxHashMap<u32, u32>,
    levels: FxHashMap<u32, u32>,
}

impl Aliases {
    fn is_empty(&self) -> bool {
        self.exprs.is_empty() && self.levels.is_empty()
    }
}

/// Conversions of external handles for one synchronized context and native metavariable state.
struct ScopedAliases {
    key: (Option<u64>, u64),
    exprs: FxHashMap<Expr, Expr>,
    levels: FxHashMap<Level, Level>,
}

impl Handles {
    pub(super) fn register_export(&mut self, region: lean_rt::region::Region) {
        self.images.insert_export(region.begin, region.size);
    }

    pub(super) fn immutable_image_contains(&mut self, images: &lean_rt::images::Images, address: usize) -> bool {
        self.images.update(images);
        self.images.contains(address)
    }

    pub(super) fn memory_counts(&self) -> serde_json::Value {
        serde_json::json!({"lastingTerms": self.lasting.len(), "localTerms": self.local.len(),
            "lastingLevels": self.lasting_lv.len(), "localLevels": self.local_lv.len(),
            "lastingSlots": self.slots.len(), "freeLastingSlots": self.free_lasting_slots.len(),
            "localSlots": self.local_slots.len(), "freeSlots": self.free_slots.len(),
            "converted": self.conv_held.len(), "reclaimedConversions": self.conv_reclaimed,
            "durable": self.durable.len(), "localDurable": self.local_durable.len(),
            "generatedNames": self.generated_names.iter().map(|names| names.len()).sum::<usize>(), "variableNames": self.variable_names.0.len(),
            "fvarNames": self.fvar_name.len(), "mvarNames": self.mvar_name.len(), "levelNames": self.lmvar_name.len(),
            "literalValues": self.lits.len(), "levelLists": self.lists.len()})
    }
    pub(crate) fn swap_context(&mut self, other: &mut Self) {
        self.swap_metavariable_context(other);
        macro_rules! fields { ($($f:ident),* $(,)?) => { $(std::mem::swap(&mut self.$f, &mut other.$f);)* } }
        fields!(fvar_name, fvar_of, fvar_alts, alts_generation, fvar_decl, variable_names);
    }
    /// `swap_context` of the metavariable handles and the term conversions that may hold them, the free variables'
    /// handles kept: terms of the live local context still name their variables.
    pub(crate) fn swap_metavariable_context(&mut self, other: &mut Self) {
        self.applications = None;
        other.applications = None;
        macro_rules! fields { ($($f:ident),* $(,)?) => { $(std::mem::swap(&mut self.$f, &mut other.$f);)* } }
        fields!(conv, conv_held, conv_collected, mvar_name, lmvar_name, metavariable_names, named_levels,
            rebound_names, level_seen, scoped_aliases);
    }
    pub(super) fn retain_variable_name(&mut self, name: Ref) { self.variable_names.retain(name); }
    pub(super) fn mvar_bindings(&self) -> &FxHashMap<NameKey, u32> { &self.metavariable_names.exprs }
    pub(super) fn lmvar_bindings(&self) -> &FxHashMap<NameKey, u32> { &self.metavariable_names.levels }
    pub(super) fn renames(&self) -> Renames { self.metavariable_names.history.clone() }

    /// An earlier context used this name. A redeclaration can keep that engine metavariable.
    pub(super) fn retired_mvar(&self, name: O) -> Option<u32> {
        self.metavariable_names.retired_exprs.get(&NameKey(name)).copied()
    }

    /// The engine universe metavariable a restore retired the binding of Lean's universe metavariable `name` from.
    pub(super) fn retired_lmvar(&self, name: O) -> Option<u32> {
        self.metavariable_names.retired_levels.get(&NameKey(name)).copied()
    }

    /// Record every binding of a Lean-owned name, even one whose declaration has not reached the engine.
    /// Engine-generated names encode the ID and are permanent for the declaration.
    pub(super) fn bind_lean_mvar(&mut self, name: O, id: u32, level: bool) -> Option<u32> {
        let (bindings, retired) = self.metavariable_names.maps(level);
        let previous = bindings.insert(NameKey(name), id);
        let retired = retired.remove(&NameKey(name));
        if previous == Some(id) && retired.is_none() {
            return previous;
        }
        self.metavariable_names.history.push(name, previous, id, level);
        if previous.or(retired).is_some_and(|old| old != id) {
            self.rebind_mvar_name();
        }
        previous
    }

    pub(super) fn fork_task_bindings(&self) -> TaskBindings {
        TaskBindings { history: self.renames(), levels: NamedLevels::default() }
    }

    pub(super) fn exchange_task_bindings(&mut self, task: &mut TaskBindings) {
        let history = self.renames();
        self.rename_to(&task.history);
        task.history = history;
        std::mem::swap(&mut self.named_levels, &mut task.levels);
        // Scoped aliases depend on the task's synchronized context, and converted terms can contain
        // handles already resolved through them.
        self.level_seen = None;
        if self.scoped_aliases.take().is_some() {
            self.release_conversions();
        }
    }

    /// Undo bindings outside the shared history, then replay the target's bindings oldest first.
    pub(super) fn rename_to(&mut self, to: &Renames) {
        let (mut from, mut target) = (self.renames(), to.clone());
        if from.same(&target) { return; }
        let mut rebound = false;
        let mut redo = Vec::new();
        while !from.same(&target) {
            let (f, t) = (from.len(), target.len());
            if f >= t {
                let r = from.0.clone().expect("a longer list");
                let (bindings, retired) = self.metavariable_names.maps(r.level);
                let key = NameKey(r.name);
                match r.prev {
                    Some(j) => { rebound |= bindings.insert(key, j).is_some_and(|old| old != j); }
                    None => {
                        if let Some(j) = bindings.remove(&key) {
                            retired.insert(key, j);
                        }
                    }
                }
                from = r.rest.clone();
            }
            if t >= f {
                let r = target.0.clone().expect("a longer list");
                target = r.rest.clone();
                redo.push(r);
            }
        }
        for r in redo.iter().rev() {
            let (bindings, retired) = self.metavariable_names.maps(r.level);
            let key = NameKey(r.name);
            let previous = bindings.insert(key, r.next);
            rebound |= previous.or(retired.remove(&key)).is_some_and(|old| old != r.next);
        }
        self.metavariable_names.history = to.clone();
        self.rebound_names |= rebound;
        self.invalidate_aliases();
        self.release_conversions();
    }

    /// The binding of a Lean metavariable name changed. An external handle made under an earlier binding may still
    /// be held by Lean code and must resolve that name in the current context when it comes back to the engine.
    fn rebind_mvar_name(&mut self) {
        self.rebound_names = true;
        self.invalidate_aliases();
        self.release_conversions();
    }

    fn invalidate_aliases(&mut self) {
        self.scoped_aliases = None;
    }

    /// The metavariable Lean binds the name of the engine's metavariable `old` to now, when another one.
    fn expr_alias(&self, old: u32) -> Option<u32> {
        let &name = self.mvar_name.get(&old)?;
        self.metavariable_names.exprs.get(&NameKey(name)).copied().filter(|&current| current != old)
    }

    /// The universe metavariable Lean binds the name of the engine's `old` to now, when another one.
    fn level_alias(&self, old: u32) -> Option<u32> {
        let &name = self.lmvar_name.get(&old)?;
        self.metavariable_names.levels.get(&NameKey(name)).copied().filter(|&current| current != old)
    }
    pub fn set_fvar_decl(&mut self, x: u32, d: Ref) {
        self.fvar_decl.insert(x, d.to_owned());
    }
    /// End the declaration: its handles become dead, its names are forgotten.
    pub fn end_declaration(&mut self) {
        self.applications = None;
        let _meter = super::meters::enter(super::meters::Kind::Terms);
        crate::shared::clear_set(&mut self.local_durable);
        for o in self.local.drain().map(|(_, o)| o).chain(self.local_lv.drain().map(|(_, o)| o)) {
            if unsafe { external_data(o) & LOCAL != 0 } {
                // Its slot releases the fields below: native code asks the host, which reports the handle dead.
                unsafe { retire_external_fields(o) };
                unsafe { *((o as *mut u8).add(8) as *mut usize) = K_DEAD };
            }
            dec(o);
        }
        crate::shared::clear_map(&mut self.local);
        crate::shared::clear_map(&mut self.local_lv);
        for slot in self.local_slots.drain(..) {
            for field in slot.fields { if field != 0 { dec(field as O); } }
        }
        crate::shared::clear_vec(&mut self.local_slots);
        crate::shared::clear_vec(&mut self.free_slots);
        self.until_collection = 0;
        self.release_conversions();
        crate::shared::clear_map(&mut self.conv);
        crate::shared::clear_vec(&mut self.conv_held);
        crate::shared::clear_map(&mut self.fvar_name);
        crate::shared::clear_map(&mut self.fvar_of);
        crate::shared::clear_map(&mut self.fvar_alts);
        self.alts_generation = next_alts_generation();
        self.fvar_decl.clear();
        crate::shared::clear_map(&mut self.fvar_decl);
        crate::shared::clear_map(&mut self.mvar_name);
        crate::shared::clear_map(&mut self.metavariable_names.exprs);
        self.rebound_names = false;
        self.invalidate_aliases();
        crate::shared::clear_map(&mut self.term_mvars);
        self.level_seen = None;
        self.lean_assigned_values = false;
        crate::shared::clear_map(&mut self.lmvar_name);
        crate::shared::clear_map(&mut self.metavariable_names.levels);
        crate::shared::clear_vec(&mut self.named_levels.log);
        crate::shared::clear_set(&mut self.named_levels.seen);
        self.metavariable_names.history = Renames::default();
        crate::shared::clear_map(&mut self.metavariable_names.retired_exprs);
        crate::shared::clear_map(&mut self.metavariable_names.retired_levels);
        self.variable_names.clear();
    }
}

/// A handle's slot: the store id, Lean's constructor index, the `data` once computed, and the object fields once
/// projected (0 until then), one reference owned each. The fields are raw: the sweeps walk their children before
/// releasing them, and native code reads copies of them that the handle carries.
#[derive(Clone, Copy)]
struct Slot {
    id: u32,
    tag: u8,
    data: Option<u64>,
    fields: [usize; 4],
}

/// The bit of a slot index that marks the declaration's slots.
pub(super) const LOCAL: usize = 1 << 40;

impl Handles {
    /// The engine's variable `x` for Lean's free variable ID `id` from now on. Converted terms that mention `id` stand
    /// for the variable it named before, so the conversions are released when that changes.
    pub fn map_fvar(&mut self, id: NameKey, x: u32) -> Option<u32> {
        let old = self.fvar_of.insert(id, x);
        if old.is_some_and(|o| o != x) {
            self.release_conversions();
        }
        old
    }

    /// The engine's free variables of each ID Lean declared again, oldest first.
    pub fn fvar_alts(&self) -> &FxHashMap<NameKey, Vec<u32>> {
        &self.fvar_alts
    }

    /// The generation of `fvar_alts`: equal generations have the same variables.
    pub fn alts_generation(&self) -> u64 {
        self.alts_generation
    }

    /// `x` is another engine variable of Lean's ID `id`, whose variable was `first` (the ID's first, if it has none
    /// besides).
    pub fn add_fvar_alt(&mut self, id: NameKey, first: u32, x: u32) {
        self.fvar_alts.entry(id).or_insert_with(|| vec![first]).push(x);
        self.alts_generation = next_alts_generation();
    }

    /// Forget the converted objects and the alpha-shared forms of handles, releasing them.
    pub fn release_conversions(&mut self) {
        let _meter = super::meters::enter(super::meters::Kind::Terms);
        self.conv_held.clear();
        self.conv.clear();
        self.conv_collected = 0;
        self.alpha_shared.clear();
    }
    /// The alpha-shared form recorded for term handle `handle`.
    pub(super) fn alpha_shared<T>(&self, handle: Ref<'_, T>) -> Option<Ref<'_, lean_rt::views::Expr>> {
        self.alpha_shared.get(&handle.addr()).map(|(_, form)| form.borrow())
    }
    /// Record `form` as the alpha-shared form of term handle `handle`.
    pub(super) fn set_alpha_shared(&mut self, handle: Obj, form: Obj<lean_rt::views::Expr>) {
        self.alpha_shared.insert(handle.borrow().addr(), (handle, form));
    }
    /// Children enter the memo before their parents. Walk backwards so releasing an unused parent also
    /// exposes children owned only by the memo, without traversing or rebuilding a live expression graph.
    fn collect_conversions(&mut self) {
        let held = std::mem::take(&mut self.conv_held);
        let before = held.len();
        let mut kept = Vec::with_capacity(before);
        for o in held.into_iter().rev() {
            if unsafe { sole_reference(o.borrow().raw()) } {
                self.conv.remove(&o.borrow().addr());
            } else {
                kept.push(o);
            }
        }
        kept.reverse();
        self.conv_reclaimed += before - kept.len();
        self.conv_collected = kept.len();
        self.conv_held = kept;
    }
    fn collect_unused(&mut self) {
        self.applications = None;
        let _meter = super::meters::enter(super::meters::Kind::Terms);
        let mut todo: Vec<usize> = self.local.values().chain(self.local_lv.values()).copied()
            .filter(|&o| unsafe { sole_reference(o) && external_data(o) & LOCAL != 0 })
            .map(|o| unsafe { external_data(o) } & !LOCAL).collect();
        while let Some(i) = todo.pop() {
            let slot = &mut self.local_slots[i];
            // Slots may be queued by several shared fields; look up the owning table before reading the object.
            let Some(o) = self.local.get(&slot.id).into_iter().chain(self.local_lv.get(&slot.id)).copied()
                .find(|&o| unsafe { external_data(o) == (i | LOCAL) }) else { continue; };
            if unsafe { !sole_reference(o) } { continue; }
            let map = if unsafe { handle_kind(o) } == K_EXPR { &mut self.local } else { &mut self.local_lv };
            if map.get(&slot.id) != Some(&o) { continue; }
            map.remove(&slot.id);
            let fields = std::mem::take(&mut slot.fields);
            self.free_slots.push(i);
            for field in fields {
                if field == 0 { continue; }
                let mut children_to_release = vec![field as O];
                while let Some(child) = children_to_release.pop() {
                    if child.is_null() || is_scalar(child) { continue; }
                    unsafe {
                        if tag(child) == EXTERNAL && matches!(handle_kind(child), K_EXPR | K_LEVEL)
                            && external_data(child) & LOCAL != 0 {
                            todo.push(external_data(child) & !LOCAL);
                        } else if sole_reference(child) {
                            children(child, &mut children_to_release);
                        }
                    }
                }
                dec(field as O);
            }
            dec(o);
        }
        // Nonpersistent objects can reuse addresses after the cache releases them.
        self.local_durable.clear();
    }
    fn allocation(&mut self) {
        if self.until_collection == 0 {
            self.collect_unused();
            self.until_collection = self.local.len().saturating_add(self.local_lv.len()).max(65536);
        }
        self.until_collection -= 1;
    }
    /// Saved Lean values own their handles independently of the cache. Release unread projected fields
    /// when a module ends, following newly unreferenced children without revisiting retained graphs.
    pub(super) fn collect_lasting(&mut self) {
        self.applications = None;
        let _meter = super::meters::enter(super::meters::Kind::Terms);
        loop {
            let unused = |o: &Option<Obj>| o.as_ref().is_some_and(|o| unsafe { sole_reference(o.borrow().raw()) });
            let mut todo: Vec<_> = self.lasting_objects.iter().enumerate()
                .filter_map(|(i, o)| unused(o).then_some(i)).collect();
            while let Some(i) = todo.pop() {
                if !unused(&self.lasting_objects[i]) { continue; }
                let handle = self.lasting_objects[i].take().expect("an unused handle");
                let o = handle.borrow().raw();
                let id = self.slots[i].id;
                let map = if unsafe { handle_kind(o) } == K_EXPR { &mut self.lasting } else { &mut self.lasting_lv };
                if map.get(&id) == Some(&o) { map.remove(&id); }
                let fields = std::mem::take(&mut self.slots[i].fields);
                self.free_lasting_slots.push(i);
                for field in fields {
                    if field == 0 { continue; }
                    let mut children_to_release = vec![field as O];
                    while let Some(child) = children_to_release.pop() {
                        if child.is_null() || is_scalar(child) { continue; }
                        unsafe {
                            if tag(child) == EXTERNAL && matches!(handle_kind(child), K_EXPR | K_LEVEL) {
                                let slot = external_data(child);
                                if slot & LOCAL == 0 { todo.push(slot); }
                            } else if sole_reference(child) {
                                children(child, &mut children_to_release);
                            }
                        }
                    }
                    dec(field as O);
                }
                drop(handle);
            }
            if !self.collect_field_values() { break; }
        }
    }
    /// Preserve shared children as well as roots, so materialization keeps the sharing of saved Lean values.
    fn collect_field_values(&mut self) -> bool {
        self.lits.retain(|_, value| unsafe {
            let value = value.borrow().raw();
            !sole_reference(value) || {
                let child = ctor_get(value, 0);
                !is_scalar(child) && !sole_reference(child)
            }
        });
        let before = self.lists.len();
        let (slots, indexed) = (&self.slots, &self.lasting_lv);
        self.lists.retain(|_, value| {
            let mut list = value.borrow().raw();
            if is_scalar(list) { return true; }
            while !is_scalar(list) {
                unsafe {
                    if !sole_reference(list) { return true; }
                    let level = ctor_get(list, 0);
                    if !is_scalar(level) {
                        if tag(level) != EXTERNAL || handle_kind(level) != K_LEVEL { return true; }
                        let slot = external_data(level);
                        // Several handles can denote one persisted level. A rebuilt list must reuse this handle.
                        if slot & LOCAL != 0 || indexed.get(&slots[slot].id) != Some(&level) { return true; }
                    }
                    list = ctor_get(list, 1);
                }
            }
            false
        });
        // Dropping a list can expose universe handles owned only by their cache.
        before != self.lists.len()
    }
    /// Make lasting slot `slot` the owner of `object`, the handle of `id`.
    fn cache_lasting(&mut self, kind: usize, id: u32, slot: usize, object: Obj) {
        let object = self.lasting_objects[slot].insert(object).borrow().raw();
        if kind == K_EXPR {
            if self.lasting.insert(id, object).is_some() { self.applications = None; }
        } else {
            self.lasting_lv.insert(id, object);
        }
    }
    fn slot(&mut self, d: usize) -> &mut Slot {
        if d & LOCAL != 0 { &mut self.local_slots[d & !LOCAL] } else { &mut self.slots[d] }
    }
    fn new_slot(&mut self, lasting: bool, id: u32, tag: usize) -> usize {
        let s = Slot { id, tag: tag as u8, data: None, fields: [0; 4] };
        if lasting {
            if let Some(i) = self.free_lasting_slots.pop() {
                self.slots[i] = s;
                i
            } else {
                self.slots.push(s);
                self.lasting_objects.push(None);
                self.slots.len() - 1
            }
        } else {
            if let Some(i) = self.free_slots.pop() {
                self.local_slots[i] = s;
                i | LOCAL
            } else {
                self.local_slots.push(s);
                (self.local_slots.len() - 1) | LOCAL
            }
        }
    }
}

fn expr_tag(n: E) -> usize {
    match n {
        E::BVar(_) => tags::BVAR,
        E::FVar(_) => tags::FVAR,
        E::MVar(_) => tags::MVAR,
        E::Sort(_) => tags::SORT,
        E::Const(..) => tags::CONST,
        E::App(..) => tags::APP,
        E::Lam(..) => tags::LAM,
        E::Pi(..) => tags::FORALL,
        E::Let(..) => tags::LET,
        E::Nat(_) | E::BigNat(_) | E::Str(_) => tags::LIT,
        E::Proj(..) => tags::PROJ,
        E::MData(..) => tags::MDATA,
    }
}
fn level_tag(n: LNode) -> usize {
    match n {
        LNode::Zero => 0,
        LNode::Succ(_) => 1,
        LNode::Max(..) => 2,
        LNode::IMax(..) => 3,
        LNode::Param(_) => 4,
        LNode::MVar(_) => 5,
    }
}

/// Persist the term handles in a retired constant's info and move them to lasting slots.
/// `previous` is another view of the constant whose shared subtrees already have lasting handles.
pub fn make_lasting<C: Core>(h: &mut MetaHost<C>, root: Ref, previous: Ref) -> R<()> {
    let _meter = super::meters::enter(super::meters::Kind::Terms);
    let (root, previous) = (root.raw(), previous.raw());
    if root == previous || is_scalar(root) || root.is_null() { return Ok(()); }
    // Only this traversal keeps transient addresses live; later states may reuse them.
    h.hs.local_durable.clear();
    h.hs.images.update(&h.im);
    let mut todo = vec![(root, previous)];
    let (mut fields, mut prior) = (Vec::new(), Vec::new());
    while let Some((o, previous)) = todo.pop() {
        if o == previous || is_scalar(o) || o.is_null() {
            continue;
        }
        // Image subgraphs contain only stock Lean objects, never native context handles.
        let address = o as usize;
        if h.hs.images.contains(address) { continue; }
        let fresh = if unsafe { is_persistent(o) } { h.hs.durable.insert(address) }
            else { h.hs.local_durable.insert(address) };
        if !fresh { continue; }
        unsafe {
            if tag(o) != EXTERNAL {
                fields.clear(); prior.clear();
                children(o, &mut fields);
                if !is_scalar(previous) && !previous.is_null() { children(previous, &mut prior); }
                todo.extend(fields.iter().enumerate().map(|(i, &field)| (field, prior.get(i).copied().unwrap_or(bx(0)))));
                continue;
            }
            let (k, d) = (handle_kind(o), external_data(o));
            if d & LOCAL == 0 || (k != K_EXPR && k != K_LEVEL) {
                continue;
            }
            let Slot { id, tag: t, .. } = h.hs.local_slots[d & !LOCAL];
            let mut retained = FxHashMap::default();
            let id = if k == K_EXPR {
                let e = Expr(id);
                let st = h.elab_held().m.st_ref();
                if st.ex.has_fvar(e) || st.ex.has_mvar(e) {
                    return trap("a retired constant holds a term of the declaration's local context");
                }
                let e = if st.ex.has_lmvar(e) { retain_expr_lmvars(h, e, &mut retained, &mut FxHashMap::default()) } else { e };
                h.elab_held().m.st().persist(e).expect("the persistent segment is full").0
            } else {
                let l = retain_lmvars(h, Level(id), &mut retained);
                h.elab_held().m.st().lv.persist(l).expect("the persistent segment is full").0
            };
            h.hs.applications = None;
            let slot = h.hs.new_slot(true, id, t as usize);
            // The old slot's fields go with it; the new one has none yet.
            clear_external_fields(o);
            *((o as *mut u8).add(8) as *mut usize) = handle_word(k, h.hs.owner, id);
            *((o as *mut u8).add(16) as *mut usize) = slot;
            h.hs.cache_lasting(k, id, slot, Ref::from_raw(o).to_owned());
        }
    }
    Ok(())
}

/// `l` with each universe metavariable a retained one (`Handles::retained_lmvars`), the same for the same
/// metavariable (`retained`).
fn retain_lmvars<C: Core>(h: &mut MetaHost<C>, l: Level, retained: &mut FxHashMap<u32, Level>) -> Level {
    let lv = &h.elab_held().m.st_ref().lv;
    if !lv.has_mvar(l) {
        return l;
    }
    match lv.get(l) {
        LNode::MVar(m) => {
            if let Some(&r) = retained.get(&m) {
                return r;
            }
            let k = h.hs.retained_lmvars.len() as u64;
            let names = &mut h.elab_held().m.st().names;
            let base = names.str(crate::name::Name::ANON, "_leap_retained_lmvar");
            let n = names.num(base, k);
            h.hs.retained_lmvars.insert(n);
            let r = h.elab_held().m.st().lv.param(n);
            retained.insert(m, r);
            r
        }
        LNode::Succ(a) => {
            let a = retain_lmvars(h, a, retained);
            h.elab_held().m.st().lv.succ(a)
        }
        LNode::Max(a, b) | LNode::IMax(a, b) => {
            let imax = matches!(lv.get(l), LNode::IMax(..));
            let (a, b) = (retain_lmvars(h, a, retained), retain_lmvars(h, b, retained));
            let lv = &mut h.elab_held().m.st().lv;
            if imax { lv.imax_raw(a, b) } else { lv.max_raw(a, b) }
        }
        LNode::Zero | LNode::Param(_) => l,
    }
}

/// `e` (without free variables or term metavariables) with its universe metavariables retained (`retain_lmvars`).
fn retain_expr_lmvars<C: Core>(h: &mut MetaHost<C>, e: Expr, retained: &mut FxHashMap<u32, Level>, memo: &mut FxHashMap<Expr, Expr>) -> Expr {
    if !h.elab_held().m.st_ref().ex.has_lmvar(e) {
        return e;
    }
    if let Some(&r) = memo.get(&e) {
        return r;
    }
    let n = h.elab_held().m.st_ref().get(e);
    let r = match n {
        E::Sort(l) => {
            let l = retain_lmvars(h, l, retained);
            h.elab_held().m.st().sort(l)
        }
        E::Const(c, us) => {
            let us: Vec<Level> = h.elab_held().m.st_ref().lv.list_get(us).to_vec();
            let us: Vec<Level> = us.into_iter().map(|u| retain_lmvars(h, u, retained)).collect();
            h.elab_held().m.st().cnst(c, &us)
        }
        E::App(f, a) => {
            let (f, a) = (retain_expr_lmvars(h, f, retained, memo), retain_expr_lmvars(h, a, retained, memo));
            h.elab_held().m.st().app(f, a)
        }
        E::Lam(x, bi, t, b) => {
            let (t, b) = (retain_expr_lmvars(h, t, retained, memo), retain_expr_lmvars(h, b, retained, memo));
            h.elab_held().m.st().lam(x, bi, t, b)
        }
        E::Pi(x, bi, t, b) => {
            let (t, b) = (retain_expr_lmvars(h, t, retained, memo), retain_expr_lmvars(h, b, retained, memo));
            h.elab_held().m.st().pi(x, bi, t, b)
        }
        E::Let(x, t, v, b, nd) => {
            let (t, v, b) = (retain_expr_lmvars(h, t, retained, memo), retain_expr_lmvars(h, v, retained, memo), retain_expr_lmvars(h, b, retained, memo));
            h.elab_held().m.st().mk(E::Let(x, t, v, b, nd))
        }
        E::MData(kv, y) => {
            let y = retain_expr_lmvars(h, y, retained, memo);
            h.elab_held().m.st().mk(E::MData(kv, y))
        }
        E::Proj(s2, i, y) => {
            let y = retain_expr_lmvars(h, y, retained, memo);
            h.elab_held().m.st().mk(E::Proj(s2, i, y))
        }
        _ => e,
    };
    memo.insert(e, r);
    r
}

/// The handle of store term `e`.
#[inline]
pub fn expr<C: Core>(h: &mut MetaHost<C>, e: Expr) -> Obj {
    term(h, e).erase()
}

/// The handle of store term `e`, a Lean `Expr`.
#[inline]
pub fn term<C: Core>(h: &mut MetaHost<C>, e: Expr) -> Obj<lean_rt::views::Expr> {
    let _meter = super::meters::enter(super::meters::Kind::Terms);
    let lasting = h.elab_held().m.st_ref().ex.is_lasting(e);
    let map = if lasting { &h.hs.lasting } else { &h.hs.local };
    if let Some(&o) = map.get(&e.0) {
        return unsafe { Ref::from_raw(o).cast() }.to_owned();
    }
    unsafe { expr_uncached(h, e, lasting).cast() }
}

/// Make the objects that present the engine's terms to Lean code (handles, level lists, literals, metadata) without
/// counting them: stock's Lean code holds the terms themselves, and the engine counted the work that made them
/// (ideas/heartbeats.md, rule 2). The objects of persisted terms are kept for the process, so counting them would
/// also make a command's count depend on the modules its process ran before (rule 6).
pub(super) fn uncounted<T>(f: impl FnOnce() -> T) -> T {
    let beats = lean_rt::obj::heartbeats();
    let r = f();
    lean_rt::obj::set_heartbeats(beats);
    r
}

/// A new handle, which its table keeps (the lasting slot or the local map own one reference).
fn new_handle(h: &mut Handles, kind: usize, id: u32, lasting: bool, t: usize) -> Obj {
    let d = h.new_slot(lasting, id, t);
    let o = uncounted(|| unsafe { Obj::from_raw(alloc_external_fields(handle_word(kind, h.owner, id), d, t)) });
    let r = o.clone();
    if lasting { h.cache_lasting(kind, id, d, o); }
    else if kind == K_EXPR { h.local.insert(id, o.into_raw()); }
    else { h.local_lv.insert(id, o.into_raw()); }
    r
}

#[cold]
fn expr_uncached<C: Core>(h: &mut MetaHost<C>, e: Expr, lasting: bool) -> Obj {
    if !lasting { h.hs.allocation(); }
    let t = expr_tag(h.elab_held().m.st_ref().get(e));
    new_handle(&mut h.hs, K_EXPR, e.0, lasting, t)
}

pub fn level<C: Core>(h: &mut MetaHost<C>, l: Level) -> Obj<lean_rt::views::Level> {
    // Lean IR can copy a known nullary constructor without retaining it.
    if l == crate::level::LevelStore::ZERO { return Obj::<lean_rt::views::Level>::zero_impl(); }
    let _meter = super::meters::enter(super::meters::Kind::Terms);
    let lasting = h.elab_held().m.st_ref().lv.is_lasting(l);
    let map = if lasting { &h.hs.lasting_lv } else { &h.hs.local_lv };
    if let Some(&o) = map.get(&l.0) {
        return unsafe { Ref::from_raw(o).cast() }.to_owned();
    }
    if !lasting { h.hs.allocation(); }
    let t = match h.elab_held().m.st_ref().lv.get(l) {
        LNode::Param(n) if h.hs.retained_lmvars.contains(&n) => level_tag(LNode::MVar(0)),
        n => level_tag(n),
    };
    unsafe { new_handle(&mut h.hs, K_LEVEL, l.0, lasting, t).cast() }
}

fn levels<C: Core>(h: &mut MetaHost<C>, ls: Levels) -> Obj {
    if let Some(value) = h.hs.lists.get(&ls.0) {
        return value.clone();
    }
    let v: Vec<Level> = h.elab_held().m.st_ref().lv.list_get(ls).to_vec();
    let mut l = Obj::scalar(0);
    for u in v.into_iter().rev() {
        let u = level(h, u).erase();
        l = uncounted(|| Obj::ctor(1, [u, l], 0));
    }
    if h.elab_held().m.st_ref().lv.list_is_lasting(ls) {
        h.hs.lists.insert(ls.0, l.clone());
    }
    l
}

/// A generation of `Handles::fvar_alts` no handles had before.
fn next_alts_generation() -> u64 {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

/// The Lean name of an engine free variable, metavariable or universe metavariable.
fn var_name(map: &mut FxHashMap<u32, O>, back: &mut FxHashMap<NameKey, u32>, generated: &mut FxHashMap<u32, O>, prefix_obj: &mut O, prefix: &str, i: u32) -> O {
    if let Some(&o) = map.get(&i) {
        return o;
    }
    let o = *generated.entry(i).or_insert_with(|| {
        if prefix_obj.is_null() { *prefix_obj = mk_cached_name_str(bx(0), prefix); }
        mk_cached_name_num(*prefix_obj, i as usize)
    });
    map.insert(i, o);
    back.insert(NameKey(o), i);
    o
}
impl Handles {
    /// Probe the metavariable maps. Their keys remain alive in `generated_names` or `variable_names`.
    pub(super) fn known_mvar(&self, name: Ref<'_, lean_rt::views::Name>, level: bool) -> Option<u32> {
        let map = if level { &self.metavariable_names.levels } else { &self.metavariable_names.exprs };
        map.get(&NameKey(name.raw())).copied()
    }

    /// Whether `name` is the name the engine gave its metavariable `i`.
    pub fn generated_mvar_name(&self, i: u32, name: Ref) -> bool {
        self.generated_names[1].get(&i).is_some_and(|&o| unsafe { lean_rt::name::name_eq(Ref::from_raw(o), name) })
    }

    /// Name a metavariable created by Lean's `MkBinding` from its caller's name generator.
    pub(super) fn binding_mvar_name(&mut self, i: u32, name: O) {
        assert!(!self.mvar_name.contains_key(&i));
        self.variable_names.0.push(unsafe { Obj::from_raw(name) });
        self.mvar_name.insert(i, name);
        self.bind_lean_mvar(name, i, false);
    }
}

/// The Lean name of the engine's free variable `i`, a reference of its own to the name the map borrows.
pub fn fvar_name<C: Core>(h: &mut MetaHost<C>, i: u32) -> Obj<lean_rt::views::Name> {
    if let Some(index) = i.checked_sub(crate::meta::synth::TC_FVAR_BASE) {
        // Table keys use loose free variables to number the goal's assignable metavariables.
        let names = &mut h.elab_held().m.st().names;
        let prefix = names.of("_tc");
        let name = names.num(prefix, u64::from(index));
        return unsafe { name_obj(h, name).cast() };
    }
    if let Some(&name) = h.hs.fvar_name.get(&i) {
        return unsafe { Ref::from_raw(name).cast() }.to_owned();
    }
    let root = h.elab_held().m.st_ref().fvar_root(i);
    let name = var_name(&mut h.hs.fvar_name, &mut h.hs.fvar_of, &mut h.hs.generated_names[0],
        &mut h.hs.generated_prefixes[0], "_leap_fvar", root);
    if i != root {
        h.hs.fvar_name.insert(i, name);
        h.hs.add_fvar_alt(NameKey(name), root, i);
    }
    unsafe { Ref::from_raw(name).cast() }.to_owned()
}
/// The Lean name of the engine's metavariable `i`, as [`fvar_name`].
pub fn mvar_name<C: Core>(h: &mut MetaHost<C>, i: u32) -> Obj<lean_rt::views::Name> {
    let name = var_name(&mut h.hs.mvar_name, &mut h.hs.metavariable_names.exprs, &mut h.hs.generated_names[1], &mut h.hs.generated_prefixes[1], "_leap_mvar", i);
    unsafe { Ref::from_raw(name).cast() }.to_owned()
}
/// The Lean name of the engine's universe metavariable `i`, as [`fvar_name`].
pub fn lmvar_name<C: Core>(h: &mut MetaHost<C>, i: u32) -> Obj<lean_rt::views::Name> {
    if h.hs.named_levels.seen.insert(i) {
        h.hs.named_levels.log.push(i);
    }
    let name = var_name(&mut h.hs.lmvar_name, &mut h.hs.metavariable_names.levels, &mut h.hs.generated_names[2], &mut h.hs.generated_prefixes[2], "_leap_lmvar", i);
    unsafe { Ref::from_raw(name).cast() }.to_owned()
}

pub(super) fn bi_byte(b: BI) -> u64 {
    match b {
        BI::Default => 0,
        BI::Implicit => 1,
        BI::StrictImplicit => 2,
        BI::Inst => 3,
    }
}

/// The engine term or universe level a live handle `o` stands for: `(kind, id)`.
pub(super) fn handle_id(o: Ref) -> R<(usize, u32)> {
    let (k, _) = live(o)?;
    if k != K_EXPR && k != K_LEVEL {
        return trap(format!("an external object of kind {k} as a handle"));
    }
    Ok((k, unsafe { handle_store_id(o.raw()) }))
}

/// The kind and data of a live external object (a handle's data is its slot index).
fn live(o: Ref) -> R<(usize, usize)> {
    let (k, d) = unsafe { (handle_kind(o.raw()), external_data(o.raw())) };
    if k == K_DEAD {
        return trap("use of an engine term from an earlier declaration");
    }
    Ok((k, d))
}

/// Construct an application directly in the term store when both children are native views. The returned
/// handle shares the store's immutable term and its cached fields, including unchanged application spines.
#[inline]
pub fn app<C: Core>(rt: &mut Rt<MetaHost<C>>, f: Obj, a: Obj) -> R<Obj> {
    let (f, a) = (super::lazy_value::resolve_owned(rt, f)?, super::lazy_value::resolve_owned(rt, a)?);
    if f.borrow().is_external() && a.borrow().is_external() {
        let (fk, _) = live(f.borrow())?;
        let (ak, _) = live(a.borrow())?;
        if fk == K_EXPR && ak == K_EXPR {
            let (f_id, a_id) = unsafe { (handle_store_id(f.borrow().raw()), handle_store_id(a.borrow().raw())) };
            let i = (f_id.wrapping_mul(31) ^ a_id) as usize & 255;
            // Persisting a local application can change the result of interning the same pair.
            let persisted = rt.elab().m.st_ref().ex.persisted_len();
            let out = if let Some(row) = rt.host.hs.applications.as_ref().map(|rows| rows[i])
                && !row.result.is_null() && (row.fun, row.arg, row.persisted) == (f_id, a_id, persisted)
            {
                unsafe { Ref::from_raw(row.result) }.to_owned()
            } else {
                let value = rt.elab().m.st().app(Expr(f_id), Expr(a_id));
                let out = expr(&mut rt.host, value);
                let rows = rt.host.hs.applications.get_or_insert_with(|| Box::new([Application::default(); 256]));
                rows[i] = Application { fun: f_id, arg: a_id, persisted, result: out.borrow().raw() };
                out
            };
            drop((f, a));
            return Ok(out);
        }
    }
    Ok(unsafe { Obj::from_raw(rt.expr_app_object(f.into_raw(), a.into_raw())?) })
}

/// `case` on a handle.
#[inline]
pub fn case_tag<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref) -> R<usize> {
    // A lazy value root: Lean's own `Expr` of its value.
    let o = super::lazy_value::resolve(rt, o)?;
    if !o.is_external() { return Ok(o.tag() as usize); }
    let (k, d) = live(o)?;
    match k {
        K_EXPR | K_LEVEL => Ok(rt.host.hs.slot(d).tag as usize),
        // `ModuleData`'s one constructor, and a lazy simp trie's.
        super::env::K_MODULE_DATA | super::simp::trie::lazy::K_LAZY_TRIE => Ok(0),
        _ => trap(format!("case on an external object of kind {k}")),
    }
}

/// `proj[i]` on a handle: a field its slot owns, borrowed as long as the handle.
#[inline]
pub fn proj<'a, C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref<'a>, i: usize) -> R<Ref<'a>> {
    let _meter = super::meters::enter(super::meters::Kind::Terms);
    let o = super::lazy_value::resolve(rt, o)?;
    if !o.is_external() { return Ok(o.field(i)); }
    let (k, d) = live(o)?;
    if (k == K_EXPR || k == K_LEVEL) && i < 4 {
        let field = rt.host.hs.slot(d).fields[i];
        if field != 0 { return Ok(unsafe { Ref::from_raw(field as O) }); }
    }
    proj_uncached(rt, o, i, k, d).map(|r| unsafe { Ref::from_raw(r) })
}

/// Materialize a handle field, including the constants map's current-module projection.
#[cold]
fn proj_uncached<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref, i: usize, k: usize, d: usize) -> R<O> {
    // The constants map (`SMap`): `map₁`, the imported constants, and `map₂`, the current module's, are materialized.
    if k == super::env::K_CONSTS && i == 0 {
        return super::env::imported_constant_map(rt, o.raw());
    }
    if k == super::env::K_CONSTS && i == 1 {
        return super::env::module_constant_map(rt, o.raw());
    }
    // `Environment.const2ModIdx` (a `Std.HashMap`, its `Raw` at run time: `size` and `buckets`) of the handle's
    // context, materialized.
    if k == super::env::K_MODULES {
        let map = super::env::handle_const2modidx(rt, o.raw())?;
        let field = unsafe { ctor_get(map, i) };
        return Ok(field);
    }
    // An artifact image's `ModuleData`, its fields made on first projection.
    if k == super::simp::trie::lazy::K_LAZY_TRIE {
        return super::simp::trie::lazy::field(rt, o, i).map(Ref::raw);
    }
    if k == super::env::K_MODULE_DATA {
        return super::env::module_data_field(rt, o.raw(), i);
    }
    // A collection of `Environment.asyncConstsMap`, materialized.
    if k == super::env::K_ASYNC_CONSTS {
        return super::env::async_consts_field(rt, o.raw(), i);
    }
    if k != K_EXPR && k != K_LEVEL {
        return trap(format!("projection of an external object of kind {k}"));
    }
    let h = &mut rt.host;
    let id = h.hs.slot(d).id;
    let r = proj_go(h, k, id, i)?.into_raw();
    if i < 4 {
        // The slot owns its field; projections borrow it, as they do a Lean constructor's field. The object carries a
        // borrowed copy for native code, which the slot outlives or clears (`end_declaration`).
        h.hs.slot(d).fields[i] = r as usize;
        unsafe { set_external_field(o.raw(), i, r) };
    }
    Ok(r)
}
fn proj_go<C: Core>(h: &mut MetaHost<C>, k: usize, id: u32, i: usize) -> R<Obj> {
    match k {
        K_EXPR => {
            let e = Expr(id);
            let n = h.elab_held().m.st_ref().get(e);
            Ok(match (n, i) {
                (E::BVar(j), 0) => Obj::scalar(j as usize),
                (E::FVar(x), 0) => fvar_name(h, x).erase(),
                (E::MVar(m), 0) => mvar_name(h, m).erase(),
                (E::Sort(l), 0) => level(h, l).erase(),
                (E::Const(c, _), 0) => name_obj(h, c),
                (E::Const(_, us), 1) => levels(h, us),
                (E::App(f, _), 0) => expr(h, f),
                (E::App(_, a), 1) => expr(h, a),
                (E::Lam(x, _, _, _) | E::Pi(x, _, _, _), 0) => name_obj(h, x),
                (E::Lam(_, _, t, _) | E::Pi(_, _, t, _), 1) => expr(h, t),
                (E::Lam(_, _, _, b) | E::Pi(_, _, _, b), 2) => expr(h, b),
                (E::Let(x, ..), 0) => name_obj(h, x),
                (E::Let(_, t, ..), 1) => expr(h, t),
                (E::Let(_, _, v, ..), 2) => expr(h, v),
                (E::Let(_, _, _, b, _), 3) => expr(h, b),
                (E::Nat(_) | E::BigNat(_) | E::Str(_), 0) => literal(h, e, n),
                (E::Proj(s, _, _), 0) => name_obj(h, s),
                (E::Proj(_, j, _), 1) => projection_index(h, j),
                (E::Proj(_, _, y), 2) => expr(h, y),
                (E::MData(kv, _), 0) => kvmap(h, kv),
                (E::MData(_, y), 1) => expr(h, y),
                _ => return trap(format!("field {i} of {n:?}")),
            })
        }
        K_LEVEL => {
            let l = Level(id);
            Ok(match (h.elab_held().m.st_ref().lv.get(l), i) {
                (LNode::Succ(u), 0) | (LNode::Max(u, _), 0) | (LNode::IMax(u, _), 0) => level(h, u).erase(),
                (LNode::Max(_, v), 1) | (LNode::IMax(_, v), 1) => level(h, v).erase(),
                (LNode::Param(n), 0) => name_obj(h, n),
                (LNode::MVar(m), 0) => lmvar_name(h, m).erase(),
                (n, _) => return trap(format!("field {i} of level {n:?}")),
            })
        }
        _ => trap(format!("projection of an external object of kind {k}")),
    }
}

/// The Lean name of `n` (`syntax::lean_name`, owned).
fn name_obj<C: Core>(h: &mut MetaHost<C>, n: crate::name::Name) -> Obj {
    unsafe { Obj::from_raw(lean_name(h, n)) }
}

pub(super) fn projection_index<C: Core>(h: &mut MetaHost<C>, index: ProjIndex) -> Obj {
    match index {
        ProjIndex::Small(i) => Obj::scalar(i as usize),
        ProjIndex::Big(i) => {
            let n = &h.elab_held().m.st_ref().ex.bignats[i as usize];
            uncounted(|| unsafe { Obj::from_raw(lean_rt::prims::num::mk_nat(num_bigint::BigInt::from(n.clone()))) })
        }
    }
}

pub(super) fn literal<C: Core>(h: &mut MetaHost<C>, e: Expr, n: E) -> Obj {
    if let Some(value) = h.hs.lits.get(&e.0) {
        return value.clone();
    }
    let st = h.elab_held().m.st_ref();
    let (o, lasting) = uncounted(|| {
        let (t, v) = match n {
            E::Nat(k) => (0, lean_rt::prims::num::mk_nat_u64(k)),
            E::BigNat(i) => (0, lean_rt::prims::num::mk_nat(num_bigint::BigInt::from(st.ex.bignats[i as usize].clone()))),
            E::Str(i) => (1, mk_string(&st.ex.strs[i as usize])),
            _ => unreachable!(),
        };
        (Obj::ctor(t, [unsafe { Obj::from_raw(v) }], 0), st.ex.is_lasting(e))
    });
    if lasting {
        h.hs.lits.insert(e.0, o.clone());
    }
    o
}

/// `sproj[n, off]` on a handle: the cached `data` (offset 0), a binder's `BinderInfo` or a let's `nonDep`
/// (offset 8).
pub fn sproj<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref, _n: usize, off: usize) -> R<u64> {
    let o = super::lazy_value::resolve(rt, o)?;
    if !o.is_external() {
        let n = o.num_objs();
        return Ok(if off == 0 { o.scalar_field::<u64>(n, 0) } else { o.scalar_field::<u8>(n, off) as u64 });
    }
    let (k, d) = live(o)?;
    match (k, off) {
        (K_EXPR, 0) => expr_data(rt, o),
        (K_EXPR, 8) => Ok(match {
            let id = rt.host.hs.slot(d).id;
            rt.elab().m.st_ref().get(Expr(id))
        } {
            E::Lam(_, b, _, _) | E::Pi(_, b, _, _) => bi_byte(b),
            E::Let(_, _, _, _, nd) => nd as u64,
            n => return trap(format!("scalar field of {n:?}")),
        }),
        (K_LEVEL, 0) => level_data(rt, o),
        // `SMap.stage₁`: false, as for every environment after its imports.
        (super::env::K_CONSTS, 0) => Ok(0),
        (super::env::K_MODULE_DATA, 0) => Ok(super::env::module_data_is_module(rt, o.raw())),
        _ => trap(format!("scalar projection at {off} of an external object of kind {k}")),
    }
}

/// The application head and argument count, without materializing handles for intermediate nodes.
pub fn app_spine<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref, mdata: bool) -> R<(Expr, usize)> {
    let mut e = match super::lazy_value::term(&mut rt.host, o) {
        Some(e) => e,
        None => {
            let (kind, slot) = live(o)?;
            if kind != K_EXPR { return trap("application spine of a non-expression handle"); }
            Expr(rt.host.hs.slot(slot).id)
        }
    };
    let st = rt.elab().m.st_ref();
    let mut n = 0;
    loop {
        match st.get(e) {
            E::App(f, _) => { e = f; n += 1; }
            E::MData(_, body) if mdata => e = body,
            _ => return Ok((e, n)),
        }
    }
}

/// Variable flags and the loose bound variable range in Lean's `Expr.data` layout, without its hash.
pub fn expr_flags<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref) -> R<u64> {
    let o = super::lazy_value::resolve(rt, o)?;
    if !o.is_external() {
        return Ok(o.scalar_field::<u64>(o.num_objs(), 0) & (u64::MAX << 40));
    }
    let (kind, slot) = live(o)?;
    if kind != K_EXPR { return trap("expression flags of a non-expression handle"); }
    let e = Expr(rt.host.hs.slot(slot).id);
    let info = rt.elab().m.st_ref().ex.properties(e);
    Ok(((info.flags() & 15) as u64) << 40 | (info.lbr() as u64) << 44)
}

/// The loose bound variable range, read from the representation that already holds the expression.
pub fn expr_range<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref) -> R<u32> {
    let o = super::lazy_value::resolve(rt, o)?;
    if !o.is_external() {
        return Ok((o.scalar_field::<u64>(o.num_objs(), 0) >> 44) as u32);
    }
    let (kind, slot) = live(o)?;
    if kind != K_EXPR { return trap("bound variable range of a non-expression handle"); }
    let e = Expr(rt.host.hs.slot(slot).id);
    Ok(rt.elab().m.st_ref().ex.properties(e).lbr())
}

/// Lean's `Expr.data` of a term, a handle or one of Lean's objects.
pub fn expr_data<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref) -> R<u64> {
    let o = super::lazy_value::resolve(rt, o)?;
    if !o.is_external() {
        return Ok(o.scalar_field::<u64>(o.num_objs(), 0));
    }
    let (_, d) = live(o)?;
    if let Some(v) = rt.host.hs.slot(d).data {
        return Ok(v);
    }
    let t = case_tag(rt, o)?;
    let nobj = [1, 1, 1, 1, 2, 2, 3, 3, 4, 1, 2, 3][t];
    let v = match t {
        tags::FVAR | tags::MVAR | tags::SORT | tags::CONST | tags::APP | tags::LAM | tags::FORALL | tags::LET => {
            use super::terms::constructors as c;
            let mut args = [Ref::scalar(0); 4];
            let first = usize::from(matches!(t, tags::LAM | tags::FORALL | tags::LET));
            for (i, arg) in args.iter_mut().enumerate().take(nobj).skip(first) { *arg = proj(rt, o, i)?; }
            // The handle's fields are of the constructor's types.
            unsafe {
                match t {
                    tags::FVAR | tags::MVAR => c::variable_data(args[0].cast(), t),
                    tags::SORT => c::sort_data(rt, args[0].cast())?,
                    tags::CONST => c::const_data(rt, args[0].cast(), args[1].cast())?,
                    tags::APP => c::app_data(rt, args[0].cast(), args[1].cast())?,
                    tags::LET => c::binding_data(rt, args[1].cast(), Some(args[2].cast()), args[3].cast())?,
                    _ => c::binding_data(rt, args[1].cast(), None, args[2].cast())?,
                }
            }
        }
        _ => {
            let args: Vec<u64> = (0..nobj).map(|i| proj(rt, o, i).map(|x| x.raw() as u64)).collect::<R<_>>()?;
            let r = super::owned(rt.call_borrowing(rt.host.hs.expr_ctor[t], &args))?;
            r.borrow().scalar_field::<u64>(r.borrow().num_objs(), 0)
        }
    };
    rt.host.hs.slot(d).data = Some(v);
    Ok(v)
}

/// Lean's own object for a handle (an `Expr` or a `Level`): its constructor applied to the handle's fields, which may
/// be handles still.
pub fn native_term<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref) -> R<Obj> {
    let _meter = super::meters::enter(super::meters::Kind::Terms);
    let o = super::lazy_value::resolve(rt, o)?;
    if !o.is_external() { return Ok(o.to_owned()); }
    let (k, _) = live(o)?;
    let t = case_tag(rt, o)?;
    let (nobj, f) = match k {
        K_EXPR => ([1, 1, 1, 1, 2, 2, 3, 3, 4, 1, 2, 3][t], rt.host.hs.expr_ctor[t]),
        // `Level.zero` is the scalar 0.
        K_LEVEL if t == 0 => return Ok(Obj::scalar(0)),
        K_LEVEL => ([0, 1, 2, 2, 1, 1][t], rt.host.hs.level_ctor[t]),
        _ => return trap(format!("an external object of kind {k} as a term")),
    };
    let fields: Vec<Ref> = (0..nobj).map(|i| proj(rt, o, i)).collect::<R<_>>()?;
    let binder = (k == K_EXPR && (t == tags::LAM || t == tags::FORALL || t == tags::LET)).then(|| sproj(rt, o, nobj, 8)).transpose()?;
    // Compacted images contain ordinary Lean objects, even when the runtime overrides a constructor
    // with a native view. Transfer the references expected by the original constructor's signature.
    let params = &rt.fns[f as usize].head.as_ref().expect("term constructor").params;
    let mut args: Vec<u64> = fields.iter().copied().zip(params)
        .map(|(x, p)| if p.ty.is_obj() && !p.borrow { x.to_owned().into_raw() as u64 } else { x.raw() as u64 }).collect();
    args.extend(binder);
    super::owned(rt.call_ir(f, &args))
}

/// Lean's own object for an `Expr` handle.
pub fn native_expr<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref<lean_rt::views::Expr>) -> R<Obj<lean_rt::views::Expr>> {
    native_term(rt, o.erase()).map(|t| unsafe { t.cast() })
}

/// Lean's `Level.data` of a level handle: that of Lean's constructor applied to its fields.
pub fn level_data<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref) -> R<u64> {
    let (_, d) = live(o)?;
    if let Some(v) = rt.host.hs.slot(d).data {
        return Ok(v);
    }
    let t = case_tag(rt, o)?;
    let v = if t == 0 { 2221 } else {
        let nobj = [0, 1, 2, 2, 1, 1][t];
        let mut args = [Ref::scalar(0); 2];
        for (i, arg) in args.iter_mut().enumerate().take(nobj) { *arg = proj(rt, o, i)?; }
        use super::terms::constructors as c;
        // The handle's fields are of the constructor's types.
        unsafe {
            match t {
                1 => c::level_succ_data(rt, args[0].cast())?,
                2 | 3 => c::level_max_data(rt, t == 3, args[0].cast(), args[1].cast())?,
                4 => c::level_param_data(args[0].cast()),
                _ => c::level_mvar_data(args[0].cast()),
            }
        }
    };
    rt.host.hs.slot(d).data = Some(v);
    Ok(v)
}

/// The store term of a Lean `Expr` (a handle or Lean's object, borrowed). `mdata` is dropped: the engine
/// has no metadata, and Lean's `whnf`, `isDefEq` and `inferType` look through it.
pub fn to_expr<C: Core>(h: &mut MetaHost<C>, o: Ref) -> R<Expr> {
    let _meter = super::meters::enter(super::meters::Kind::Terms);
    if let Some(e) = super::lazy_value::term(h, o) { return Ok(e); }
    if o.is_external() {
        let (kind, _) = live(o)?;
        return if kind == K_EXPR { Ok(remap_external_expr(h, Expr(unsafe { handle_store_id(o.raw()) }))) }
            else { trap(format!("an external object of kind {kind} as a term")) };
    }
    if h.hs.conv_held.len() > h.hs.conv_collected.saturating_mul(2).max(1 << 16) {
        h.hs.collect_conversions();
    }
    to_expr_go(h, o)
}

fn remap_level(lv: &mut crate::level::LevelStore, l: Level, aliases: &FxHashMap<u32, u32>) -> Level {
    if aliases.is_empty() || !lv.has_mvar(l) { return l; }
    match lv.get(l) {
        LNode::MVar(i) => aliases.get(&i).map_or(l, |&j| lv.mvar(j)),
        LNode::Succ(a) => {
            let a = remap_level(lv, a, aliases);
            lv.succ(a)
        }
        LNode::Max(a, b) | LNode::IMax(a, b) => {
            let imax = matches!(lv.get(l), LNode::IMax(..));
            let (a, b) = (remap_level(lv, a, aliases), remap_level(lv, b, aliases));
            if imax { lv.imax_raw(a, b) } else { lv.max_raw(a, b) }
        }
        _ => l,
    }
}

/// The conversions of external handles in the current Lean context: a result computed for another context must not
/// be reused here.
fn scope<C: Core>(h: &mut MetaHost<C>) -> &mut ScopedAliases {
    let seq = h.sync.versions.last().map(|v| v.seq);
    let key = (seq, h.elab_held().m.assignment_revision());
    if h.hs.scoped_aliases.as_ref().is_none_or(|scope| scope.key != key) {
        h.hs.scoped_aliases = Some(ScopedAliases { key, exprs: FxHashMap::default(), levels: FxHashMap::default() });
    }
    h.hs.scoped_aliases.as_mut().expect("scoped aliases initialized")
}

/// The metavariable the engine's `old` stands for in the current Lean context: the one Lean binds its name to now,
/// unless `old` keeps its own identity there, as a native metavariable declared in that context or made after its
/// synchronization.
fn scoped_expr_alias<C: Core>(h: &mut MetaHost<C>, old: u32) -> Option<u32> {
    let current = h.hs.expr_alias(old)?;
    let declared = h.elab_held().m.mdecl(old).declared();
    let kept = declared && h.sync.versions.last().is_none_or(|v| (old as usize) >= v.mvars || v.declared.contains(&old));
    (!kept).then_some(current)
}

/// The universe metavariable the engine's `old` stands for in the current Lean context, as `scoped_expr_alias`.
fn scoped_level_alias<C: Core>(h: &mut MetaHost<C>, old: u32) -> Option<u32> {
    let current = h.hs.level_alias(old)?;
    if h.elab_held().m.lmvar_depth(old) == u32::MAX { return Some(current); }
    let seq = h.sync.versions.last().map(|v| v.seq);
    if h.hs.level_seen.as_ref().is_none_or(|(seen_seq, _)| *seen_seq != seq) {
        let seen = h.sync.versions.last().map(|v| h.hs.named_levels.log.iter().take(v.llog).copied().collect())
            .unwrap_or_default();
        h.hs.level_seen = Some((seq, std::rc::Rc::new(seen)));
    }
    let named = h.hs.level_seen.as_ref().expect("level names initialized").1.contains(&old);
    let realiased = named && h.sync.versions.last().is_some_and(|v| !v.lmvars.contains(&old));
    realiased.then_some(current)
}

/// The metavariables and universe metavariables of `e`, which the declaration's terms keep.
fn term_mvars<C: Core>(h: &mut MetaHost<C>, e: Expr) -> std::rc::Rc<(Vec<u32>, Vec<u32>)> {
    if let Some(found) = h.hs.term_mvars.get(&e) { return found.clone(); }
    let st = h.elab_held().m.st_ref();
    let (mut exprs, mut levels) = (Vec::new(), Vec::new());
    let (mut seen, mut seen_levels) = (FxHashSet::default(), FxHashSet::default());
    let mut level = |l: Level, levels: &mut Vec<u32>| {
        let mut todo = vec![l];
        while let Some(l) = todo.pop() {
            if !st.lv.has_mvar(l) || !seen_levels.insert(l) { continue; }
            match st.lv.get(l) {
                LNode::MVar(i) => levels.push(i),
                LNode::Succ(a) => todo.push(a),
                LNode::Max(a, b) | LNode::IMax(a, b) => todo.extend([a, b]),
                _ => {}
            }
        }
    };
    let mut todo = vec![e];
    while let Some(x) = todo.pop() {
        if !st.ex.has_any_mvar(x) || !seen.insert(x) { continue; }
        match st.get(x) {
            E::MVar(i) => exprs.push(i),
            E::Sort(l) => level(l, &mut levels),
            E::Const(_, us) => for &l in st.lv.list_get(us) { level(l, &mut levels) },
            E::App(f, a) => todo.extend([f, a]),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
            E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            E::Proj(_, _, y) | E::MData(_, y) => todo.push(y),
            _ => {}
        }
    }
    let found = std::rc::Rc::new((exprs, levels));
    h.hs.term_mvars.insert(e, found.clone());
    found
}

/// Resolve an external handle's metavariables against the current Lean context. Pure Lean constructors resolve names
/// during conversion; a handle can have been constructed before Lean rebound a name.
fn remap_external_expr<C: Core>(h: &mut MetaHost<C>, e: Expr) -> Expr {
    if !h.hs.rebound_names || !h.elab_held().m.st_ref().ex.has_any_mvar(e) { return e; }
    if let Some(&r) = scope(h).exprs.get(&e) { return r; }
    let vars = term_mvars(h, e);
    let mut aliases = Aliases::default();
    for &i in &vars.0 {
        if let Some(j) = scoped_expr_alias(h, i) { aliases.exprs.insert(i, j); }
    }
    for &i in &vars.1 {
        if let Some(j) = scoped_level_alias(h, i) { aliases.levels.insert(i, j); }
    }
    let r = if aliases.is_empty() { e } else {
        h.elab_held().m.st().replace(e, &mut |st, sub, _| match st.get(sub) {
            E::MVar(i) => aliases.exprs.get(&i).map(|&j| st.mvar(j)),
            E::Sort(l) => {
                let new = remap_level(&mut st.lv, l, &aliases.levels);
                (new != l).then(|| st.sort(new))
            }
            E::Const(n, us) if !aliases.levels.is_empty() && st.lv.list_flags(us) & crate::level::HAS_MVAR != 0 => {
                let old = st.lv.list_get(us).to_vec();
                let new: Vec<_> = old.iter().map(|&l| remap_level(&mut st.lv, l, &aliases.levels)).collect();
                (old != new).then(|| st.cnst(n, &new))
            }
            _ => None,
        })
    };
    scope(h).exprs.insert(e, r);
    r
}

fn remap_external_level<C: Core>(h: &mut MetaHost<C>, l: Level) -> Level {
    if !h.hs.rebound_names || !h.elab_held().m.st_ref().lv.has_mvar(l) { return l; }
    if let Some(&r) = scope(h).levels.get(&l) { return r; }
    let mut levels = Vec::new();
    let mut todo = vec![l];
    while let Some(x) = todo.pop() {
        let lv = &h.elab_held().m.st_ref().lv;
        if !lv.has_mvar(x) { continue; }
        match lv.get(x) {
            LNode::MVar(i) => levels.push(i),
            LNode::Succ(a) => todo.push(a),
            LNode::Max(a, b) | LNode::IMax(a, b) => todo.extend([a, b]),
            _ => {}
        }
    }
    let mut aliases = FxHashMap::default();
    for i in levels {
        if let Some(j) = scoped_level_alias(h, i) { aliases.insert(i, j); }
    }
    let r = remap_level(&mut h.elab_held().m.st().lv, l, &aliases);
    scope(h).levels.insert(l, r);
    r
}

/// The store term of `o` when the engine has a variable for each it mentions; `None` for a term of Lean code's own
/// variables (a telescope's), which Lean's term operations then work on as Lean objects (`terms`), without engine
/// variables of their own.
pub fn known_expr<C: Core>(h: &mut MetaHost<C>, o: Ref) -> R<Option<Expr>> {
    h.hs.known_only = true;
    let r = to_expr(h, o);
    h.hs.known_only = false;
    match r {
        Ok(e) => Ok(Some(e)),
        Err(lean_rt::interp::Trap(t)) if t == UNKNOWN => Ok(None),
        Err(e) => Err(e),
    }
}

const UNKNOWN: &str = "a variable the engine has none for";

/// The engine's level for `o` (borrowed), or `None` for one with a metavariable the engine has none for.
pub fn known_level<C: Core>(h: &mut MetaHost<C>, o: Ref) -> R<Option<Level>> {
    h.hs.known_only = true;
    let r = to_level(h, o);
    h.hs.known_only = false;
    match r {
        Ok(l) => Ok(Some(l)),
        Err(lean_rt::interp::Trap(t)) if t == UNKNOWN => Ok(None),
        Err(e) => Err(e),
    }
}

/// The engine's free variable for Lean's `id`, which no context the engine was given declares (Lean code made it):
/// undeclared until one does (`state::to_ctx`). Lean shows it as `_fvar.N` (`delabFVar`).
pub(super) fn undeclared_fvar<C: Core>(h: &mut MetaHost<C>, id: Ref) -> Expr {
    let shown = lean_rt::name::name_string(id.raw()).replacen("_uniq", "_fvar", 1);
    let name = h.elab_held().m.st().names.of(&shown);
    let e = h.elab_held().m.undeclared_fvar(name);
    let x = h.elab_held().m.fvar_id(e);
    h.hs.retain_variable_name(id);
    h.hs.fvar_name.insert(x, id.raw());
    h.hs.map_fvar(NameKey(id.raw()), x);
    e
}

/// The engine's metavariable for Lean's `id`, which the metavariable context the engine has seen does not declare
/// (Lean code made it since): undeclared until a sync does (`state::sync`).
fn undeclared_mvar<C: Core>(h: &mut MetaHost<C>, id: Ref) -> Expr {
    let name = native_name(h, id.raw());
    let e = h.elab_held().m.undeclared_mvar(name);
    let m = match h.elab_held().m.st_ref().get(e) { E::MVar(m) => m, _ => unreachable!("a metavariable") };
    h.hs.retain_variable_name(id);
    h.hs.mvar_name.insert(m, id.raw());
    h.hs.bind_lean_mvar(id.raw(), m, false);
    e
}

// The memo stays with its owned objects on Handles so rebinding during this walk also discards earlier conversions.
fn to_expr_go<C: Core>(h: &mut MetaHost<C>, o: Ref) -> R<Expr> {
    if let Some(e) = super::lazy_value::term(h, o) { return Ok(e); }
    if o.is_external() {
        let (k, _) = live(o)?;
        return if k == K_EXPR { Ok(remap_external_expr(h, Expr(unsafe { handle_store_id(o.raw()) }))) } else { trap(format!("an external object of kind {k} as a term")) };
    }
    // Only shared nodes need a DAG memo. Retaining a unique node would keep a temporary
    // expression alive and prevent Lean's interpreter from updating it in place.
    let shared = o.is_shared();
    if shared && let Some(&e) = h.hs.conv.get(&o.addr()) {
        return Ok(e);
    }
    let f = |i| o.field(i);
    let t = o.tag() as usize;
    let e = match t {
        tags::BVAR => {
            let index: Ref<lean_rt::view::Nat> = unsafe { f(0).cast() };
            let Some(i) = index.to_machine::<u32>().filter(|&i| i < super::boundary::MAX_BVAR_RANGE) else {
                return trap("too many bound variables");
            };
            h.elab_held().m.st().bvar(i)
        }
        tags::FVAR => match h.hs.fvar_of.get(&NameKey(f(0).raw())) {
            Some(&x) => h.elab_held().m.st().fvar(x),
            None if h.hs.known_only => return trap(UNKNOWN),
            None => undeclared_fvar(h, f(0)),
        },
        tags::MVAR => match h.hs.metavariable_names.exprs.get(&NameKey(f(0).raw())) {
            Some(&m) => h.elab_held().m.st().mvar(m),
            None if h.hs.known_only => return trap(UNKNOWN),
            None => undeclared_mvar(h, f(0)),
        },
        tags::SORT => {
            let l = to_level(h, f(0))?;
            h.elab_held().m.st().sort(l)
        }
        tags::CONST => {
            let n = native_name(h, f(0).raw());
            let mut us = Vec::new();
            let mut l = f(1);
            while !l.is_scalar() {
                us.push(to_level(h, l.field(0))?);
                l = l.field(1);
            }
            h.elab_held().m.st().cnst(n, &us)
        }
        tags::APP => {
            let a = to_expr_go(h, f(0))?;
            let b = to_expr_go(h, f(1))?;
            h.elab_held().m.st().app(a, b)
        }
        tags::LAM | tags::FORALL => {
            let x = native_name(h, f(0).raw());
            let ty = to_expr_go(h, f(1))?;
            let b = to_expr_go(h, f(2))?;
            let bi = match o.scalar_field::<u8>(3, 8) {
                0 => BI::Default,
                1 => BI::Implicit,
                2 => BI::StrictImplicit,
                _ => BI::Inst,
            };
            if t == tags::LAM { h.elab_held().m.st().lam(x, bi, ty, b) } else { h.elab_held().m.st().pi(x, bi, ty, b) }
        }
        tags::LET => {
            let x = native_name(h, f(0).raw());
            let ty = to_expr_go(h, f(1))?;
            let v = to_expr_go(h, f(2))?;
            let b = to_expr_go(h, f(3))?;
            let nd = o.scalar_field::<u8>(4, 8) != 0;
            h.elab_held().m.st().mk(E::Let(x, ty, v, b, nd))
        }
        tags::LIT => {
            let l = f(0);
            let v = l.field(0);
            if l.tag() == 0 {
                let n = lean_rt::prims::num::big(v.raw());
                let n = n.to_biguint().unwrap();
                h.elab_held().m.mk_nat_big(n)
            } else {
                let s = v.str();
                let st = h.elab_held().m.st();
                let i = st.ex.strs.intern(s.into());
                st.mk(E::Str(i))
            }
        }
        tags::MDATA => {
            let x = to_expr_go(h, f(1))?;
            let kv = kv_of(h, f(0))?;
            h.elab_held().m.st().mdata(kv, x)
        }
        tags::PROJ => {
            let index: Ref<lean_rt::view::Nat> = unsafe { f(1).cast() };
            let s = native_name(h, f(0).raw());
            let y = to_expr_go(h, f(2))?;
            let st = h.elab_held().m.st();
            let index = match index.to_machine::<u32>() {
                Some(i) => ProjIndex::Small(i),
                None => st.ex.proj_index(lean_rt::prims::num::big(index.raw()).to_biguint().unwrap()),
            };
            st.mk(E::Proj(s, index, y))
        }
        _ => return trap(format!("an object with tag {t} as a term")),
    };
    if shared {
        if !o.is_persistent() {
            h.hs.conv_held.push(o.to_owned());
        }
        h.hs.conv.insert(o.addr(), e);
    }
    Ok(e)
}

/// A Lean `KVMap` (a list of `(Name × DataValue)` pairs) as the store's.
fn kv_of<C: Core>(h: &mut MetaHost<C>, mut l: Ref) -> R<KV> {
    let mut es = Vec::new();
    while !l.is_scalar() {
        let p = l.field(0);
        let (k, v) = (p.field(0), p.field(1));
        let val = match v.tag() {
            0 => KVal::Str(v.field(0).str().into()),
            1 => KVal::Bool(v.scalar_field::<u8>(0, 0) != 0),
            2 => KVal::Name(native_name(h, v.field(0).raw())),
            3 => KVal::Nat(lean_rt::prims::num::big(v.field(0).raw()).to_biguint().unwrap()),
            4 => KVal::Int(lean_rt::prims::num::int_big(v.field(0).raw())),
            5 => KVal::Syntax(super::syntax::metadata_syntax(h, v.field(0))?.into()),
            t => return trap(format!("unknown DataValue tag {t}")),
        };
        es.push((native_name(h, k.raw()), val));
        l = l.field(1);
    }
    Ok(h.elab_held().m.st().kv(&es))
}

/// The store's metadata map as Lean's `KVMap`.
pub(super) fn kvmap<C: Core>(h: &mut MetaHost<C>, kv: KV) -> Obj {
    let beats = lean_rt::obj::heartbeats();
    let l = kvmap_go(h, kv);
    lean_rt::obj::set_heartbeats(beats);
    l
}

fn kvmap_go<C: Core>(h: &mut MetaHost<C>, kv: KV) -> Obj {
    let es = h.elab_held().m.st_ref().kv_entries(kv).to_vec();
    let mut l = Obj::scalar(0);
    for (k, v) in es.into_iter().rev() {
        let owned = |o: O| unsafe { Obj::from_raw(o) };
        let dv = match v {
            KVal::Str(s) => Obj::ctor(0, [Obj::string(&s)], 0),
            KVal::Bool(b) => {
                let mut o = Obj::ctor(1, [], 1);
                o.set_scalar_field(0, 0, b as u8);
                o
            }
            KVal::Name(n) => Obj::ctor(2, [name_obj(h, n)], 0),
            KVal::Nat(n) => Obj::ctor(3, [owned(lean_rt::prims::num::mk_nat(n.into()))], 0),
            KVal::Int(i) => Obj::ctor(4, [owned(lean_rt::prims::num::mk_int(i))], 0),
            KVal::Syntax(s) => Obj::ctor(5, [owned(super::syntax::lean_metadata_syntax(h, &s))], 0),
        };
        let p = Obj::ctor(0, [name_obj(h, k), dv], 0);
        l = Obj::ctor(1, [p, l], 0);
    }
    l
}

pub fn to_level<C: Core>(h: &mut MetaHost<C>, o: Ref) -> R<Level> {
    let _meter = super::meters::enter(super::meters::Kind::Terms);
    if o.is_scalar() {
        // `Level.zero`, the only constructor without fields.
        return Ok(crate::level::LevelStore::ZERO);
    }
    if o.is_external() {
        let (k, _) = live(o)?;
        return if k == K_LEVEL { Ok(remap_external_level(h, Level(unsafe { handle_store_id(o.raw()) }))) } else { trap(format!("an external object of kind {k} as a level")) };
    }
    let f = |i| o.field(i);
    Ok(match o.tag() {
        0 => crate::level::LevelStore::ZERO,
        1 => {
            let u = to_level(h, f(0))?;
            h.elab_held().m.st().lv.succ(u)
        }
        2 | 3 => {
            let u = to_level(h, f(0))?;
            let v = to_level(h, f(1))?;
            let lv = &mut h.elab_held().m.st().lv;
            if o.tag() == 2 { lv.max_raw(u, v) } else { lv.imax_raw(u, v) }
        }
        4 => {
            let n = native_name(h, f(0).raw());
            h.elab_held().m.st().lv.param(n)
        }
        5 => match h.hs.metavariable_names.levels.get(&NameKey(f(0).raw())).copied() {
            Some(m) => h.elab_held().m.st().lv.mvar(m),
            None if !h.hs.retained_lmvars.is_empty() && { let n = native_name(h, f(0).raw()); h.hs.retained_lmvars.contains(&n) } => {
                let n = native_name(h, f(0).raw());
                h.elab_held().m.st().lv.param(n)
            }
            None if h.hs.known_only => return trap(UNKNOWN),
            // One Lean code made since the engine last saw its metavariable context: undeclared until a sync declares it.
            None => {
                let lean_name = native_name(h, f(0).raw());
                let order = lmvar_order(h, lean_name);
                let l = h.elab_held().m.undeclared_lmvar(order);
                let LNode::MVar(m) = h.elab_held().m.st_ref().lv.get(l) else { unreachable!("a universe metavariable") };
                h.hs.retain_variable_name(f(0));
                h.hs.lmvar_name.insert(m, f(0).raw());
                h.hs.named_levels.seen.insert(m);
                h.hs.bind_lean_mvar(f(0).raw(), m, true);
                l
            }
        },
        t => return trap(format!("an object with tag {t} as a level")),
    })
}

/// The order of a universe metavariable Lean code named `lean_name`: one Lean run `R` named `_uniq.N…`, with `N` in
/// its range of indices (`frame::RUN_NAMES`), comes after the engine's metavariables made before the run started;
/// another one after all of them.
pub(super) fn lmvar_order<C: Core>(h: &mut MetaHost<C>, lean_name: crate::name::Name) -> crate::meta::LMVarOrder {
    let names = &h.elab_held().m.st_ref().names;
    let parts = names.parts(lean_name);
    let run = match parts.as_slice() {
        [crate::name::Part::Str(root), crate::name::Part::Num(n), ..] if names.sym_str(*root) == "_uniq" => Some(*n as usize / super::frame::RUN_NAMES),
        _ => None,
    };
    let created_after = match run.and_then(|r| r.checked_sub(1)).and_then(|r| h.run_lmvar_counts.get(r)) {
        Some(&n) => n,
        None => h.elab_held().m.num_lmvars() as u32,
    };
    crate::meta::LMVarOrder { created_after, lean_name }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::interp::Host;

    #[test]
    fn aliases_follow_metavariable_bindings_across_task_switches() {
        let mut h = Handles::default();
        let name = unsafe { Obj::<Any>::from_raw(lean_rt::name::mk_name_str(bx(0), "sameMVarId")) };
        let key = NameKey(name.borrow().raw());
        let level_name = unsafe { Obj::<Any>::from_raw(lean_rt::name::mk_name_str(bx(0), "sameLevelId")) };
        let level_key = NameKey(level_name.borrow().raw());
        h.variable_names.retain(name.borrow());
        h.variable_names.retain(level_name.borrow());

        h.mvar_name.insert(1, key.0);
        h.bind_lean_mvar(key.0, 1, false);
        h.lmvar_name.insert(3, level_key.0);
        h.bind_lean_mvar(level_key.0, 3, true);
        let mut saved = h.fork_task_bindings();

        h.mvar_name.insert(2, key.0);
        h.bind_lean_mvar(key.0, 2, false);
        h.lmvar_name.insert(4, level_key.0);
        h.bind_lean_mvar(level_key.0, 4, true);
        assert_eq!(h.expr_alias(1), Some(2));
        assert_eq!(h.level_alias(3), Some(4));

        h.exchange_task_bindings(&mut saved);
        assert_eq!(h.mvar_bindings()[&key], 1);
        assert_eq!(h.lmvar_bindings()[&level_key], 3);
        assert_eq!(h.expr_alias(2), Some(1));
        assert_eq!(h.level_alias(4), Some(3));

        h.exchange_task_bindings(&mut saved);
        assert_eq!(h.mvar_bindings()[&key], 2);
        assert_eq!(h.lmvar_bindings()[&level_key], 4);
    }

    fn local(h: &mut Handles, kind: usize, id: u32) -> O {
        let i = h.new_slot(false, id, 0);
        let o = unsafe { alloc_external_fields(handle_word(kind, h.owner, id), i, 0) };
        if kind == K_EXPR { h.local.insert(id, o); } else { h.local_lv.insert(id, o); }
        inc(o);
        o
    }

    /// The words an `EXTERNAL_FIELDS` handle carries: its tag plus one and its fields.
    fn carried(o: O) -> [usize; 5] {
        use lean_rt::layout;
        let w = |off: u64| unsafe { *((o as *mut u8).add(off as usize) as *const usize) };
        [w(layout::EXTERNAL_TAG), w(layout::EXTERNAL_FIELDS), w(layout::EXTERNAL_FIELDS + 8), w(layout::EXTERNAL_FIELDS + 16), w(layout::EXTERNAL_FIELDS + 24)]
    }

    #[test]
    fn a_local_handles_carried_fields_go_with_its_slot() {
        let mut h = Handles::default();
        let parent = local(&mut h, K_EXPR, 1);
        let child = lasting(&mut h, K_EXPR, 2);
        inc(child);
        h.slot(unsafe { external_data(parent) }).fields[1] = child as usize;
        unsafe { set_external_field(parent, 1, child) };
        assert_eq!(carried(parent), [1, 0, child as usize, 0, 0]);
        // The fields of a rebound handle are its old slot's: they go, its tag stays.
        unsafe { clear_external_fields(child) };
        assert_eq!(carried(child), [1, 0, 0, 0, 0]);
        h.end_declaration();
        assert_eq!(unsafe { handle_kind(parent) }, K_DEAD);
        assert_eq!(carried(parent), [0; 5]);
        dec(parent);
        dec(child);
    }

    fn lasting(h: &mut Handles, kind: usize, id: u32) -> O {
        let slot = h.new_slot(true, id, 0);
        let o = unsafe { Obj::from_raw(alloc_external_fields(handle_word(kind, h.owner, id), slot, 0)) };
        let r = o.clone().into_raw();
        h.cache_lasting(kind, id, slot, o);
        r
    }

    #[test]
    fn variable_names_follow_their_native_context_and_keep_saved_values_alive() {
        let name = lean_rt::name::mk_name_str(bx(0), "a_local_name");
        let mut outer = Handles::default();
        outer.retain_variable_name(unsafe { Ref::from_raw(name) });
        outer.mvar_name.insert(1, name);
        outer.metavariable_names.exprs.insert(NameKey(name), 1);
        assert_eq!(unsafe { ref_count(name) }, 2);
        let mut isolated = Handles::default();
        outer.swap_context(&mut isolated);
        outer.end_declaration();
        assert_eq!(unsafe { ref_count(name) }, 2);
        assert_eq!(isolated.mvar_name[&1], name);
        isolated.end_declaration();
        assert_eq!(unsafe { ref_count(name) }, 1);
        outer.retain_variable_name(unsafe { Ref::from_raw(name) });
        drop(outer);
        assert_eq!(unsafe { ref_count(name) }, 1);
        assert_eq!(lean_rt::name::name_string(name), "a_local_name");
        dec(name);
    }

    #[test]
    fn materialized_literals_keep_shared_children_and_release_unused_roots() {
        let mut h = Handles::default();
        let scalar = unsafe {
            let o = alloc_ctor(0, 1, 0);
            ctor_set(o, 0, bx(7));
            o
        };
        inc(scalar);
        h.lits.insert(1, unsafe { Obj::from_raw(scalar) });
        h.collect_lasting();
        assert_eq!(h.lits[&1].borrow().raw(), scalar);
        dec(scalar);
        h.collect_lasting();
        assert!(h.lits.is_empty());

        let text = mk_string("a shared literal");
        let literal = unsafe {
            let o = alloc_ctor(1, 1, 0);
            inc(text);
            ctor_set(o, 0, text);
            o
        };
        h.lits.insert(2, unsafe { Obj::from_raw(literal) });
        h.collect_lasting();
        assert_eq!(h.lits[&2].borrow().raw(), literal);
        assert_eq!(unsafe { str_ref(text) }, "a shared literal");
        dec(text);
        h.collect_lasting();
        assert!(h.lits.is_empty());
    }

    #[test]
    fn materialized_level_lists_keep_shared_tails_and_release_unused_handles() {
        let mut h = Handles::default();
        let first = lasting(&mut h, K_LEVEL, 1);
        let second = lasting(&mut h, K_LEVEL, 2);
        let (head, tail) = unsafe {
            let tail = alloc_ctor(1, 2, 0);
            ctor_set(tail, 0, second); ctor_set(tail, 1, bx(0));
            let head = alloc_ctor(1, 2, 0);
            ctor_set(head, 0, first); ctor_set(head, 1, tail);
            (head, tail)
        };
        h.lists.insert(1, unsafe { Obj::from_raw(head) });
        inc(tail);
        h.collect_lasting();
        assert_eq!(h.lists[&1].borrow().raw(), head);
        assert_eq!(h.lasting_lv.len(), 2);
        dec(tail);
        h.collect_lasting();
        assert!(h.lists.is_empty());
        assert!(h.lasting_lv.is_empty());
        assert_eq!(h.free_lasting_slots.len(), 2);
    }

    #[test]
    fn materialized_level_lists_preserve_distinct_live_handles_of_one_level() {
        let mut h = Handles::default();
        let original = lasting(&mut h, K_LEVEL, 1);
        let list = unsafe {
            let o = alloc_ctor(1, 2, 0);
            ctor_set(o, 0, original); ctor_set(o, 1, bx(0));
            o
        };
        h.lists.insert(1, unsafe { Obj::from_raw(list) });
        inc(original);
        let replacement = lasting(&mut h, K_LEVEL, 1);
        dec(replacement);
        h.collect_lasting();
        assert_eq!(h.lists[&1].borrow().raw(), list);
        assert_eq!(unsafe { ctor_get(list, 0) }, original);
        dec(original);
        h.lasting_lv.insert(1, original);
        h.collect_lasting();
        assert!(h.lists.is_empty());
        assert!(h.lasting_lv.is_empty());
    }

    #[test]
    fn materialized_cache_roots_release_their_ownership_when_dropped() {
        let value = unsafe {
            let o = alloc_ctor(0, 1, 0);
            ctor_set(o, 0, bx(42));
            o
        };
        {
            let mut h = Handles::default();
            inc(value);
            h.lits.insert(1, unsafe { Obj::from_raw(value) });
        }
        assert_eq!(unsafe { ref_count(value) }, 1);
        assert_eq!(unsafe { ctor_get(value, 0) }, bx(42));
        dec(value);
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn materialized_field_getters_return_owned_references() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let term = elab.m.st.nat_lit(42);
            let term = elab.m.st.persist(term).unwrap();
            let universe = elab.m.st.lv.succ(Level(0));
            let us = elab.m.st.lv.list(&[universe]);
            let us = elab.m.st.lv.persist_list(us).unwrap();
            layer.rt.host.set_test_elab(&mut elab);
            let h = &mut layer.rt.host;
            let first = literal(h, term, E::Nat(42));
            let second = literal(h, term, E::Nat(42));
            assert!(first.borrow().same(second.borrow()));
            assert_eq!(unsafe { ref_count(first.borrow().raw()) }, 3);
            h.hs.collect_lasting();
            assert_eq!(first.borrow().field(0).raw(), bx(42));
            drop((first, second));
            h.hs.collect_lasting();
            assert!(h.hs.lits.is_empty());

            let first = levels(h, us);
            let second = levels(h, us);
            assert!(first.borrow().same(second.borrow()));
            assert_eq!(unsafe { ref_count(first.borrow().raw()) }, 3);
            h.hs.collect_lasting();
            assert!(h.hs.lists[&us.0].borrow().same(first.borrow()));
            drop((first, second));
            h.hs.collect_lasting();
            assert!(h.hs.lists.is_empty());
            assert!(h.hs.lasting_lv.is_empty());
            h.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn goal_lists_retain_imported_variable_names() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<crate::meta::Meta>::load().expect("meta image");
            let h = &mut layer.rt.host;
            let name = lean_rt::name::mk_name_str(bx(0), "imported_goal");
            h.hs.retain_variable_name(unsafe { Ref::from_raw(name) });
            h.hs.mvar_name.insert(42, name);
            let goals = super::super::lean_goals(h, &[42]).into_raw();
            assert_eq!(unsafe { ref_count(name) }, 3);
            h.hs.end_declaration();
            assert_eq!(unsafe { ref_count(name) }, 2);
            dec(name);
            assert_eq!(lean_rt::name::name_string(unsafe { ctor_get(goals, 0) }), "imported_goal");
            dec(goals);
        }).unwrap().join().unwrap();
    }

    #[test]
    fn lasting_collection_preserves_saved_fields_and_reuses_expired_slots() {
        let mut h = Handles::default();
        let parent = lasting(&mut h, K_EXPR, 1);
        let child = lasting(&mut h, K_EXPR, 2);
        inc(child); inc(child);
        let slot = unsafe { external_data(parent) };
        h.slot(slot).fields[..2].copy_from_slice(&[child as usize, child as usize]);
        dec(parent);
        h.collect_lasting();
        assert!(!h.lasting.contains_key(&1));
        assert_eq!(h.lasting[&2], child);
        assert_eq!(unsafe { ref_count(child) }, 2);
        let next = lasting(&mut h, K_EXPR, 3);
        assert_eq!(unsafe { external_data(next) }, slot);
        dec(next); dec(child);
        h.collect_lasting();
        assert!(h.lasting.is_empty());
        assert_eq!(h.free_lasting_slots.len(), 2);
    }

    #[test]
    fn lasting_collection_keeps_fields_while_their_parent_is_saved() {
        let mut h = Handles::default();
        let parent = lasting(&mut h, K_EXPR, 1);
        let child = lasting(&mut h, K_EXPR, 2);
        h.slot(unsafe { external_data(parent) }).fields[0] = child as usize;
        h.collect_lasting();
        assert_eq!(h.lasting[&1], parent);
        assert_eq!(h.lasting[&2], child);
        dec(parent);
        h.collect_lasting();
        assert!(h.lasting.is_empty());
        assert_eq!(h.free_lasting_slots.len(), 2);
    }

    #[test]
    fn lasting_collection_keeps_distinct_handles_of_the_same_persisted_term() {
        let mut h = Handles::default();
        let first = lasting(&mut h, K_EXPR, 1);
        let second = lasting(&mut h, K_EXPR, 1);
        let first_slot = unsafe { external_data(first) };
        h.slot(first_slot).fields[0] = bx(7) as usize;
        h.collect_lasting();
        assert_eq!(h.slot(first_slot).fields[0], bx(7) as usize);
        assert_eq!(h.lasting[&1], second);
        dec(first);
        h.collect_lasting();
        assert_eq!(h.lasting[&1], second);
        assert_eq!(unsafe { ref_count(second) }, 2);
        dec(second);
        h.collect_lasting();
        assert!(h.lasting.is_empty());
        assert_eq!(h.free_lasting_slots.len(), 2);
    }

    #[test]
    fn lasting_collection_releases_levels_reached_through_owned_lists() {
        let mut h = Handles::default();
        let parent = lasting(&mut h, K_EXPR, 1);
        let level = lasting(&mut h, K_LEVEL, 1);
        let list = unsafe {
            let list = alloc_ctor(1, 2, 0);
            ctor_set(list, 0, level); ctor_set(list, 1, bx(0));
            list
        };
        h.slot(unsafe { external_data(parent) }).fields[0] = list as usize;
        dec(parent);
        h.collect_lasting();
        assert!(h.lasting.is_empty());
        assert!(h.lasting_lv.is_empty());
        assert_eq!(h.free_lasting_slots.len(), 2);
    }

    #[test]
    fn conversion_collection_releases_dead_dags_and_keeps_live_roots() {
        let mut h = Handles::default();
        unsafe {
            let leaf = alloc_ctor(tags::BVAR as u8, 1, 8);
            ctor_set(leaf, 0, bx(7));
            inc(leaf);
            let dead = alloc_ctor(tags::APP as u8, 2, 8);
            ctor_set(dead, 0, leaf); ctor_set(dead, 1, leaf);
            let live = alloc_ctor(tags::APP as u8, 2, 8);
            inc(leaf);
            ctor_set(live, 0, leaf); ctor_set(live, 1, bx(0));
            for (i, o) in [leaf, dead, live].into_iter().enumerate() {
                inc(o);
                h.conv.insert(o as usize, Expr(i as u32));
                h.conv_held.push(Obj::from_raw(o));
            }
            dec(dead);
            h.collect_conversions();
            assert_eq!(h.conv_held.iter().map(|o| o.borrow().raw()).collect::<Vec<_>>(), vec![leaf, live]);
            assert!(!h.conv.contains_key(&(dead as usize)));
            assert_eq!(ref_count(leaf), 2);
            assert_eq!(ref_count(live), 2);
            dec(live);
            h.collect_conversions();
            assert!(h.conv.is_empty());
            assert!(h.conv_held.is_empty());
            assert_eq!(h.conv_collected, 0);
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn conversion_memo_reuses_shared_terms_without_pinning_unique_spines() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let h = &mut layer.rt.host;
            unsafe {
                let leaf = alloc_ctor(tags::BVAR as u8, 1, 8);
                ctor_set(leaf, 0, bx(7));
                inc(leaf);
                let branch = alloc_ctor(tags::APP as u8, 2, 8);
                ctor_set(branch, 0, leaf); ctor_set(branch, 1, leaf);
                let root = alloc_ctor(tags::APP as u8, 2, 8);
                ctor_set(root, 0, branch); ctor_set(root, 1, bx(0));
                // The second argument is an external engine term, with its own lifetime.
                let arg = h.elab_held().m.st().bvar(3);
                ctor_set(root, 1, expr(h, arg).into_raw());
                let expected_leaf = h.elab_held().m.st().bvar(7);
                let expected_branch = h.elab_held().m.st().app(expected_leaf, expected_leaf);
                let expected = h.elab_held().m.st().app(expected_branch, arg);
                assert_eq!(to_expr(h, Ref::from_raw(root)).unwrap(), expected);
                assert_eq!(h.hs.conv.len(), 1);
                assert_eq!(h.hs.conv[&(leaf as usize)], expected_leaf);
                assert_eq!(ref_count(root), 1);
                assert_eq!(ref_count(branch), 1);
                assert_eq!(ref_count(leaf), 3);
                inc(root);
                assert_eq!(to_expr(h, Ref::from_raw(root)).unwrap(), expected);
                assert_eq!(h.hs.conv.len(), 2);
                assert_eq!(to_expr(h, Ref::from_raw(root)).unwrap(), expected);
                dec(root); dec(root);
                h.hs.release_conversions();
                assert!(h.hs.conv.is_empty() && h.hs.conv_held.is_empty());
                h.hs.end_declaration();
            }
            layer.rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    fn generated_variable_names_share_storage_across_declarations_and_realizations() {
        let mut h = Handles::default();
        let get = |h: &mut Handles, i| var_name(&mut h.mvar_name, &mut h.metavariable_names.exprs,
            &mut h.generated_names[1], &mut h.generated_prefixes[1], "_leap_mvar", i);
        let name = get(&mut h, 42);
        assert_eq!(lean_rt::name::name_string(name), "_leap_mvar.42");
        let prefix = h.generated_prefixes[1];
        assert!(!prefix.is_null());
        h.end_declaration();
        assert_eq!(get(&mut h, 42), name);
        let mut context = Handles::default();
        h.swap_context(&mut context);
        assert_eq!(get(&mut h, 42), name);
        let next = get(&mut h, 43);
        assert_eq!(unsafe { ctor_get(next, 0) }, prefix);
        h.swap_context(&mut context);
        assert_eq!(h.metavariable_names.exprs[&NameKey(name)], 42);
        assert_eq!(h.generated_names[1].len(), 2);
        h.end_declaration();
        context.end_declaration();
    }

    #[test]
    fn handles_carry_their_kind_table_and_store_id() {
        let mut h = Handles { owner: 3, ..Handles::default() };
        let e = local(&mut h, K_EXPR, 7);
        let l = lasting(&mut h, K_LEVEL, u32::MAX);
        unsafe {
            assert_eq!((handle_kind(e), handle_store_id(e), (external_kind(e) >> 8) as u8), (K_EXPR, 7, 3));
            assert_eq!((handle_kind(l), handle_store_id(l), (external_kind(l) >> 8) as u8), (K_LEVEL, u32::MAX, 3));
        }
        h.end_declaration();
        assert_eq!(unsafe { handle_kind(e) }, K_DEAD);
        dec(e);
        dec(l);
    }

    #[test]
    fn sweeps_release_shared_handles_their_table_alone_keeps() {
        let mut h = Handles::default();
        let kept = local(&mut h, K_EXPR, 1);
        let unused = local(&mut h, K_EXPR, 2);
        let saved = lasting(&mut h, K_EXPR, 3);
        for o in [kept, unused, saved] { mark_mt(o); }
        dec(unused);
        dec(saved);
        h.collect_unused();
        assert!(h.local.contains_key(&1) && !h.local.contains_key(&2));
        h.collect_lasting();
        assert!(!h.lasting.contains_key(&3));
        dec(kept);
        h.collect_unused();
        assert!(h.local.is_empty());
        h.end_declaration();
    }

    #[test]
    fn unused_handles_release_shared_fields_and_reuse_slots() {
        let mut h = Handles::default();
        let parent = local(&mut h, K_EXPR, 1);
        let child = local(&mut h, K_EXPR, 2);
        inc(child); inc(child);
        let i = unsafe { external_data(parent) };
        h.slot(i).fields[..2].copy_from_slice(&[child as usize, child as usize]);
        dec(parent);
        h.collect_unused();
        assert!(!h.local.contains_key(&1));
        assert_eq!(h.local[&2], child);
        assert_eq!(unsafe { ref_count(child) }, 2);
        let next = local(&mut h, K_EXPR, 3);
        assert_eq!(unsafe { external_data(next) }, i);
        dec(next); dec(child);
        h.collect_unused();
        assert!(h.local.is_empty());
        assert_eq!(h.free_slots.len(), 2);
        h.end_declaration();
    }

    #[test]
    fn unused_handle_fields_release_level_lists_without_retaining_levels() {
        let mut h = Handles::default();
        let parent = local(&mut h, K_EXPR, 1);
        let level = local(&mut h, K_LEVEL, 1);
        let list = unsafe {
            let list = alloc_ctor(1, 2, 0);
            ctor_set(list, 0, level); ctor_set(list, 1, bx(0));
            list
        };
        h.slot(unsafe { external_data(parent) }).fields[0] = list as usize;
        dec(parent);
        h.collect_unused();
        assert!(h.local.is_empty());
        assert!(h.local_lv.is_empty());
        assert_eq!(h.free_slots.len(), 2);
        h.end_declaration();
    }

    #[test]
    fn declaration_end_keeps_referenced_handles_dead_until_their_owner_releases_them() {
        let mut h = Handles::default();
        let handle = local(&mut h, K_EXPR, 1);
        h.end_declaration();
        assert!(live(unsafe { Ref::from_raw(handle) }).is_err());
        assert_eq!(unsafe { ref_count(handle) }, 1);
        dec(handle);
    }

    fn materialize<C: Core>(rt: &mut Rt<MetaHost<C>>, o: O, memo: &mut FxHashMap<usize, O>) -> R<O> {
        unsafe {
            if is_scalar(o) { return Ok(o); }
            if let Some(&value) = memo.get(&(o as usize)) { inc(value); return Ok(value); }
            let value = if tag(o) == EXTERNAL {
                let k = handle_kind(o);
                let t = case_tag(rt, Ref::from_raw(o))?;
                if k == K_LEVEL && t == 0 { return Ok(bx(0)); }
                let n = if k == K_EXPR { [1, 1, 1, 1, 2, 2, 3, 3, 4, 1, 2, 3][t] } else { [0, 1, 2, 2, 1, 1][t] };
                let f = if k == K_EXPR { rt.host.hs.expr_ctor[t] } else { rt.host.hs.level_ctor[t] };
                let mut args = Vec::new();
                for i in 0..n {
                    let field = proj(rt, Ref::from_raw(o), i)?.raw();
                    args.push(materialize(rt, field, memo)? as u64);
                }
                let scalar = k == K_EXPR && matches!(t, tags::LAM | tags::FORALL | tags::LET);
                if scalar { args.push(sproj(rt, Ref::from_raw(o), n, 8)?); }
                let out = rt.call_borrowing(f, &args)? as O;
                for &field in &args[..n] { dec(field as O); }
                out
            } else if tag(o) <= MAX_CTOR_TAG {
                let copy = copy_ctor(o);
                for i in 0..ctor_num_objs(o) {
                    let field = materialize(rt, ctor_get(o, i), memo)?;
                    dec(ctor_get(copy, i));
                    ctor_set(copy, i, field);
                }
                copy
            } else { inc(o); o };
            inc(value);
            memo.insert(o as usize, value);
            Ok(value)
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn handle_data_equals_lean_on_materialized_terms_and_levels() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let (levels, terms) = {
                let st = elab.m.st();
                let name = st.names.of("DataTest.x");
                let u = st.lv.param(name);
                let v = st.lv.mvar(3);
                let mut levels = vec![crate::level::LevelStore::ZERO, u, v];
                levels.push(st.lv.succ(u));
                levels.push(st.lv.max_raw(u, v));
                levels.push(st.lv.imax_raw(u, v));
                let mut terms = vec![st.bvar(0), st.bvar(1048574), st.fvar(5), st.mvar(7), st.nat_lit(u64::MAX)];
                for &l in &levels { terms.push(st.sort(l)); }
                terms.push(st.cnst(name, &levels));
                let ty = st.prop();
                let kv = st.kv(&[]);
                let mut body = terms[0];
                for i in 0..265 {
                    body = match i % 6 {
                        0 => st.app(body, terms[i % terms.len()]),
                        1 => st.lam(name, crate::expr::BI::Implicit, ty, body),
                        2 => st.pi(name, crate::expr::BI::Inst, ty, body),
                        3 => st.mk(E::Let(name, ty, terms[i % terms.len()], body, i % 2 == 0)),
                        4 => st.proj(name, i as u32, body),
                        _ => st.mdata(kv, body),
                    };
                    terms.push(body);
                }
                (levels, terms)
            };
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            for f in rt.host.hs.expr_ctor.into_iter().chain(rt.host.hs.level_ctor).filter(|&f| f != 0) {
                rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                rt.fns[f as usize].host = false;
            }
            let mut memo = FxHashMap::default();
            for (kind, ids) in [(K_LEVEL, levels.iter().map(|u| u.0).collect::<Vec<_>>()), (K_EXPR, terms.iter().map(|e| e.0).collect())] {
                for id in ids {
                    let handle = if kind == K_EXPR { expr(&mut rt.host, Expr(id)) } else { level(&mut rt.host, Level(id)).erase() };
                    let handle = handle.into_raw();
                    let r = unsafe { Ref::from_raw(handle) };
                    if kind == K_LEVEL && Level(id) == crate::level::LevelStore::ZERO {
                        assert_eq!(handle, bx(0));
                        assert_eq!(to_level(&mut rt.host, r).unwrap(), Level(id));
                        continue;
                    }
                    if kind == K_EXPR {
                        for mdata in [false, true] {
                            let slots = rt.host.hs.local.len() + rt.host.hs.lasting.len();
                            let count = MetaHost::<Native>::ext_expr_app_num_args(rt, handle, mdata).unwrap();
                            assert_eq!(rt.host.hs.local.len() + rt.host.hs.lasting.len(), slots);
                            let head = MetaHost::<Native>::ext_expr_app_fn(rt, handle, mdata).unwrap();
                            let (mut expected, mut n) = (r, 0);
                            loop {
                                match case_tag(rt, expected).unwrap() {
                                    tags::APP => { expected = proj(rt, expected, 0).unwrap(); n += 1; }
                                    tags::MDATA if mdata => expected = proj(rt, expected, 1).unwrap(),
                                    _ => break,
                                }
                            }
                            assert_eq!(count, n);
                            assert_eq!(head, expected.raw());
                            dec(head);
                        }
                    }
                    let flags = if kind == K_EXPR { Some(expr_flags(rt, r).unwrap()) } else { None };
                    if kind == K_EXPR {
                        let (_, slot) = live(r).unwrap();
                        assert!(rt.host.hs.slot(slot).data.is_none());
                    }
                    let actual = if kind == K_EXPR { expr_data(rt, r).unwrap() } else { level_data(rt, r).unwrap() };
                    let reference = materialize(rt, handle, &mut memo).unwrap();
                    let expected = if is_scalar(reference) { 2221 } else { unsafe { *(ctor_scalar(reference, ctor_num_objs(reference), 0) as *const u64) } };
                    assert_eq!(actual, expected, "kind {kind}, id {id}");
                    if let Some(flags) = flags {
                        assert_eq!(flags, expected & (u64::MAX << 40), "flags of expression {id}");
                        assert_eq!(expr_flags(rt, unsafe { Ref::from_raw(reference) }).unwrap(), flags);
                    }
                    dec(reference);
                }
            }
            for (_, o) in memo { dec(o); }
        }).unwrap().join().unwrap();
    }
}
