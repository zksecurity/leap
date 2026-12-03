//! The functions of Lean's meta code that run on the engine instead of from their IR: `MetaM`'s core queries,
//! the term primitives Lean implements in C++, and re-entry into the elaborator.
//!
//! A `MetaM` function takes its arguments, then `Meta.Context`, the `Meta.State` reference, `Core.Context`,
//! the `Core.State` reference and the world, and returns `EST.Out`. Before an engine call the engine takes the
//! local context and transparency of `Meta.Context` and the metavariable context of `Meta.State`
//! ([`state::sync`]); after it, what the engine added is written back into `Meta.State`.
use crate::elab::Elab;
use crate::elab::lean_meta::lend::Lend as _;
use super::handles::{self, expr, level, tags, to_expr, to_level};
use super::{MetaHost, owned, state, terms};
use crate::core::Core;
use crate::expr::{E, Expr};
use lean_rt::interp::{Own, R, Rt, Trap, trap};
#[cfg(test)]
use lean_rt::interp::Prim;
use lean_rt::typed::{Erased, Typed, arg};
use lean_rt::obj::*;
use lean_rt::view::Nat;
use lean_rt::prims::sys::io_ok;
use lean_rt::views::{self as lean, ExprView, TermLevelMVarErrorInfo, TermMVarErrorInfo};

type H<C> = MetaHost<C>;

/// Reducibility queries of one immutable Lean environment. Owning the keys keeps pointer identities valid.
#[derive(Default)]
pub(super) struct Reducibility {
    env: Option<O>,
    values: rustc_hash::FxHashMap<lean_rt::name::NameKey, u64>,
    projections: rustc_hash::FxHashMap<lean_rt::name::NameKey, O>,
    get_status: Option<u32>,
}

impl Reducibility {
    pub fn clear(&mut self) {
        if let Some(env) = self.env.take() { dec(env); }
        for (name, _) in self.values.drain() { dec(name.0); }
        for (name, value) in self.projections.drain() { dec(name.0); dec(value); }
    }
    fn at(&mut self, env: O) {
        if self.env != Some(env) { self.clear(); inc(env); self.env = Some(env); }
    }
}

impl Drop for Reducibility {
    fn drop(&mut self) { self.clear(); }
}

/// Native fields paired with a Lean Term.State reference during callbacks and restores.
#[derive(Clone, Default)]
pub(super) struct NativeTermState {
    pending: crate::elab::Pending,
    synth: crate::elab::Synth,
    synth_refs: crate::elab::SynthRefs,
    level_errors: crate::elab::level_errors::LevelErrors,
    mvar_errors: crate::elab::mvar_errors::MVarErrors,
}

impl NativeTermState {
    pub(super) fn capture<C: Core>(el: &crate::elab::Elab<C>) -> Self {
        Self {
            pending: el.pending.clone(),
            synth: el.synth.clone(),
            synth_refs: el.synth_refs.clone(),
            level_errors: el.level_errors.clone(),
            mvar_errors: el.mvar_errors.clone(),
        }
    }

    /// Whether the elaborator's term state is still this one: the same pending list, and maps and error registries it
    /// shares (one it changed shares none).
    pub(super) fn holds<C: Core>(&self, el: &crate::elab::Elab<C>) -> bool {
        self.synth.ptr_eq(&el.synth)
            && self.synth_refs.ptr_eq(&el.synth_refs)
            && (self.level_errors.is_empty() && el.level_errors.is_empty() || self.level_errors.ptr_eq(&el.level_errors))
            && self.mvar_errors.ptr_eq(&el.mvar_errors)
            && self.pending.len() == el.pending.len()
            && (self.pending.ptr_eq(&el.pending) || (0..self.pending.len()).all(|i| self.pending[i] == el.pending[i]))
    }

    pub(super) fn swap<C: Core>(mut self, el: &mut crate::elab::Elab<C>) -> Self {
        std::mem::swap(&mut self.pending, &mut el.pending);
        std::mem::swap(&mut self.synth, &mut el.synth);
        std::mem::swap(&mut self.synth_refs, &mut el.synth_refs);
        std::mem::swap(&mut self.level_errors, &mut el.level_errors);
        std::mem::swap(&mut self.mvar_errors, &mut el.mvar_errors);
        self
    }
}

#[derive(Default)]
struct TermStateSlot {
    // A saved term state can restore this slot after the Lean call has left it.
    _reference: Option<Obj>,
    suspended: NativeTermState,
    /// The last Lean `Term.State` pointer synchronized for this owner.
    last: Option<usize>,
    /// Native term-state snapshots keyed by the Lean `Term.State` object pointer they belong to.
    versions: rustc_hash::FxHashMap<usize, (Obj, NativeTermState)>,
    until_collection: usize,
}

impl TermStateSlot {
    fn record_version(&mut self, key: usize, obj: Obj, saved: NativeTermState) {
        self.versions.insert(key, (obj, saved));
        self.last = Some(key);
        if self.until_collection == 0 {
            self.versions.retain(|&k, (o, _)| k == key || super::state::held(o.borrow().raw()));
            self.until_collection = self.versions.len().max(64);
        } else {
            self.until_collection -= 1;
        }
    }

    fn fork(&self) -> Self {
        TermStateSlot {
            _reference: self._reference.clone(),
            suspended: self.suspended.clone(),
            last: self.last,
            versions: self.versions.clone(),
            until_collection: self.until_collection,
        }
    }
}

/// Pending work outside a `withSynthesize` body is hidden while the body runs, including across state restores.
#[derive(Clone)]
struct SynthesisScope {
    owner: usize,
    saved: rustc_hash::FxHashSet<u32>,
}

/// A root `runTerm` or `runTactic` shares its native caller's term state. A nested
/// `TermElabM.run'` gets its own state for the lifetime of its reference.
#[derive(Default)]
pub(super) struct TermStates {
    /// Active root references `(r, owner, last_state_ptr)`. Tracking `last_state_ptr` per root ref
    /// prevents an untouched outer root from appearing restored after a nested root advances `owner`.
    roots: Vec<(O, usize, usize)>,
    own: rustc_hash::FxHashMap<usize, TermStateSlot>,
    /// The term state whose list the engine's is: a reference of Lean code's own, 0 for the native caller's.
    pub current: usize,
    synthesis_scopes: Vec<SynthesisScope>,
}

impl TermStates {
    /// The roots' mark before a `runTerm` or `runTactic`, for `end_term_state_roots` after it.
    pub fn roots(&self) -> usize {
        self.roots.len()
    }
    fn is_root(&self, r: O) -> bool {
        self.roots.iter().any(|&(root, _, _)| root == r)
    }
    fn root_owner(&self, r: O) -> Option<usize> {
        self.roots.iter().rev().find_map(|&(root, owner, _)| (root == r).then_some(owner))
    }
    fn last_of(&self, r: O, owner: usize) -> Option<usize> {
        self.roots.iter().rev().find_map(|&(root, _, last)| (root == r).then_some(last))
            .or_else(|| self.own.get(&owner).and_then(|slot| slot.last))
    }
    fn set_last_of(&mut self, r: O, owner: usize, key: usize) {
        if let Some(entry) = self.roots.iter_mut().rev().find(|entry| entry.0 == r) {
            entry.2 = key;
        }
        if let Some(slot) = self.own.get_mut(&owner) {
            slot.last = Some(key);
        }
    }
    fn drop_roots(&mut self, mark: usize) {
        for (r, _, _) in self.roots.drain(mark..) {
            dec(r);
        }
    }
    pub fn clear(&mut self) {
        self.own.clear();
        self.synthesis_scopes.clear();
    }
    fn scope_pending(&self, owner: usize, pending: &mut crate::elab::Pending) {
        for scope in &self.synthesis_scopes {
            if scope.owner == owner {
                pending.retain(|id| !scope.saved.contains(id));
            }
        }
    }
    /// The term states of a task that starts now in Lean code of the running one: the running one's, without the
    /// roots of its native calls.
    pub fn fork(&self) -> Self {
        let own = self.own.iter().map(|(&k, slot)| (k, slot.fork())).collect();
        TermStates { roots: Vec::new(), own, current: self.current, synthesis_scopes: self.synthesis_scopes.clone() }
    }
}

impl Drop for TermStates {
    fn drop(&mut self) {
        self.drop_roots(0);
    }
}

/// `Leap.termStateRoot (r)`: `r` is the term state of the `runTerm` or `runTactic` running.
fn term_state_root_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let r = a[0] as O;
    let owner = rt.host.term_states.current;
    let mut st = unsafe { *cell_val(r) };
    let needs_fresh = unsafe { !is_scalar(st) && ref_count(st) == 0 }
        || rt.host.term_states.own.get(&owner).is_some_and(|slot| slot.versions.contains_key(&(st as usize)));
    if needs_fresh {
        let fresh = unsafe { copy_ctor(st) };
        unsafe {
            dec(st);
            *cell_val(r) = fresh;
        }
        st = fresh;
    }
    let captured = NativeTermState::capture(rt.elab());
    inc(st);
    let obj = unsafe { Obj::from_raw(st) };
    let key = st as usize;
    rt.host.term_states.own.entry(owner).or_default().record_version(key, obj, captured);
    inc(r);
    rt.host.term_states.roots.push((r, owner, key));
    ok(bx(0))
}

/// Release the root term states pushed since `mark`, syncing any direct `Term.State` restore they left behind.
pub(super) fn end_term_state_roots<C: Core>(rt: &mut Rt<H<C>>, mark: usize) {
    let popped: Vec<(O, usize, usize)> = rt.host.term_states.roots.drain(mark..).collect();
    for (r, owner, last) in popped.into_iter().rev() {
        let st = unsafe { *cell_val(r) };
        if st as usize != last {
            sync_restored_term_state_from(rt, r, owner, st);
        }
        dec(r);
    }
}

/// Install an owner's pending work and keep the outgoing state available to term-state restores.
fn switch_term_state<C: Core>(rt: &mut Rt<H<C>>, owner: usize) -> usize {
    let outgoing = std::mem::replace(&mut rt.host.term_states.current, owner);
    let mut next = std::mem::take(&mut rt.host.term_states.own.get_mut(&owner).expect("term state slot").suspended);
    rt.host.term_states.scope_pending(owner, &mut next.pending);
    let saved = next.swap(rt.elab());
    rt.host.term_states.own.entry(outgoing).or_default().suspended = saved;
    outgoing
}

fn restore_term_state<C: Core>(rt: &mut Rt<H<C>>, owner: usize, saved: NativeTermState) {
    let mut saved = saved;
    rt.host.term_states.scope_pending(owner, &mut saved.pending);
    if owner == rt.host.term_states.current {
        saved.swap(rt.elab());
    } else {
        rt.host.term_states.own.entry(owner).or_default().suspended = saved;
    }
}

/// If Lean restored `*r` (or a `Term.SavedState`'s `s.elab`) to an earlier recorded `Term.State` for `owner`,
/// restore its native term state and bind the post-restore `*r` pointer (which `setInfoState` may have copied) to it.
fn sync_restored_term_state_from<C: Core>(rt: &mut Rt<H<C>>, r: O, owner: usize, saved_state: O) {
    let after = unsafe { *cell_val(r) };
    let after_key = after as usize;
    let saved_key = saved_state as usize;
    let restored = {
        let Some(slot) = rt.host.term_states.own.get(&owner) else { return };
        slot.versions.get(&saved_key)
            .or_else(|| slot.versions.get(&after_key))
            .map(|(_, saved)| saved.clone())
    };
    if let Some(saved) = restored {
        restore_term_state(rt, owner, saved);
        let current = if owner == rt.host.term_states.current {
            NativeTermState::capture(rt.elab())
        } else {
            rt.host.term_states.own.get(&owner).map(|s| s.suspended.clone()).unwrap_or_default()
        };
        if let Some(slot) = rt.host.term_states.own.get_mut(&owner) {
            if after_key != saved_key && !slot.versions.contains_key(&after_key) {
                inc(after);
                let obj = unsafe { Obj::from_raw(after) };
                slot.record_version(after_key, obj, current);
            }
        }
        rt.host.term_states.set_last_of(r, owner, after_key);
    }
}

/// Sync the currently installed owner's native term state with `*r` on entry to a native `TermElabM` call.
fn sync_in_term_state<C: Core>(rt: &mut Rt<H<C>>, r: O) {
    let owner = rt.host.term_states.current;
    let st = unsafe { *cell_val(r) };
    let key = st as usize;
    if rt.host.term_states.last_of(r, owner) == Some(key) {
        return;
    }
    let restored = rt.host.term_states.own.get(&owner)
        .and_then(|slot| slot.versions.get(&key).map(|(_, saved)| saved.clone()));
    if let Some(saved) = restored {
        restore_term_state(rt, owner, saved);
        rt.host.term_states.set_last_of(r, owner, key);
    } else {
        let captured = NativeTermState::capture(rt.elab());
        inc(st);
        let obj = unsafe { Obj::from_raw(st) };
        rt.host.term_states.own.entry(owner).or_default().record_version(key, obj, captured);
        rt.host.term_states.set_last_of(r, owner, key);
    }
}

/// Publish native term-state changes on `*r` so an earlier `Term.SavedState` keeps its own `Term.State` pointer.
fn sync_out_term_state<C: Core>(rt: &mut Rt<H<C>>, r: O) {
    let owner = rt.host.term_states.current;
    let st = unsafe { *cell_val(r) };
    let key = st as usize;
    let existing_holds = {
        let el = rt.host.elab_ref();
        rt.host.term_states.own.get(&owner).and_then(|slot| slot.versions.get(&key).map(|(_, saved)| saved.holds(el)))
    };
    let final_key = match existing_holds {
        Some(true) => key,
        Some(false) => {
            let fresh = unsafe { copy_ctor(st) };
            unsafe {
                dec(st);
                *cell_val(r) = fresh;
            }
            let captured = NativeTermState::capture(rt.elab());
            inc(fresh);
            let obj = unsafe { Obj::from_raw(fresh) };
            rt.host.term_states.own.entry(owner).or_default().record_version(fresh as usize, obj, captured);
            fresh as usize
        }
        None => {
            let captured = NativeTermState::capture(rt.elab());
            inc(st);
            let obj = unsafe { Obj::from_raw(st) };
            rt.host.term_states.own.entry(owner).or_default().record_version(key, obj, captured);
            key
        }
    };
    rt.host.term_states.set_last_of(r, owner, final_key);
}

/// Keep the term state installed and synchronized with Lean's `Term.State` reference across a native call.
fn with_term_state<C: Core, T>(rt: &mut Rt<H<C>>, r: O, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    let owner = rt.host.term_states.root_owner(r).unwrap_or(r as usize);
    let switched = if rt.host.term_states.current != owner {
        if owner != 0 {
            rt.host.term_states.own.entry(owner).or_insert_with(|| {
                inc(r);
                TermStateSlot { _reference: Some(unsafe { Obj::from_raw(r) }), ..Default::default() }
            });
        } else {
            rt.host.term_states.own.entry(0).or_default();
        }
        Some(switch_term_state(rt, owner))
    } else {
        None
    };
    sync_in_term_state(rt, r);
    let result = f(rt);
    sync_out_term_state(rt, r);
    if let Some(outer) = switched {
        switch_term_state(rt, outer);
    }
    result
}

/// For the Lean code of a running command (not a native declaration's), the auxiliary declarations the native
/// elaborator made for it so far: constants of the module and of the environment in the `Core.State` reference
/// `core_ref`, with their records, as Lean's `addDecl` of an auxiliary lemma or matcher has them there at once (the
/// compiler finds a matcher it inlines through them).
pub(super) fn commit_command_aux<C: Core>(rt: &mut Rt<H<C>>, core_ctx: O, core_ref: O) -> R<crate::meta::R<()>> {
    if !rt.host.command || !rt.host.realizing.is_empty() {
        return Ok(Ok(()));
    }
    let mark = rt.host.command_aux;
    let e = rt.elab();
    let names: Vec<crate::name::Name> = e.aux_decls.get(mark..).unwrap_or_default().iter().map(|d| d.name).collect();
    if names.is_empty() {
        return Ok(Ok(()));
    }
    let queued = e.new_entries.len();
    if let Err(x) = e.commit_aux_since(mark) {
        return Ok(Err(x));
    }
    // Their records are in force at once, in the layers that logged them.
    let recs = e.new_entries.split_off(queued);
    e.publish_entries(recs);
    super::env::added_constants(rt, &names, core_ref);
    if !super::file_build() { return Ok(Ok(())); }
    // A Lean caller can compile code using these constants before the command ends.
    let e = rt.elab();
    let groups: Vec<_> = e.compile_queue.extract_if(.., |group| group.names.iter().all(|n| names.contains(n))).collect();
    let inlines: Vec<_> = e.inline_marks.extract_if(.., |(n, _, _)| names.contains(n)).collect();
    let impls: Vec<_> = e.implemented_by.extract_if(.., |(n, _)| names.contains(n)).collect();
    if groups.is_empty() && inlines.is_empty() && impls.is_empty() { return Ok(Ok(())); }
    let [inlines, impls, groups] = super::compile_arguments(rt, &groups, &inlines, &impls).map(super::env::State);
    let f = rt.find_str("Leap.compileDeclarations").expect("compiler declarations entry point");
    let args = [inlines.0 as u64, impls.0 as u64, groups.0 as u64,
        core_ctx as u64, core_ref as u64, bx(0) as u64];
    // The compiler opens its own MetaM while the command may still be elaborating a term.
    let result = super::env::State(state::isolated(rt, |rt| rt.call_borrowing(f, &args))? as O);
    if unsafe { tag(result.0) } == 0 { return Ok(Ok(())); }
    let ex = unsafe { ctor_get(result.0, 0) };
    Ok(Err(super::frame::exception(rt, ex)?))
}

/// `Meta.Context`'s fields.
const MCTX_CONFIG: usize = 0;
const MCTX_LCTX: usize = 2;
const MCTX_LOCAL_INSTANCES: usize = 3;
pub(super) const MCTX_DEF_EQ_CONTEXT: usize = 4;

/// `Meta.Context`'s scalar fields, after its seven objects: `trackZetaDelta`, `univApprox`, `inTypeClassResolution`.
const MCTX_OBJS: usize = 7;
const MCTX_ZETA_DELTA_SET: usize = 1;
const MCTX_CUSTOM_CAN_UNFOLD: usize = 6;
const MCTX_SYNTH_PENDING_DEPTH: usize = 5;

/// The key of the `Meta.Config` of Lean code's Meta context `meta_ctx` (`ConfigWithKey.key`, `Config.toKey`).
fn config_key(meta_ctx: O) -> u64 {
    unsafe { (ctor_scalar(ctor_get(meta_ctx, MCTX_CONFIG), 1, 0) as *const u64).read_unaligned() }
}

/// Set the engine up for a `MetaM` operation called from Lean code (Meta context, Meta state, Core context and Core
/// state references, all borrowed): `enter_elaborator`'s setup, in the view of the constants of the caller's
/// environment (the exported one when it `isExporting`, as Lean's `Environment.find?` reads it).
pub(super) fn enter<C: Core>(rt: &mut Rt<H<C>>, meta_ctx: O, ms_ref: O, core_ctx: O, cs_ref: O) -> R<EnteredMeta> {
    let exported = super::env::exporting(unsafe { ctor_get(*cell_val(cs_ref), 0) });
    enter_in_view(rt, meta_ctx, ms_ref, core_ctx, cs_ref, exported)
}

/// Set the engine up for a call of the native elaborator from Lean code (Meta context, Meta state, Core context and
/// Core state references, all borrowed): metavariable context, local context, and every Meta setting of the caller's
/// (`Core::enter_meta_config`), in the declaration's view of the constants. The elaborator takes the caller's public
/// scope (`options::with_core_rt`) and decides from it where it reads the exported view, as it does for the
/// module's own commands.
pub(super) fn enter_elaborator<C: Core>(rt: &mut Rt<H<C>>, meta_ctx: O, ms_ref: O, core_ctx: O, cs_ref: O) -> R<EnteredMeta> {
    enter_in_view(rt, meta_ctx, ms_ref, core_ctx, cs_ref, false)
}

fn enter_in_view<C: Core>(rt: &mut Rt<H<C>>, meta_ctx: O, ms_ref: O, core_ctx: O, cs_ref: O, exported: bool) -> R<EnteredMeta> {
    let engine = super::layers::prepare_caller(rt, cs_ref)?;
    let outer = super::enter_caller(rt, cs_ref);
    match enter_caller_view(rt, meta_ctx, ms_ref, core_ctx, cs_ref, exported, outer.clone()) {
        Ok(mut entered) => {
            entered.records = engine.then(|| super::layers::enter(rt));
            Ok(entered)
        }
        Err(error) => {
            super::leave_caller(rt, outer);
            Err(error)
        }
    }
}

fn enter_caller_view<C: Core>(rt: &mut Rt<H<C>>, meta_ctx: O, ms_ref: O, core_ctx: O, cs_ref: O, exported: bool, branch: crate::meta::BranchState) -> R<EnteredMeta> {
    sync_context(rt, meta_ctx, ms_ref)?;
    let pending = super::postponed::read_state(rt, unsafe { Ref::from_raw(ms_ref).cast() })?;
    let mut zeta_set = rustc_hash::FxHashSet::default();
    if !is_scalar(unsafe { ctor_get(meta_ctx, MCTX_ZETA_DELTA_SET) }) {
        inc(meta_ctx);
        let ids = rt.call(rt.host.fns.zeta_delta_fvars, &[meta_ctx as u64])? as O;
        let here: rustc_hash::FxHashSet<u32> = {
            let m = &rt.elab().m;
            m.ctx_fvars(m.lctx()).into_iter().collect()
        };
        for &id in objs(ids).iter() {
            // An `FVarId` is its unboxed name.
            let key = lean_rt::name::NameKey(id);
            // The ID's variable in the caller's context, of the declarations Lean code made under it (`in_context`).
            let alt = rt.host.hs.fvar_alts().get(&key).and_then(|xs| xs.iter().copied().find(|x| here.contains(x)));
            match alt.or_else(|| rt.host.hs.fvar_of.get(&key).copied()) {
                Some(x) => { zeta_set.insert(x); }
                None => { dec(ids); return trap("a zetaDeltaSet variable the engine does not know"); }
            }
        }
        dec(ids);
    }
    let (track, univ_approx, in_tc) = unsafe {
        (*ctor_scalar(meta_ctx, MCTX_OBJS, 0) != 0, *ctor_scalar(meta_ctx, MCTX_OBJS, 1) != 0, *ctor_scalar(meta_ctx, MCTX_OBJS, 2) != 0)
    };
    let custom = unsafe { ctor_get(meta_ctx, MCTX_CUSTOM_CAN_UNFOLD) };
    let can_unfold: Option<crate::meta::CanUnfold> = (!is_scalar(custom)).then(|| {
        let (p, cfg) = unsafe { (ctor_get(custom, 0) as usize, ctor_get(ctor_get(meta_ctx, MCTX_CONFIG), 0) as usize) };
        let (core_ctx, cs_ref) = (core_ctx as usize, cs_ref as usize);
        let el = rt.elab();
        let (module, module_file, kinds) = (el.module, el.module_file, el.k.clone());
        // The elaborators the predicate's calls hold the lending engine's data in, one per nested call.
        let held: std::cell::RefCell<Vec<Box<crate::elab::Elab<C>>>> = Default::default();
        std::rc::Rc::new(move |engine: &mut crate::meta::Meta, n: crate::name::Name| {
            // The engine lends itself to the predicate, whose Lean code runs on an elaborator of its own holding the
            // engine's data for the call.
            let mut el = held.borrow_mut().pop().unwrap_or_else(|| {
                let mut el = Box::new(crate::elab::Elab::with_kinds(C::vacant(engine), kinds.clone()));
                el.module = module;
                el.module_file = module_file;
                el
            });
            std::mem::swap(el.m.engine(), engine);
            let r = {
                let mut meta = super::Meta::enter(&mut el).expect("a loaded meta layer");
                let rt = &mut meta.rt;
                match custom_can_unfold(rt, p as O, cfg as O, core_ctx as O, cs_ref as O, n) {
                    Ok(Ok(b)) => b,
                    Ok(Err(msg)) | Err(lean_rt::interp::Trap(msg)) => {
                        rt.host.unfold_failure.get_or_insert(msg);
                        false
                    }
                }
            };
            std::mem::swap(el.m.engine(), engine);
            held.borrow_mut().push(el);
            r
        }) as crate::meta::CanUnfold
    });
    let key = config_key(meta_ctx);
    let mark = rt.elab().m.lean_fresh();
    let scope = super::messages::enter(rt, super::messages::Caller::Core(cs_ref));
    let outer_depth = rt.elab().m.replace_recursion_depth(core_recursion_depth(core_ctx));
    rt.host.fresh_marks.push((mark, cs_ref, scope, outer_depth));
    let engine = &mut rt.elab().m;
    let view = engine.enter_view(exported);
    let config = engine.enter_meta_config(key, zeta_set, univ_approx, in_tc, track, can_unfold);
    let pending = engine.replace_postponed_levels(pending);
    // Core.Context has three object fields followed by the flags `diag` and `suppressElabErrors`.
    let diagnostics = unsafe { *ctor_scalar(core_ctx, 3, 0) != 0 };
    let outer_diagnostics = std::mem::replace(&mut engine.opts_mut().diagnostics, diagnostics);
    let reduction = diagnostics.then(|| std::mem::take(engine.reduction_diagnostics()));
    let smart_unfolding = engine.enter_smart_unfolding(super::options::smart_unfolding(core_ctx));
    Ok(EnteredMeta { config: Some(config), pending, core_ctx, meta_ctx, reduction,
        outer_diagnostics, smart_unfolding, view, branch: Some(branch), records: None })
}

/// The recursion reader of a Lean call, including changes made directly to `Core.Context`.
pub(super) fn core_recursion_depth(ctx: O) -> crate::core::RecursionDepth {
    let nat = |o| unsafe { Ref::from_raw(o).cast::<Nat>() }.to_machine().unwrap_or(u32::MAX);
    unsafe {
        crate::core::RecursionDepth {
            current: nat(ctor_get(ctx, 1)), // Core.Context.currRecDepth
            limit: Some(nat(ctor_get(ctor_get(ctx, 0), 3))), // Core.Context.Cold.maxRecDepth
        }
    }
}

/// The heartbeat budget of a Lean call (`Core.Context.Cold.initHeartbeats` and `maxHeartbeats`), which
/// `withCurrHeartbeats` restarts, as [`crate::core::Core::replace_core_budget`] takes it.
pub(super) fn core_heartbeat_budget(ctx: O) -> (u64, u64) {
    let nat = |o| unsafe { Ref::from_raw(o).cast::<Nat>() }.to_machine().unwrap_or(u64::MAX);
    unsafe { (nat(ctor_get(ctor_get(ctx, 0), 6)), nat(ctor_get(ctor_get(ctx, 0), 7))) }
}

/// Continue in an existing Core reader at the native caller's current recursion depth.
pub(super) fn core_at_depth(ctx: O, depth: u32) -> O {
    let depth = bx(depth as usize);
    unsafe {
        if ctor_get(ctx, 1) == depth {
            inc(ctx);
            return ctx;
        }
        let ctx = copy_ctor(ctx);
        dec(ctor_get(ctx, 1));
        ctor_set(ctx, 1, depth);
        ctx
    }
}

/// Lean code's unfolding predicate `p` (`Config → ConstantInfo → CoreM Bool`) on the definition `n` with `cfg`, in
/// the caller's Core context and state (all borrowed); `Err` with an exception's message.
fn custom_can_unfold<C: Core>(rt: &mut Rt<H<C>>, p: O, cfg: O, core_ctx: O, cs_ref: O, n: crate::name::Name) -> R<Result<bool, String>> {
    let env = unsafe { ctor_get(*cell_val(cs_ref), 0) };
    let name = super::syntax::lean_name(&mut rt.host, n);
    let Some(info) = super::env::lookup_constant(rt, env, name)? else { return Ok(Ok(false)) };
    let core_ctx = core_at_depth(core_ctx, rt.elab().m.recursion_depth().current);
    for o in [p, cfg, info.0, cs_ref] {
        inc(o);
    }
    let r = rt.apply(p, &[cfg, info.0, core_ctx, cs_ref, bx(0)])?;
    let out = if unsafe { tag(r) } == 0 {
        Ok(unsafe { ctor_get(r, 0) } != bx(0))
    } else {
        Err("a custom unfolding predicate threw an exception".to_string())
    };
    dec(r);
    Ok(out)
}

macro_rules! entered_try {
    ($rt:expr, $state:expr, $entered:expr, $result:expr) => {
        match $result {
            Ok(value) => value,
            Err(err) => return abort($rt, $state, $entered, err),
        }
    };
}

fn sync_context<C: Core>(rt: &mut Rt<H<C>>, meta_ctx: O, ms_ref: O) -> R<()> {
    // The metavariable context first: the local context's types mention its metavariables.
    let st = unsafe { *cell_val(ms_ref) };
    state::sync(rt, unsafe { ctor_get(st, 0) })?;
    let lctx = unsafe { ctor_get(meta_ctx, MCTX_LCTX) };
    let c = state::to_ctx(rt, unsafe { Ref::from_raw(lctx) })?;
    rt.elab().m.set_lctx(c);
    Ok(())
}

pub(super) struct EnteredMeta {
    config: Option<crate::core::MetaConfigSaved>,
    pending: Vec<crate::meta::Postponed>,
    core_ctx: O,
    meta_ctx: O,
    reduction: Option<crate::meta::diagnostics::Reduction>,
    outer_diagnostics: bool,
    smart_unfolding: Option<Box<crate::meta::SmartUnfoldingSaved>>,
    view: Option<crate::meta::ViewSaved>,
    /// The engine's view of the module's constants before the call (`enter_caller`), for one that takes the caller's.
    branch: Option<crate::meta::BranchState>,
    /// Native records that the callback adds to the caller's Core environment.
    records: Option<super::layers::Entered>,
}

/// Enter a `MetaM` operation that does not use the caller's Meta configuration.
fn enter_independent<C: Core>(rt: &mut Rt<H<C>>, meta_ctx: O, ms_ref: O, core_ctx: O) -> R<EnteredMeta> {
    sync_context(rt, meta_ctx, ms_ref)?;
    let pending = super::postponed::read_state(rt, unsafe { Ref::from_raw(ms_ref).cast() })?;
    let pending = rt.elab().m.replace_postponed_levels(pending);
    Ok(EnteredMeta { config: None, pending, core_ctx, meta_ctx, reduction: None,
        outer_diagnostics: rt.elab().m.opts().diagnostics, smart_unfolding: None, view: None, branch: None, records: None })
}

/// After the call: write what the engine added that Lean reaches from `roots` (the call's results) into
/// `Meta.State`.
pub(super) fn leave<C: Core>(rt: &mut Rt<H<C>>, ms_ref: O, old: EnteredMeta, roots: &[Expr]) -> R<()> {
    let st = unsafe { *cell_val(ms_ref) };
    let m = unsafe { Ref::from_raw(st).cast::<lean_rt::views::MetaState>() }.mctx().to_owned();
    leave_from(rt, ms_ref, old, roots, m)
}

/// Publish against the supplied (owned) entry context, even if a callback changed Lean's current context.
pub(super) fn leave_from<C: Core>(rt: &mut Rt<H<C>>, ms_ref: O, old: EnteredMeta, roots: &[Expr], m: Obj<lean_rt::views::MetavarContext>) -> R<()> {
    // The call's Meta traces join the caller's at its end, before the caller's next own trace node.
    emit_meta_traces(rt, old.core_ctx)?;
    let mut roots = std::borrow::Cow::Borrowed(roots);
    super::postponed::extend_roots(&mut rt.elab().m, &mut roots);
    exit_config(rt, ms_ref, old)?;
    let m2 = state::write_back(rt, m, &roots)?;
    if m2.borrow().raw() == unsafe { ctor_get(*cell_val(ms_ref), 0) } {
        return Ok(());
    }
    unsafe {
        let st = *cell_val(ms_ref);
        let st2 = if is_exclusive(st) { st } else { copy_ctor(st) };
        if st2 != st {
            dec(st);
        }
        dec(ctor_get(st2, 0));
        ctor_set(st2, 0, m2.into_raw());
        *cell_val(ms_ref) = st2;
    }
    Ok(())
}

/// Advance the name generator of the Core state `cs_ref` (borrowed) by `drawn` names (`Leap.advanceNGen`).
fn advance_ngen<C: Core>(rt: &mut Rt<H<C>>, cs_ref: O, drawn: u64) -> R<()> {
    if drawn == 0 {
        return Ok(());
    }
    let st = unsafe { *cell_val(cs_ref) };
    inc(st);
    let f = rt.find_str("Leap.advanceNGen").expect("Leap.advanceNGen");
    let st2 = rt.call(f, &[st as u64, lean_rt::prims::num::mk_nat_u64(drawn) as u64])? as O;
    unsafe {
        dec(*cell_val(cs_ref));
        *cell_val(cs_ref) = st2;
    }
    Ok(())
}

/// Bring back the engine's Meta settings `enter` replaced: the let variables `whnf` unfolded under
/// `trackZetaDelta` go to `Meta.State.zetaDeltaFVarIds`, and an exception of Lean code's unfolding predicate stops
/// the call.
pub(super) fn exit_config<C: Core>(rt: &mut Rt<H<C>>, ms_ref: O, old: EnteredMeta) -> R<()> {
    exit_meta(rt, ms_ref, old, true)
}

pub(super) fn abort<C: Core, T>(rt: &mut Rt<H<C>>, ms_ref: O, old: EnteredMeta, err: lean_rt::interp::Trap) -> R<T> {
    let _ = exit_meta(rt, ms_ref, old, false);
    Err(err)
}

fn exit_meta<C: Core>(rt: &mut Rt<H<C>>, ms_ref: O, old: EnteredMeta, publish: bool) -> R<()> {
    if let Some(outer) = old.branch { super::leave_caller(rt, outer); }
    let pending = rt.elab().m.replace_postponed_levels(old.pending);
    let written = if publish { super::postponed::write_state(rt, unsafe { Ref::from_raw(ms_ref).cast() }, &pending,
        unsafe { Ref::from_raw(old.core_ctx).cast() }, unsafe { Ref::from_raw(old.meta_ctx).cast() }) } else { Ok(()) };
    let Some(config) = old.config else { return written };
    let engine = &mut rt.elab().m;
    engine.exit_smart_unfolding(old.smart_unfolding);
    engine.opts_mut().diagnostics = old.outer_diagnostics;
    let reduction = old.reduction.map(|outer| std::mem::replace(engine.reduction_diagnostics(), outer));
    let tracked = engine.exit_meta_config(config);
    engine.leave_view(old.view);
    // The names Lean's implementation would have drawn during the call.
    let (mark, cs_ref, scope, outer_depth) = rt.host.fresh_marks.pop().expect("an engine call's entry mark");
    if let Some(records) = old.records {
        super::layers::leave_into(rt, records, cs_ref);
    }
    rt.elab().m.replace_recursion_depth(outer_depth);
    super::messages::leave(rt, scope)?;
    written?;
    let refused = rt.elab().m.take_refused_exponents();
    // A call that reached `maxRecDepth` returned Lean's runtime exception; the limit is the caller's again.
    rt.elab().m.take_rec_depth_exceeded();
    if publish {
        log_refused_exponents(rt, old.core_ctx, cs_ref, refused)?;
    }
    if publish && let Some(reduction) = reduction {
        super::diagnostics::publish(rt, ms_ref, reduction)?;
    }
    let drawn = rt.elab().m.lean_fresh() - mark;
    advance_ngen(rt, cs_ref, drawn)?;
    if let Some(msg) = rt.host.unfold_failure.take() {
        return trap(msg);
    }
    if tracked.is_empty() {
        return Ok(());
    }
    let mut ids: Vec<Obj> = tracked.into_iter().map(|x| handles::fvar_name(&mut rt.host, x).erase()).collect();
    ids.sort_by_key(|o| o.borrow().addr());
    let ids = Obj::array(ids.into_iter()).into_raw();
    let st = unsafe { *cell_val(ms_ref) };
    inc(st);
    let f = rt.find_str("Leap.addZetaDeltaFVarIds").expect("Leap.addZetaDeltaFVarIds");
    let st2 = rt.call(f, &[st as u64, ids as u64])? as O;
    unsafe {
        dec(*cell_val(ms_ref));
        *cell_val(ms_ref) = st2;
    }
    Ok(())
}

/// The warnings of Lean's `checkExponent` for the exponents a call refused (`Leap.warnExponent`), in the caller's Core
/// context and state (borrowed): its reference, and its message log's kinds logged once.
fn log_refused_exponents<C: Core>(rt: &mut Rt<H<C>>, core_ctx: O, cs_ref: O, refused: Vec<num_bigint::BigUint>) -> R<()> {
    for n in refused {
        let n = lean_rt::prims::num::mk_nat(num_bigint::BigInt::from(n));
        let f = super::fun(rt, "Leap.warnExponent");
        let r = rt.call_borrowing(f, &[n as u64, core_ctx as u64, cs_ref as u64, bx(0) as u64])? as O;
        dec(n);
        let failed = unsafe { tag(r) } != 0;
        dec(r);
        if failed { return trap("logging an exponent warning threw an exception"); }
    }
    Ok(())
}

/// Interpret the free variable names of a Lean expression in the caller's local context.
pub(super) fn in_context<C: Core>(rt: &mut Rt<H<C>>, e: Expr) -> Expr {
    let m = &mut rt.elab().m;
    m.fvars_in_context(m.lctx(), e)
}

/// Add the caller's auxiliary declarations (`LocalContext.auxDeclToFullName` of `meta_ctx`'s local context, borrowed)
/// to the native elaborator's for a term elaboration, as name resolution reads them; returns how many it had.
fn enter_aux_decls<C: Core>(rt: &mut Rt<H<C>>, meta_ctx: O) -> R<usize> {
    let before = rt.elab().aux_rec_decls.len();
    let lctx = unsafe { ctor_get(meta_ctx, MCTX_LCTX) };
    inc(lctx);
    let f = rt.find_str("Leap.auxDecls").expect("Leap.auxDecls");
    let ds = rt.call(f, &[lctx as u64])? as O;
    let here: rustc_hash::FxHashSet<u32> = {
        let m = &rt.elab().m;
        m.ctx_fvars(m.lctx()).into_iter().collect()
    };
    for &d in objs(ds).iter() {
        let (id, n) = unsafe { (ctor_get(d, 0), ctor_get(d, 1)) };
        // `FVarId`, a structure of one field, is its `Name`.
        let key = lean_rt::name::NameKey(id);
        let alt = rt.host.hs.fvar_alts().get(&key).and_then(|xs| xs.iter().copied().find(|x| here.contains(x)));
        let Some(x) = alt.or_else(|| rt.host.hs.fvar_of.get(&key).copied()) else {
            dec(ds);
            std::rc::Rc::make_mut(&mut rt.elab().aux_rec_decls).truncate(before);
            return trap("an auxiliary declaration the engine does not know");
        };
        let n = super::syntax::native_name(&mut rt.host, n);
        let e = rt.elab();
        if e.aux_rec_name(x).is_none() {
            std::rc::Rc::make_mut(&mut e.aux_rec_decls).push((x, n));
        }
    }
    dec(ds);
    Ok(before)
}

/// The engine term of Lean code's `o` (borrowed) in the current context (`in_context`).
pub(super) fn to_expr_here<C: Core>(rt: &mut Rt<H<C>>, o: Ref<'_, lean::Expr>) -> R<Expr> {
    let e = to_expr(&mut rt.host, o.erase())?;
    Ok(in_context(rt, e))
}

fn ok(v: O) -> R<u64> {
    Ok(io_ok(v) as u64)
}

/// The error `throwError msg` raises: `Exception.error ref (MessageData.ofFormat (format msg))`.
pub(super) fn meta_error<C: Core>(rt: &mut Rt<H<C>>, msg: &str) -> R<u64> {
    if rt.trace_frames {
        eprintln!("[meta] error {msg} (in {})", rt.current_frames());
    }
    let f = rt.host.fns.mk_error;
    let m = mk_string(msg);
    let e = rt.call(f, &[m as u64])? as O;
    unsafe {
        let r = alloc_ctor(1, 1, 0);
        ctor_set(r, 0, e);
        Ok(r as u64)
    }
}

fn engine_err<C: Core, T>(rt: &mut Rt<H<C>>, r: crate::meta::R<T>) -> Result<T, R<u64>> {
    match r {
        Ok(v) => Ok(v),
        Err(e) => Err(ex_error(rt, e)),
    }
}

/// Weak-head normalization returns binders, sorts and literals with their original
/// subterms. Lean code can index those subterms by pointer after hash-consing them.
fn whnf_value<C: Core>(rt: &mut Rt<H<C>>, e: O) -> R<Option<O>> {
    let term = unsafe { Ref::from_raw(e).cast::<lean::Expr>() };
    if matches!(term.view(rt)?, ExprView::Sort(_) | ExprView::Lam(_) | ExprView::ForallE(_) | ExprView::Lit(_)) {
        inc(e);
        Ok(Some(e))
    } else {
        Ok(None)
    }
}

/// An inductive type at the head has no reduction rule. Its arguments are not
/// inspected by weak-head normalization, so a saved context need not be imported.
fn whnf_frozen_inductive<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<Option<u64>> {
    let state = unsafe { *cell_val(a[2] as O) };
    let mctx = unsafe { ctor_get(state, 0) };
    if !rt.host.frozen_mctxs.is_frozen(mctx) { return Ok(None); }
    let core = a[3] as O;
    if unsafe { *ctor_scalar(core, 3, 0) } != 0 { return Ok(None); }
    let term = unsafe { Ref::from_raw(a[0] as O).cast::<lean::Expr>() };
    let mut head = term;
    while let ExprView::App(app) = head.view(rt)? { head = app.fn_(rt)?; }
    let ExprView::Const(constant) = head.view(rt)? else { return Ok(None) };
    let name = constant.decl_name(rt)?;
    let env = unsafe { Ref::from_raw(ctor_get(*cell_val(a[4] as O), 0)) };
    let Some(info) = super::env::lookup_constant_info(rt, env, name)? else { return Ok(None) };
    if !matches!(info.borrow().view(), lean::ConstantInfoView::InductInfo(_)) { return Ok(None); }
    let name = super::syntax::native_name(&mut rt.host, name.raw());
    let info = rt.elab().m.info();
    if info.matchers.contains_key(&name) || info.projections.contains_key(&name) { return Ok(None); }
    let mut depth = core_recursion_depth(core);
    if let Err(error) = depth.enter(0) { return ex_error(rt, error).map(Some); }
    let label = unsafe { Obj::<Any>::from_raw(mk_string("whnf")) };
    let checked = check_system(rt, &[label.borrow().raw() as u64, a[3], a[4]])? as O;
    if unsafe { tag(checked) } != 0 { return Ok(Some(checked as u64)); }
    dec(checked);
    ok(term.to_owned().into_raw()).map(Some)
}

// `whnf (e) (ctx) (sref) (cctx) (csref) (world)`.
pub(super) fn whnf_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    if let Some(e) = whnf_value(rt, a[0] as O)? { return ok(e); }
    if let Some(value) = whnf_frozen_inductive(rt, a)? { return Ok(value); }
    let old = enter(rt, a[1] as O, a[2] as O, a[3] as O, a[4] as O)?;
    let e = entered_try!(rt, a[2] as O, old, to_expr_here(rt, unsafe { Ref::from_raw(a[0] as O).cast() }));
    let r = rt.elab().m.whnf(e);
    let r = match engine_err(rt, r) {
        Ok(r) => r,
        Err(e) => {
            leave(rt, a[2] as O, old, &[])?;
            return e;
        }
    };
    if rt.elab().m.take_rec_depth_exceeded() {
        leave(rt, a[2] as O, old, &[])?;
        return ex_error(rt, crate::meta::Ex::Error(crate::meta::MAX_REC_DEPTH_MESSAGE.into()));
    }
    leave(rt, a[2] as O, old, &[r])?;
    ok(expr(&mut rt.host, r).into_raw())
}

/// `whnfD`, `whnfR` and `whnfI` change only the reader's transparency before calling `whnf`.
fn whnf_fixed_in<C: Core, const MODE: u8>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let context = a[1] as O;
    let keyed = unsafe { ctor_get(context, MCTX_CONFIG) };
    if unsafe { *ctor_scalar(ctor_get(keyed, 0), 0, 9) } == MODE { return whnf_in(rt, a); }
    let set = rt.host.fns.config_set_transparency;
    let keyed = rt.call_borrowing(set, &[MODE as u64, keyed as u64])? as O;
    let context = unsafe {
        let copy = copy_ctor(context);
        dec(ctor_get(copy, MCTX_CONFIG));
        ctor_set(copy, MCTX_CONFIG, keyed);
        copy
    };
    let mut args = a.to_vec();
    args[1] = context as u64;
    let result = whnf_in(rt, &args);
    dec(context);
    result
}

/// `Core.checkSystem`'s common case; Lean constructs cancellation and timeout exceptions.
pub(super) fn check_system<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (cancel, max, init) = unsafe {
        let cold = ctor_get(a[1] as O, 0);
        (ctor_get(cold, 10), ctor_get(cold, 7), ctor_get(cold, 6))
    };
    // `checkInterrupted`: a cancellation token that is set (`IO.CancelToken.setRef`).
    if !is_scalar(cancel) && unsafe { *cell_val(ctor_get(ctor_get(cancel, 0), 1)) } != bx(0) {
        return lean_throw(rt, "Leap.throwInterrupt", &[], &a[1..3]);
    }
    // `checkMaxHeartbeats`.
    let limit: Ref<Nat> = unsafe { Ref::from_raw(max).cast() };
    let init: Ref<Nat> = unsafe { Ref::from_raw(init).cast() };
    if let Some(limit) = limit.to_machine::<u64>() && limit != 0
        && lean_rt::obj::heartbeats().saturating_sub(init.to_machine().unwrap_or(u64::MAX)) > limit
    {
        return lean_throw(rt, "Leap.throwHeartbeats", &[a[0], max as u64], &a[1..3]);
    }
    ok(bx(0))
}

/// The exception Lean's `thrower` (`CoreM` or `MetaM`) makes, on the borrowed arguments, contexts and state references.
fn lean_throw<C: Core>(rt: &mut Rt<H<C>>, thrower: &str, args: &[u64], ctx: &[u64]) -> R<u64> {
    let f = rt.find_str(thrower).unwrap_or_else(|| panic!("{thrower}"));
    let mut all = args.to_vec();
    all.extend_from_slice(ctx);
    all.push(bx(0) as u64);
    rt.call_borrowing(f, &all)
}

fn local_decl(context: O, id: O) -> R<Option<O>> {
    Ok(super::phm::id_value::<Any>(unsafe { Ref::from_raw(ctor_get(context, 0)).cast() }, unsafe { Ref::from_raw(id).cast() }).map(Ref::raw))
}

/// `withSynthesizeImp k postpone` and `withSynthesizeLightImp k` (any variant; the term state reference is the sixth
/// argument from the end): Lean's body, whose `pendingMVars := []` and `pendingMVars ++ pendingMVarsSaved` scope the
/// engine's pending list too, so that its synthesis sees only what `k` registered.
fn with_synthesis_scope<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let tsref = a[a.len() - 6] as O;
    with_term_state(rt, tsref, |rt| {
        let saved = std::mem::take(&mut rt.elab().pending);
        let owner = rt.host.term_states.current;
        rt.host.term_states.synthesis_scopes.push(SynthesisScope {
            owner,
            saved: saved.iter().copied().collect(),
        });
        // Give the inner scope its own `Term.State` pointer so a `Term.saveState` inside `k` restores the empty
        // inner pending list rather than the outer scope's.
        sync_out_term_state(rt, tsref);
        let r = rt.fallback(a);
        sync_in_term_state(rt, tsref);
        let scope = rt.host.term_states.synthesis_scopes.pop().expect("synthesis scope");
        assert_eq!(scope.owner, owner);
        let e = rt.elab();
        let mut new = std::mem::replace(&mut e.pending, saved);
        new.retain(|id| !scope.saved.contains(id));
        rt.host.term_states.scope_pending(owner, &mut new);
        let e = rt.elab();
        e.pending.extend(new);
        r
    })
}

/// `Lean.Elab.Term.saveState` (and `._redArg`): record the saved `Term.State` pointer with the owner's current
/// native term state so a later `SavedState.restore` always finds it, even if Lean mutated `Term.State` between
/// native calls before calling `saveState`.
fn term_save_state<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let tsref = if a.len() == 4 { a[0] as O } else { a[a.len() - 6] as O };
    let r = rt.fallback(a)?;
    if unsafe { tag(r as O) } == 0 {
        let owner = rt.host.term_states.root_owner(tsref).unwrap_or(tsref as usize);
        let saved_obj = unsafe { ctor_get(r as O, 0) };
        let elab_state = unsafe { ctor_get(saved_obj, 1) };
        let key = elab_state as usize;
        let is_current = owner == rt.host.term_states.current;
        // If Lean restored `*tsref` to an earlier recorded `Term.State` (e.g. `set s` in
        // `withoutModifyingElabMetaStateWithInfo`) before calling `saveState`, restore that snapshot
        // instead of overwriting it with the discarded native state.
        let action = {
            let is_last = rt.host.term_states.last_of(tsref, owner) == Some(key);
            let slot = rt.host.term_states.own.get(&owner);
            match slot.and_then(|s| s.versions.get(&key).map(|(_, v)| (is_last, v))) {
                Some((false, v)) => Some(Ok(v.clone())),
                Some((true, v)) => {
                    if is_current && !v.holds(rt.host.elab_ref()) {
                        Some(Err(()))
                    } else {
                        None
                    }
                }
                None => None,
            }
        };
        match action {
            Some(Ok(restored)) => {
                restore_term_state(rt, owner, restored);
                rt.host.term_states.set_last_of(tsref, owner, key);
            }
            Some(Err(())) => {
                let fresh = unsafe { copy_ctor(elab_state) };
                unsafe {
                    if *cell_val(tsref) == elab_state {
                        inc(fresh);
                        dec(elab_state);
                        *cell_val(tsref) = fresh;
                    }
                    dec(elab_state);
                    ctor_set(saved_obj, 1, fresh);
                }
                let captured = NativeTermState::capture(rt.elab());
                inc(fresh);
                let obj = unsafe { Obj::from_raw(fresh) };
                rt.host.term_states.own.entry(owner).or_default().record_version(fresh as usize, obj, captured);
                rt.host.term_states.set_last_of(tsref, owner, fresh as usize);
            }
            None => {
                if !rt.host.term_states.own.get(&owner).is_some_and(|s| s.versions.contains_key(&key)) {
                    let captured = if is_current {
                        NativeTermState::capture(rt.elab())
                    } else {
                        rt.host.term_states.own.get(&owner).map(|s| s.suspended.clone()).unwrap_or_default()
                    };
                    if !is_current && owner != 0 {
                        rt.host.term_states.own.entry(owner).or_insert_with(|| {
                            inc(tsref);
                            TermStateSlot { _reference: Some(unsafe { Obj::from_raw(tsref) }), ..Default::default() }
                        });
                    }
                    inc(elab_state);
                    let obj = unsafe { Obj::from_raw(elab_state) };
                    rt.host.term_states.own.entry(owner).or_default().record_version(key, obj, captured);
                }
                rt.host.term_states.set_last_of(tsref, owner, key);
            }
        }
    }
    Ok(r)
}

/// `Lean.Elab.Term.SavedState.restore` (and `._redArg`): after Lean restores `s.meta`, writes `s.elab` into
/// `tsref`, and (when `restoreInfo == false`) calls `setInfoState` which allocates a fresh `Term.State` copy in
/// `tsref`, look up `s.elab` to restore the native term state and record the post-restore `*tsref` pointer.
fn term_saved_state_restore<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let s_elab = unsafe { ctor_get(a[0] as O, 1) };
    let tsref = if a.len() == 6 { a[2] as O } else { a[a.len() - 6] as O };
    let r = rt.fallback(a)?;
    if unsafe { tag(r as O) } == 0 {
        let owner = rt.host.term_states.root_owner(tsref).unwrap_or(tsref as usize);
        sync_restored_term_state_from(rt, tsref, owner, s_elab);
    }
    Ok(r)
}

fn fvar_type<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let context = unsafe { ctor_get(a[1] as O, MCTX_LCTX) };
    if let Some(decl) = local_decl(context, a[0] as O)? {
        let ty = unsafe { ctor_get(decl, 3) };
        inc(ty);
        return ok(ty);
    }
    // `FVarId.throwUnknown`, in the Core context and state the variant passes (the last two before the world).
    let n = a.len();
    if n < 6 {
        return trap(format!("FVarId.getType of an undeclared variable through a {n}-argument variant"));
    }
    lean_throw(rt, "Leap.throwUnknownFVarId", &[a[0]], &a[n - 3..n - 1])
}

/// `whnfCore (e)` and the Meta and Core contexts and states: the engine's, in the caller's settings.
fn whnf_core_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    if let Some(e) = whnf_value(rt, a[0] as O)? { return ok(e); }
    let old = enter(rt, a[1] as O, a[2] as O, a[3] as O, a[4] as O)?;
    let e = entered_try!(rt, a[2] as O, old, to_expr(&mut rt.host, unsafe { arg(a, 0) }));
    let r = rt.elab().m.whnf_core(e);
    let r = match engine_err(rt, r) {
        Ok(r) => r,
        Err(e) => {
            leave(rt, a[2] as O, old, &[])?;
            return e;
        }
    };
    leave(rt, a[2] as O, old, &[r])?;
    ok(expr(&mut rt.host, r).into_raw())
}

/// `whnfEasyCases (e) (k)` and the Meta and Core contexts and states (all borrowed): binders, sorts, literals and
/// unassigned metavariables as they are, through annotations, assigned metavariables and the let variables
/// `zetaDelta` unfolds (recorded under `trackZetaDelta`), `k` on the rest.
fn whnf_easy_cases_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (k, meta_ctx, ms_ref) = (a[1] as O, a[2] as O, a[3] as O);
    let mut e = a[0] as O;
    loop {
        match unsafe { Ref::from_raw(e).cast::<lean::Expr>() }.view(rt)? {
            ExprView::Bvar(_) | ExprView::Sort(_) | ExprView::Lam(_) | ExprView::ForallE(_) | ExprView::Lit(_) => { inc(e); return ok(e); }
            ExprView::Mdata(v) => e = v.expr(rt)?.raw(),
            ExprView::Fvar(v) => {
                let id = v.fvar_id(rt)?.raw();
                let lctx = unsafe { ctor_get(meta_ctx, MCTX_LCTX) };
                let Some(decl) = local_decl(lctx, id)? else {
                    return lean_throw(rt, "Leap.throwUnknownFVarId", &[id as u64], &a[4..6]);
                };
                // `LocalDecl.ldecl` with `nondep := false`; its kind after `nondep`.
                if unsafe { tag(decl) } != 1 || unsafe { *ctor_scalar(decl, 5, 0) } != 0 {
                    inc(e);
                    return ok(e);
                }
                // `LocalDecl.isImplementationDetail`: any kind but `default`.
                let impl_detail = unsafe { *ctor_scalar(decl, 5, 1) } != 0;
                let zeta_delta = config_key(meta_ctx) >> 15 & 1 == 1;
                if !impl_detail && !zeta_delta && !in_zeta_delta_set(rt, meta_ctx, id)? {
                    inc(e);
                    return ok(e);
                }
                if unsafe { *ctor_scalar(meta_ctx, MCTX_OBJS, 0) } != 0 {
                    add_zeta_delta_fvar(rt, ms_ref, id)?;
                }
                e = unsafe { ctor_get(decl, 4) };
            }
            ExprView::Mvar(v) => {
                let mctx = unsafe { ctor_get(*cell_val(ms_ref), 0) };
                let name = v.mvar_id(rt)?.raw();
                let v = rt.call_borrowing(rt.host.fns.assignment_helpers[0], &[mctx as u64, name as u64])? as O;
                if is_scalar(v) {
                    inc(e);
                    return ok(e);
                }
                // The value stays alive with Lean's metavariable context, which holds it.
                e = unsafe { ctor_get(v, 0) };
                dec(v);
            }
            // Applications, constants, projections and lets.
            _ => {
                for &o in &[k, e, meta_ctx, ms_ref, a[4] as O, a[5] as O] {
                    inc(o);
                }
                return Ok(rt.apply(k, &[e, meta_ctx, ms_ref, a[4] as O, a[5] as O, bx(0)])? as u64);
            }
        }
    }
}

/// Whether the free variable `id` is in the caller's `zetaDeltaSet` (all borrowed).
fn in_zeta_delta_set<C: Core>(rt: &mut Rt<H<C>>, meta_ctx: O, id: O) -> R<bool> {
    if is_scalar(unsafe { ctor_get(meta_ctx, MCTX_ZETA_DELTA_SET) }) {
        return Ok(false);
    }
    inc(meta_ctx);
    let ids = rt.call(rt.host.fns.zeta_delta_fvars, &[meta_ctx as u64])? as O;
    let found = objs(ids).iter().any(|&x| unsafe { lean_rt::name::name_eq(Ref::from_raw(x), Ref::from_raw(id)) });
    dec(ids);
    Ok(found)
}

/// Lean's `addZetaDeltaFVarId` on the Meta state reference `ms_ref` (borrowed; `id` borrowed).
fn add_zeta_delta_fvar<C: Core>(rt: &mut Rt<H<C>>, ms_ref: O, id: O) -> R<()> {
    inc(id);
    let ids = lean_rt::prims::array::mk_array(&[id]);
    let st = unsafe { *cell_val(ms_ref) };
    inc(st);
    let f = rt.find_str("Leap.addZetaDeltaFVarIds").expect("Leap.addZetaDeltaFVarIds");
    let st2 = rt.call(f, &[st as u64, ids as u64])? as O;
    unsafe {
        dec(*cell_val(ms_ref));
        *cell_val(ms_ref) = st2;
    }
    Ok(())
}

/// Only definitions need the unfolding predicate; avoid building completed async tasks for the query.
fn get_unfoldable<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], no_exception: bool) -> R<u64> {
    let env = unsafe { ctor_get(*cell_val(a[4] as O), 0) };
    if let Some(constant) = super::env::lookup_constant(rt, env, a[0] as O)? {
        let info = constant.0;
        let kind = unsafe { tag(info) };
        if kind == 1 {
            inc(info);
            let args = [info as u64, a[1], a[2], a[3], a[4], a[5]];
            let allowed = rt.call_borrowing(rt.host.fns.can_unfold, &args)? as O;
            if unsafe { tag(allowed) } != 0 { dec(info); return Ok(allowed as u64); }
            let yes = unsafe { ctor_get(allowed, 0) } != bx(0);
            dec(allowed);
            if yes {
                let some = unsafe { alloc_ctor(1, 1, 0) };
                unsafe { ctor_set(some, 0, info); }
                return ok(some);
            }
            dec(info);
            return ok(bx(0));
        }
        if !no_exception || kind != 0 { return ok(bx(0)); }
        // The NoEx query records the axiom it would unfold (`recordUnfoldAxiom`).
        let r = lean_throw(rt, "Leap.recordUnfoldAxiomOf", &[a[0]], &a[1..5])? as O;
        if unsafe { tag(r) } != 0 { return Ok(r as u64); }
        dec(r);
        return ok(bx(0));
    } else if no_exception { return ok(bx(0)); }
    lean_throw(rt, "Leap.throwUnknownConst", &[a[0]], &a[3..5])
}

fn get_unfoldable_const_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { get_unfoldable(rt, a, false) }
fn get_unfoldable_const_no_ex_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { get_unfoldable(rt, a, true) }

pub(super) fn infer_type_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    // inferFVarType and inferMVarType return the actual declaration type. Its subterms may
    // be hash-consed in the caller's state (for example, in grind's E-graph).
    let e = a[0] as O;
    let term = unsafe { Ref::from_raw(e).cast::<lean::Expr>() };
    let ty = match term.view(rt)? {
        ExprView::Const(v) => {
            let name = v.decl_name(rt)?.raw();
            let env = unsafe { ctor_get(*cell_val(a[4] as O), 0) };
            if !super::env::has_current_type_binding(rt, env, name) {
                let levels = v.us(rt)?.raw();
                return infer_const_type_in(rt, &[name as u64, levels as u64, a[1], a[2], a[3], a[4], a[5]]);
            }
            None
        }
        ExprView::Fvar(v) => {
            let id = v.fvar_id(rt)?.raw();
            unsafe { local_decl(ctor_get(a[1] as O, MCTX_LCTX), id)?.map(|d| ctor_get(d, 3)) }
        }
        ExprView::Mvar(v) => {
            let id = v.mvar_id(rt)?;
            unsafe {
                let mctx = ctor_get(*cell_val(a[2] as O), 0);
                super::phm::id_value::<Any>(Ref::from_raw(ctor_get(mctx, state::mctx::DECLS)).cast(), id).map(|d| ctor_get(d.raw(), 2))
            }
        }
        _ => None,
    };
    if let Some(ty) = ty {
        inc(ty);
        return ok(ty);
    }
    let old = enter(rt, a[1] as O, a[2] as O, a[3] as O, a[4] as O)?;
    // A variable no context declares (grind's `introNext` takes the level of a type that mentions the hypothesis
    // it is about to add) is looked up only where its type is needed, as Lean's `inferType` does.
    let e = entered_try!(rt, a[2] as O, old, to_expr_here(rt, unsafe { Ref::from_raw(a[0] as O).cast() }));
    let r = rt.elab().m.infer(e);
    let r = match engine_err(rt, r) {
        Ok(r) => r,
        Err(e) => {
            leave(rt, a[2] as O, old, &[])?;
            return e;
        }
    };
    leave(rt, a[2] as O, old, &[r])?;
    ok(expr(&mut rt.host, r).into_raw())
}

fn infer_const_type_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let env = unsafe { ctor_get(*cell_val(a[5] as O), 0) };
    let found = super::env::find_const_val_in(rt, env, a[0] as O)?;
    if !is_scalar(found) {
        let cv = unsafe { ctor_get(found, 0) };
        let (mut ps, mut us) = (unsafe { ctor_get(cv, 1) }, a[1] as O);
        while !is_scalar(ps) && !is_scalar(us) {
            unsafe { ps = ctor_get(ps, 1); us = ctor_get(us, 1); }
        }
        if is_scalar(ps) && is_scalar(us) {
            let result = rt.call_borrowing(rt.host.fns.core_type_inst, &[cv as u64, a[1], a[5], a[6]]);
            dec(found);
            return result;
        }
        dec(found);
    }
    // `getConstVal` and `throwIncorrectNumberOfLevels`.
    let unknown = is_scalar(found);
    if unknown {
        return lean_throw(rt, "Leap.throwUnknownConst", &[a[0]], &a[4..6]);
    }
    lean_throw(rt, "Leap.throwIncorrectLevels", &[a[0], a[1]], &a[2..6])
}
pub(super) fn is_def_eq_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let old = enter(rt, a[2] as O, a[3] as O, a[4] as O, a[5] as O)?;
    let x = entered_try!(rt, a[3] as O, old, to_expr_here(rt, unsafe { Ref::from_raw(a[0] as O).cast() }));
    let y = entered_try!(rt, a[3] as O, old, to_expr_here(rt, unsafe { Ref::from_raw(a[1] as O).cast() }));
    // In the caller's environment: what its Lean code added (reducibility, instances, …) is in force.
    let env = unsafe { ctor_get(*cell_val(a[5] as O), 0) };
    let r = match traced_meta(rt, a[4] as O, |rt| super::overlay::with(rt, env, |rt| Ok(rt.elab().m.is_def_eq(x, y)))) {
        Ok(r) => r,
        Err(t) => {
            leave(rt, a[3] as O, old, &[])?;
            return Err(t);
        }
    };
    let r = match engine_err(rt, r) {
        Ok(r) => r,
        Err(e) => {
            leave(rt, a[3] as O, old, &[])?;
            return e;
        }
    };
    leave(rt, a[3] as O, old, &[])?;
    ok(bx(r as usize))
}
pub(super) fn is_level_def_eq_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let old = enter(rt, a[2] as O, a[3] as O, a[4] as O, a[5] as O)?;
    let x = entered_try!(rt, a[3] as O, old, to_level(&mut rt.host, unsafe { arg(a, 0) }));
    let y = entered_try!(rt, a[3] as O, old, to_level(&mut rt.host, unsafe { arg(a, 1) }));
    let r = rt.elab().m.is_level_def_eq(x, y);
    leave(rt, a[3] as O, old, &[])?;
    match r {
        Ok(equal) => ok(bx(equal as usize)),
        Err(e) => ex_error(rt, e),
    }
}
/// Direct Meta callbacks see their Core reader's trace options and append their events to its trace state.
fn traced_meta<C: Core, T>(rt: &mut Rt<H<C>>, core: O, action: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    let opts = rt.call_borrowing(rt.host.fns.core_options, &[core as u64])? as O;
    super::options::with_native(rt, opts, |rt| {
        let result = action(rt);
        emit_meta_traces(rt, core)?;
        result
    })?
}

/// The engine's Meta trace events so far, in the trace state of the caller with Core context `core` at its reference.
fn emit_meta_traces<C: Core>(rt: &mut Rt<H<C>>, core: O) -> R<()> {
    let events = rt.elab().m.take_meta_traces();
    if events.is_empty() {
        return Ok(());
    }
    let f = super::fun(rt, "Leap.coreReference");
    let reference = super::env::State(rt.call_borrowing(f, &[core as u64])? as O);
    let reference = super::syntax::of_lean(&mut rt.host, reference.ref_handle())?;
    super::traces::emit_meta(rt, &reference, events)?;
    Ok(())
}

/// `synthPending (mvarId)` and the Meta and Core contexts and state references (borrowed): Lean's `synthPendingImp`,
/// the engine's on the metavariable at the caller's `synthPendingDepth`, in the caller's environment.
pub(super) fn synth_pending_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let old = enter(rt, a[1] as O, a[2] as O, a[3] as O, a[4] as O)?;
    let Some(&m) = rt.host.hs.mvar_bindings().get(&lean_rt::name::NameKey(a[0] as O)) else {
        return trap(format!("synthPending of a metavariable the engine does not know: {}", lean_rt::name::name_string(a[0] as O)));
    };
    let depth = entered_try!(rt, a[2] as O, old, nat(unsafe { ctor_get(a[1] as O, MCTX_SYNTH_PENDING_DEPTH) }));
    let env = unsafe { ctor_get(*cell_val(a[4] as O), 0) };
    let r = entered_try!(rt, a[2] as O, old, traced_meta(rt, a[3] as O, |rt| {
        super::overlay::with(rt, env, |rt| Ok(rt.elab().m.synth_pending(m, depth)))
    }));
    let mv = rt.elab().m.st().mvar(m);
    let r = match engine_err(rt, r) {
        Ok(r) => r,
        Err(e) => {
            leave(rt, a[2] as O, old, &[])?;
            return e;
        }
    };
    leave(rt, a[2] as O, old, &[mv])?;
    ok(bx(r as usize))
}
// `synthInstance? (type) (maxResultSize?) (ctx) (sref) (cctx) (csref) (world)`, the contexts borrowed.
fn synth_instance_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let old = enter(rt, a[2] as O, a[3] as O, a[4] as O, a[5] as O)?;
    let ty = entered_try!(rt, a[3] as O, old, to_expr_here(rt, unsafe { Ref::from_raw(a[0] as O).cast() }));
    // `Meta.Context.localInstances`: the context's instances Lean leaves out (`withLCtx lctx rest`, as Qq's
    // `isRedundantLocalInst?` does) are not candidates.
    let lean_insts: Vec<u32> = unsafe {
        let arr = ctor_get(a[2] as O, MCTX_LOCAL_INSTANCES);
        let mut v = Vec::new();
        for i in 0..array_size(arr) {
            let fv = entered_try!(rt, a[3] as O, old, to_expr(&mut rt.host, Ref::from_raw(arr).array_get(i).field(1)));
            let st = rt.elab().m.st_ref();
            if let E::FVar(x) = st.get(fv) {
                v.push(st.fvar_root(x));
            }
        }
        v
    };
    let m = &mut rt.elab().m;
    let c = m.lctx();
    let left_out: Vec<u32> = m.ctx_insts(c).into_iter().filter(|&x| !lean_insts.contains(&m.st_ref().fvar_root(x))).collect();
    if !left_out.is_empty() {
        let c2 = m.ctx_erase(c, &left_out);
        m.set_lctx(c2);
    }
    // What Lean code brought into force in its environment (`classical`, `open … in`, its instances).
    let env = unsafe { ctor_get(*cell_val(a[5] as O), 0) };
    let r = traced_meta(rt, a[4] as O, |rt| {
        super::overlay::with(rt, env, |rt| {
            Ok(rt.elab().with_exporting(super::env::exporting(env), |elab| elab.m.synth_instance(ty)))
        })
    });
    rt.elab().m.set_lctx(c);
    let r = entered_try!(rt, a[3] as O, old, r);
    let r = match engine_err(rt, r) {
        Ok(r) => r,
        Err(e) => {
            leave(rt, a[3] as O, old, &[])?;
            return e;
        }
    };
    leave(rt, a[3] as O, old, r.as_slice())?;
    let v = match r {
        None => bx(0),
        Some(e) => unsafe {
            let s = alloc_ctor(1, 1, 0);
            ctor_set(s, 0, expr(&mut rt.host, e).into_raw());
            s
        },
    };
    ok(v)
}
/// `instantiateExprMVarsImp (mctx) (e)`: `(mctx, e')`.
pub(super) fn instantiate_mvars_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let m = a[0] as O;
    if (handles::expr_flags(rt, unsafe { arg(a, 1) })? >> 41) & 3 == 0 {
        return unchanged_instantiation(m, a[1] as O);
    }
    let mctx = unsafe { Ref::from_raw(m).cast() };
    let h = if rt.host.frozen_mctxs.is_frozen(m) {
        terms::instantiate_frozen_mvars(rt, mctx, unsafe { arg(a, 1).cast() })?.into_raw()
    } else {
        state::sync(rt, m)?;
        // Once Lean code assigned values of its own, a term Lean code made takes the assignments of Lean's context
        // first: a value Lean code assigned is that very term wherever it is substituted, as Lean's
        // `instantiateMVars` gives it (grind's pointer-keyed tables rely on it). What is left is the engine's to
        // instantiate when it knows the term, else Lean's context's (its delayed assignments over Lean code's own
        // variables).
        let mut term = unsafe { arg(a, 1) }.to_owned();
        let mut lean_first = None;
        if rt.host.hs.lean_assigned_values && !term.borrow().is_external() {
            // Lean's context's assignments alone, as a materialized context is read.
            let lean = terms::instantiate_frozen_mvars(rt, mctx, unsafe { term.borrow().cast() })?;
            if lean.borrow().raw() != term.borrow().raw() {
                lean_first = Some(terms::instantiate_mvars_in(rt, mctx, lean.borrow())?.into_raw());
            } else {
                term = lean.erase();
            }
        }
        match lean_first {
            Some(h) => h,
            None => match handles::known_expr(&mut rt.host, term.borrow())? {
                Some(e) => {
                    let r = rt.elab().m.instantiate_mvars(e);
                    expr(&mut rt.host, r).into_raw()
                }
                None => terms::instantiate_mvars_in(rt, mctx, unsafe { term.borrow().cast() })?.into_raw(),
            },
        }
    };
    inc(m);
    unsafe {
        let p = alloc_ctor(0, 2, 0);
        ctor_set(p, 0, m);
        ctor_set(p, 1, h);
        Ok(p as u64)
    }
}
/// Metavariable-free terms leave both the term and Lean's metavariable context unchanged.
fn unchanged_instantiation(mctx: O, term: O) -> R<u64> {
    inc(mctx); inc(term);
    unsafe {
        let pair = alloc_ctor(0, 2, 0);
        ctor_set(pair, 0, mctx); ctor_set(pair, 1, term);
        Ok(pair as u64)
    }
}

pub(super) fn instantiate_lmvars_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let m = a[0] as O;
    let l = a[1] as O;
    let data = if is_scalar(l) { 0 } else if unsafe { tag(l) } == EXTERNAL {
        handles::level_data(rt, unsafe { Ref::from_raw(l) })?
    } else { unsafe { *(ctor_scalar(l, ctor_num_objs(l), 0) as *const u64) } };
    if data & (1 << 32) == 0 { return unchanged_instantiation(m, l); }
    let h = if rt.host.frozen_mctxs.is_frozen(m) {
        terms::instantiate_frozen_level(rt, unsafe { Ref::from_raw(m).cast() }, unsafe { arg(a, 1).cast() })?.into_raw()
    } else {
        state::sync(rt, m)?;
        let l = to_level(&mut rt.host, unsafe { arg(a, 1) })?;
        let r = rt.elab().m.instantiate_level(l);
        level(&mut rt.host, r).into_raw()
    };
    inc(m);
    unsafe {
        let p = alloc_ctor(0, 2, 0);
        ctor_set(p, 0, m);
        ctor_set(p, 1, h);
        Ok(p as u64)
    }
}

// Term primitives (all arguments borrowed).

/// The scopes' option objects kept by `frame_options` at most.
const FRAME_OPTIONS_KEPT: usize = 64;

/// `Leap.keptFrameOptions (opts) (traces)` (`opts`, `traces` borrowed): `Leap.frameOptionsOf`, kept for
/// each options object while no trace class is enabled (the scopes' options objects are the host's, memoized).
fn frame_options_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (opts, traces) = (a[0] as O, a[1] as O);
    let keep = is_scalar(traces);
    if keep && let Some(&(_, v)) = rt.host.frame_options.iter().find(|&&(o, _)| o == opts) {
        inc(v);
        return Ok(v as u64);
    }
    let f = rt.find_str("Leap.frameOptionsOf").expect("Leap.frameOptionsOf");
    let args = [super::env::borrowed_argument(rt, f, 0, opts), super::env::borrowed_argument(rt, f, 1, traces)];
    let v = rt.call(f, &args)? as O;
    if keep {
        if rt.host.frame_options.len() == FRAME_OPTIONS_KEPT {
            for (o, v) in rt.host.frame_options.drain(..) { dec(o); dec(v); }
        }
        inc(opts);
        inc(v);
        rt.host.frame_options.push((opts, v));
    }
    Ok(v as u64)
}

/// `Leap.keptKeyedConfig (key)`: `Leap.keyedConfigOf`, kept for each key.
fn keyed_config_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let key = a[0];
    if let Some(&v) = rt.host.keyed_configs.get(&key) {
        inc(v);
        return Ok(v as u64);
    }
    let f = rt.find_str("Leap.keyedConfigOf").expect("Leap.keyedConfigOf");
    let v = rt.call(f, &[key])? as O;
    inc(v);
    rt.host.keyed_configs.insert(key, v);
    Ok(v as u64)
}

/// `Leap.initHeartbeats : BaseIO Nat`: the heartbeat count the running command's budget starts from.
fn init_heartbeats_in<C: Core>(rt: &mut Rt<H<C>>, _: &[u64]) -> R<u64> {
    Ok(lean_rt::prims::num::mk_nat_u64(rt.elab().m.hb_core_init()) as u64)
}
/// `Leap.suppressElabErrors : BaseIO Bool`: the running command's `suppressElabErrors`.
lean_rt::prim! {
    /// `Leap.suppressElabErrors : BaseIO Bool`.
    fn suppress_elab_errors[C: Core](rt: H<C>, _w: Erased) -> u8 {
        Ok(rt.elab().suppress_elab_errors as u8)
    }
}

/// The native elaborator's declaration name generator as Lean's `DeclNameGenerator` (`namePrefix`, `idx`,
/// `parentIdxs` innermost first).
pub(super) fn decl_ngen<C: Core>(h: &mut MetaHost<C>) -> O {
    let (base, idx, parents) = { let e = h.elab_held(); (e.aux_name_base, e.aux_name_idx, e.aux_name_parents.clone()) };
    let parents = parents.iter().fold(bx(0), |l, &i| unsafe {
        let c = alloc_ctor(1, 2, 0);
        ctor_set(c, 0, bx(i));
        ctor_set(c, 1, l);
        c
    });
    unsafe {
        let g = alloc_ctor(0, 3, 0);
        ctor_set(g, 0, super::syntax::lean_name(h, base));
        ctor_set(g, 1, bx(idx));
        ctor_set(g, 2, parents);
        g
    }
}
/// Make Lean's `DeclNameGenerator` `g` (borrowed) the native elaborator's.
pub(super) fn set_decl_ngen<C: Core>(h: &mut MetaHost<C>, g: O) -> R<()> {
    let base = super::syntax::native_name(h, unsafe { ctor_get(g, 0) });
    let idx: usize = nat(unsafe { ctor_get(g, 1) })?;
    let mut parents = Vec::new();
    let mut l = unsafe { ctor_get(g, 2) };
    while !is_scalar(l) {
        parents.push(nat(unsafe { ctor_get(l, 0) })?);
        l = unsafe { ctor_get(l, 1) };
    }
    parents.reverse();
    let e = h.elab_held();
    e.aux_name_base = base;
    e.aux_name_idx = idx;
    e.aux_name_parents = parents;
    Ok(())
}
/// The generator of the Core state `state` (an `ST.Ref`, borrowed) becomes the native elaborator's.
pub(super) fn decl_ngen_from_core<C: Core>(h: &mut MetaHost<C>, state: O) -> R<()> {
    set_decl_ngen(h, unsafe { ctor_get(*cell_val(state), 3) })
}
/// The native elaborator's generator becomes that of the Core state `state` (an `ST.Ref`, borrowed).
pub(super) fn decl_ngen_to_core<C: Core>(h: &mut MetaHost<C>, state: O) {
    let g = decl_ngen(h);
    set_core_decl_ngen(state, g);
}
/// Set the generator of the Core state `state` (an `ST.Ref`, borrowed) to `g` (consumed).
pub(super) fn set_core_decl_ngen(state: O, g: O) {
    set_decl_ngen_field(state, 3, g);
}

fn set_decl_ngen_field(state: O, field: usize, g: O) {
    unsafe {
        let mut st = *cell_val(state);
        if !is_exclusive(st) {
            let c = copy_ctor(st);
            dec(st);
            st = c;
        }
        dec(ctor_get(st, field));
        ctor_set(st, field, g);
        *cell_val(state) = st;
    }
}
// `auxDeclNGen : BaseIO DeclNameGenerator` (a `BaseIO` result is the value itself).
fn aux_decl_ngen_in<C: Core>(rt: &mut Rt<H<C>>, _: &[u64]) -> R<u64> {
    Ok(decl_ngen(&mut rt.host) as u64)
}
// `setAuxDeclNGen (g) : BaseIO Unit`.
fn set_aux_decl_ngen_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    set_decl_ngen(&mut rt.host, a[0] as O)?;
    Ok(bx(0) as u64)
}
pub(super) fn e_data_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    handles::expr_data(rt, unsafe { arg(a, 0) })
}
/// `mkAppN`: a left fold of Lean's application constructor over borrowed arguments.
fn mk_app_n_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let mut f = a[0] as O;
    unsafe {
        let args = a[1] as O;
        if array_size(args) == 0 { inc(f); return Ok(f as u64); }
        let mut data = handles::expr_data(rt, Ref::from_raw(f))?;
        inc(f);
        for i in 0..array_size(args) {
            let arg = array_get(args, i);
            let arg_data = match handles::expr_data(rt, Ref::from_raw(arg)) {
                Ok(data) => data,
                Err(e) => { dec(f); return Err(e); }
            };
            data = lean_rt::prog::expr_app_data(data, arg_data);
            inc(arg);
            let next = alloc_ctor(5, 2, 8);
            ctor_set(next, 0, f);
            ctor_set(next, 1, arg);
            *(ctor_scalar(next, 2, 0) as *mut u64) = data;
            f = next;
        }
    }
    Ok(f as u64)
}

pub(super) const MAX_BVAR_RANGE: u32 = (1 << 20) - 1;

/// `lean_expr_mk_data (hash) (looseBVarRange) (approxDepth) (hasFVar hasExprMVar hasLevelMVar hasLevelParam)`.
pub(super) fn mk_data_in<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let range = a[1] as O;
    if !is_scalar(range) || unbx(range) > MAX_BVAR_RANGE as usize {
        return trap("too many bound variables");
    }
    let depth = a[2].min(255);
    Ok((a[0] as u32 as u64) + (depth << 32) + (a[3] << 40) + (a[4] << 41) + (a[5] << 42) + (a[6] << 43) + ((unbx(range) as u64) << 44))
}
pub(super) fn mk_app_data_in<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    Ok(lean_rt::prog::expr_app_data(a[0], a[1]))
}
/// `lean_level_mk_data (hash) (depth) (hasMVar) (hasParam)`.
pub(super) fn level_mk_data_in<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let depth = a[1] as O;
    if !is_scalar(depth) || unbx(depth) >= (1 << 24) {
        return trap("universe level depth is too big");
    }
    Ok((a[0] as u32 as u64) + ((a[2] & 1) << 32) + ((a[3] & 1) << 33) + ((unbx(depth) as u64) << 40))
}
pub(super) fn objs(arr: O) -> Vec<O> {
    (0..unsafe { array_size(arr) }).map(|i| unsafe { array_get(arr, i) }).collect()
}
fn nat<T: TryFrom<u64>>(o: O) -> R<T> {
    super::nat(o, "index out of range")
}
/// The store terms of `os`, when the engine has a variable for each they mention (`known_expr`).
fn known_terms<C: Core>(rt: &mut Rt<H<C>>, os: &[O]) -> R<Option<Vec<Expr>>> {
    let mut v = Vec::with_capacity(os.len());
    for &o in os {
        match handles::known_expr(&mut rt.host, unsafe { Ref::from_raw(o) })? {
            Some(e) => v.push(e),
            None => return Ok(None),
        }
    }
    Ok(Some(v))
}
/// `instantiate` and its variants: bound variable `i` (past `s`) becomes `subst[i]`, or `subst[n - 1 - i]`
/// when `rev`.
fn inst_go<C: Core>(rt: &mut Rt<H<C>>, e: O, subst: &[O], rev: bool) -> R<u64> {
    if subst.is_empty() || handles::expr_range(rt, unsafe { Ref::from_raw(e) })? == 0 {
        inc(e);
        return Ok(e as u64);
    }
    if let Some(native) = handles::known_expr(&mut rt.host, unsafe { Ref::from_raw(e) })?
        && let Some(mut values) = known_terms(rt, subst)?
    {
        if !rev { values.reverse(); }
        let r = rt.elab().m.st().instantiate_rev(native, &values);
        return Ok(expr(&mut rt.host, r).into_raw() as u64);
    }
    let subst: Vec<Ref<lean_rt::views::Expr>> = subst.iter().map(|&x| unsafe { Ref::from_raw(x).cast() }).collect();
    Ok(terms::instantiate(rt, unsafe { Ref::from_raw(e).cast() }, 0, &subst, rev)?.into_raw() as u64)
}
pub(super) fn instantiate_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let s = unsafe { std::slice::from_raw_parts(array_data(a[1] as O), array_size(a[1] as O)) };
    inst_go(rt, a[0] as O, s, false)
}
pub(super) fn instantiate1_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    inst_go(rt, a[0] as O, &[a[1] as O], false)
}
pub(super) fn instantiate_rev_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let s = unsafe { std::slice::from_raw_parts(array_data(a[1] as O), array_size(a[1] as O)) };
    inst_go(rt, a[0] as O, s, true)
}
pub(super) fn instantiate_range_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (b, en): (usize, usize) = (nat(a[1] as O)?, nat(a[2] as O)?);
    let s = unsafe { std::slice::from_raw_parts(array_data(a[3] as O), array_size(a[3] as O)) };
    if b > en || en > s.len() {
        return trap("instantiateRange: invalid range");
    }
    inst_go(rt, a[0] as O, &s[b..en], false)
}
pub(super) fn instantiate_rev_range_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (b, en): (usize, usize) = (nat(a[1] as O)?, nat(a[2] as O)?);
    let s = unsafe { std::slice::from_raw_parts(array_data(a[3] as O), array_size(a[3] as O)) };
    if b > en || en > s.len() {
        return trap("instantiateRevRange: invalid range");
    }
    inst_go(rt, a[0] as O, &s[b..en], true)
}
/// `abstract`: free variables (or metavariables) `xs` to bound variables, `xs[n - 1]` the innermost.
fn abstract_go<C: Core>(rt: &mut Rt<H<C>>, e: O, xs: &[O]) -> R<u64> {
    let mut all = vec![e];
    all.extend_from_slice(xs);
    if let Some(v) = known_terms(rt, &all)? {
        let ids: Option<Vec<u32>> = v[1..]
            .iter()
            .map(|&x| match rt.elab().m.st_ref().get(x) {
                E::FVar(i) => Some(i),
                _ => None,
            })
            .collect();
        if let Some(ids) = ids {
            let r = rt.elab().m.st().abstract_fvars(v[0], &ids);
            return Ok(expr(&mut rt.host, r).into_raw() as u64);
        }
    }
    // Lean code's own variables, or metavariables abstracted (`abstractM`).
    let xs: Vec<Ref<lean_rt::views::Expr>> = xs.iter().map(|&x| unsafe { Ref::from_raw(x).cast() }).collect();
    Ok(terms::abstract_(rt, unsafe { Ref::from_raw(e).cast() }, &xs)?.into_raw() as u64)
}
pub(super) fn abstract_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let xs = objs(a[1] as O);
    abstract_go(rt, a[0] as O, &xs)
}
pub(super) fn abstract_range_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let xs = objs(a[2] as O);
    let n = if is_scalar(a[1] as O) { unbx(a[1] as O).min(xs.len()) } else { xs.len() };
    abstract_go(rt, a[0] as O, &xs[..n])
}
pub(super) fn lift_loose_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let e = unsafe { arg(a, 0) };
    let (s, d): (Ref<Nat>, Ref<Nat>) = unsafe { (arg(a, 1).cast(), arg(a, 2).cast()) };
    let Some(d) = d.small() else { return Ok(e.to_owned().into_raw() as u64) };
    let Some(s) = s.to_machine::<u32>().filter(|_| d != 0) else {
        return Ok(e.to_owned().into_raw() as u64);
    };
    let range = handles::expr_range(rt, e)?;
    if s >= range { return Ok(e.to_owned().into_raw() as u64); }
    let d: u32 = u32::try_from(d).ok().filter(|&d| d <= MAX_BVAR_RANGE.saturating_sub(range))
        .ok_or_else(|| Trap("too many bound variables".into()))?;
    match handles::known_expr(&mut rt.host, e)? {
        Some(e) => {
            let r = rt.elab().m.st().lift_loose(e, s, d);
            Ok(expr(&mut rt.host, r).into_raw() as u64)
        }
        None => Ok(terms::lift(rt, unsafe { e.cast() }, s, d)?.into_raw() as u64),
    }
}
pub(super) fn lower_loose_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let e = unsafe { arg(a, 0) };
    let (s, d): (Ref<Nat>, Ref<Nat>) = unsafe { (arg(a, 1).cast(), arg(a, 2).cast()) };
    let Some(s) = s.to_machine::<u32>() else { return Ok(e.to_owned().into_raw() as u64) };
    let Some(d) = d.to_machine::<u32>().filter(|&d| d != 0 && d <= s) else { return Ok(e.to_owned().into_raw() as u64) };
    if s >= handles::expr_range(rt, e)? { return Ok(e.to_owned().into_raw() as u64); }
    match handles::known_expr(&mut rt.host, e)? {
        Some(e) => {
            let r = rt.elab().m.st().lower_loose(e, s, d);
            Ok(expr(&mut rt.host, r).into_raw() as u64)
        }
        None => Ok(terms::lower(rt, unsafe { e.cast() }, s, d)?.into_raw() as u64),
    }
}
pub(super) fn has_loose_bvar_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let index: Ref<Nat> = unsafe { arg(a, 1).cast() };
    let Some(i) = index.to_machine::<u32>() else { return Ok(0) };
    let e = unsafe { arg(a, 0) };
    if i >= handles::expr_range(rt, e)? { return Ok(0); }
    match handles::known_expr(&mut rt.host, e)? {
        Some(e) => Ok(rt.elab().m.st_ref().has_loose_bvar(e, i) as u64),
        None => Ok(terms::has_loose_bvar(rt, unsafe { e.cast() }, i)? as u64),
    }
}
pub(super) fn eq_go<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], binders: bool) -> R<u64> {
    Ok(terms::expr_eq(rt, unsafe { arg(a, 0).cast() }, unsafe { arg(a, 1).cast() }, binders)? as u64)
}
pub(super) fn eqv_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    eq_go(rt, a, false)
}
pub(super) fn equal_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    eq_go(rt, a, true)
}
pub(super) fn expr_lt_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    Ok(terms::lt(rt, unsafe { arg(a, 0).cast() }, unsafe { arg(a, 1).cast() }, false)? as u64)
}
pub(super) fn expr_quick_lt_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    Ok(terms::lt(rt, unsafe { arg(a, 0).cast() }, unsafe { arg(a, 1).cast() }, true)? as u64)
}
pub(super) fn level_beq_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    Ok(terms::level_eq(rt, unsafe { arg(a, 0).cast() }, unsafe { arg(a, 1).cast() })? as u64)
}
/// `replaceImpl (f? : Expr → Option Expr) (e)`: replace subterms where `f?` gives a replacement, top-down.
pub(super) fn replace_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let f = a[0] as O;
    // On store terms while the replacements are terms the engine knows; on Lean objects otherwise.
    if let Some(e) = handles::known_expr(&mut rt.host, unsafe { arg(a, 1) })? {
        let mut memo = rustc_hash::FxHashMap::default();
        if let Some(r) = replace_go(rt, f, e, &mut memo)? {
            // Nothing replaced: the term itself, as Lean's `replace` gives it back (`update*` keeps what did not
            // change), which `ptrEq` tells apart from a copy.
            if r == e {
                let input = a[1] as O;
                inc(input);
                return Ok(input as u64);
            }
            return Ok(expr(&mut rt.host, r).into_raw() as u64);
        }
    }
    Ok(terms::replace_with(rt, unsafe { arg(a, 1).cast() }, unsafe { arg(a, 0).cast() })?.into_raw() as u64)
}
/// `None` when a replacement mentions variables the engine does not know yet.
fn replace_go<C: Core>(rt: &mut Rt<H<C>>, f: O, e: Expr, memo: &mut rustc_hash::FxHashMap<Expr, Expr>) -> R<Option<Expr>> {
    if let Some(&r) = memo.get(&e) {
        return Ok(Some(r));
    }
    let h = expr(&mut rt.host, e).into_raw();
    inc(f);
    let r = rt.apply(f, &[h])?;
    let out = if !is_scalar(r) {
        let v = handles::known_expr(&mut rt.host, unsafe { Ref::from_raw(r) }.field(0))?;
        dec(r);
        match v {
            Some(v) => v,
            None => return Ok(None),
        }
    } else {
        let n = rt.elab().m.st_ref().get(e);
        match n {
            E::App(g, x) => {
                let Some(g) = replace_go(rt, f, g, memo)? else { return Ok(None) };
                let Some(x) = replace_go(rt, f, x, memo)? else { return Ok(None) };
                rt.elab().m.st().app(g, x)
            }
            E::Lam(n, bi, t, b) | E::Pi(n, bi, t, b) => {
                let Some(t) = replace_go(rt, f, t, memo)? else { return Ok(None) };
                let Some(b) = replace_go(rt, f, b, memo)? else { return Ok(None) };
                if matches!(rt.elab().m.st_ref().get(e), E::Lam(..)) { rt.elab().m.st().lam(n, bi, t, b) } else { rt.elab().m.st().pi(n, bi, t, b) }
            }
            E::Let(n, t, v, b, nd) => {
                let Some(t) = replace_go(rt, f, t, memo)? else { return Ok(None) };
                let Some(v) = replace_go(rt, f, v, memo)? else { return Ok(None) };
                let Some(b) = replace_go(rt, f, b, memo)? else { return Ok(None) };
                rt.elab().m.st().mk(E::Let(n, t, v, b, nd))
            }
            E::Proj(s, i, y) => {
                let Some(y) = replace_go(rt, f, y, memo)? else { return Ok(None) };
                rt.elab().m.st().mk(E::Proj(s, i, y))
            }
            E::MData(kv, y) => {
                let Some(y) = replace_go(rt, f, y, memo)? else { return Ok(None) };
                rt.elab().m.st().mdata(kv, y)
            }
            _ => e,
        }
    };
    memo.insert(e, out);
    Ok(Some(out))
}
/// `findImpl? (p : Expr → Bool) (e)`: the first subterm satisfying `p`, pre-order.
pub(super) fn find_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let p = a[0] as O;
    // Lean-owned expressions are searched in place; only external views use the native store.
    if unsafe { tag(a[1] as O) } != EXTERNAL {
        return Ok(terms::find(rt, unsafe { arg(a, 1).cast() }, unsafe { arg(a, 0).cast() }, false)?.into_raw() as u64);
    }
    let e = to_expr(&mut rt.host, unsafe { arg(a, 1) })?;
    let mut seen = rustc_hash::FxHashSet::default();
    let mut todo = vec![e];
    while let Some(x) = todo.pop() {
        if !seen.insert(x) {
            continue;
        }
        let h = expr(&mut rt.host, x).into_raw();
        inc(p);
        inc(h);
        if rt.apply(p, &[h])? as usize == bx(1) as usize {
            unsafe {
                let s = alloc_ctor(1, 1, 0);
                ctor_set(s, 0, h);
                return Ok(s as u64);
            }
        }
        dec(h);
        match rt.elab().m.st_ref().get(x) {
            E::App(g, y) => todo.extend([y, g]),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([b, t]),
            E::Let(_, t, v, b, _) => todo.extend([b, v, t]),
            E::Proj(_, _, y) | E::MData(_, y) => todo.push(y),
            _ => {}
        }
    }
    Ok(bx(0) as u64)
}

/// `findExtImpl? (p : Expr → FindStep) (e)`: the first subterm `p` finds (`found`), pre-order, not entering
/// subterms where `p` says `done`.
pub(super) fn find_ext_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let p = a[0] as O;
    // Lean-owned expressions are searched in place; only external views use the native store.
    if unsafe { tag(a[1] as O) } != EXTERNAL {
        return Ok(terms::find(rt, unsafe { arg(a, 1).cast() }, unsafe { arg(a, 0).cast() }, true)?.into_raw() as u64);
    }
    let e = to_expr(&mut rt.host, unsafe { arg(a, 1) })?;
    let mut seen = rustc_hash::FxHashSet::default();
    let mut todo = vec![e];
    while let Some(x) = todo.pop() {
        if !seen.insert(x) {
            continue;
        }
        let h = expr(&mut rt.host, x).into_raw();
        inc(p);
        inc(h);
        // `FindStep.found` (0), `visit` (1), `done` (2).
        match unbx(rt.apply(p, &[h])?) {
            0 => unsafe {
                let s = alloc_ctor(1, 1, 0);
                ctor_set(s, 0, h);
                return Ok(s as u64);
            },
            2 => { dec(h); continue; },
            _ => {}
        }
        dec(h);
        match rt.elab().m.st_ref().get(x) {
            E::App(mut g, y) => {
                todo.push(y);
                while let E::App(f, a) = rt.elab().m.st_ref().get(g) {
                    todo.push(a);
                    g = f;
                }
                todo.push(g);
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([b, t]),
            E::Let(_, t, v, b, _) => todo.extend([b, v, t]),
            E::Proj(_, _, y) | E::MData(_, y) => todo.push(y),
            _ => {}
        }
    }
    Ok(bx(0) as u64)
}

/// `evalTactic (stx)` with the tactic, term, meta and core contexts and state references (all borrowed but
/// `stx`): the elaborator's tactic, on the goals of `Tactic.State`.
fn eval_tactic_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (ts_ref, meta_ctx, ms_ref) = (a[2] as O, a[5] as O, a[6] as O);
    let old = enter_elaborator(rt, meta_ctx, ms_ref, a[7] as O, a[8] as O)?;
    let stx = entered_try!(rt, ms_ref, old, super::syntax::of_lean(&mut rt.host, unsafe { Ref::from_raw(a[0] as O) }));
    // `Tactic.State` has one field, so its reference holds the goal list itself.
    let mut goals = entered_try!(rt, ms_ref, old, super::goals_of(&mut rt.host, unsafe { *cell_val(ts_ref) }));
    let trees0 = info_mark(rt);
    let realized0 = realization_marks(rt);
    // `evalTactic`'s `withRef` falls back to the caller's reference when the tactic has no position.
    let outer_ref = if stx.head_pos().is_none() {
        let core_ref = super::fun(rt, "Leap.coreReference");
        let reference = entered_try!(rt, ms_ref, old, rt.call_borrowing(core_ref, &[a[7]]));
        let reference = super::env::State(reference as O);
        let reference = entered_try!(rt, ms_ref, old, super::syntax::of_lean(&mut rt.host, reference.ref_handle()));
        Some(std::mem::replace(&mut rt.elab().reference, reference))
    } else { None };
    let recover = unsafe { *ctor_scalar(a[1] as O, 1, 0) != 0 };
    let outer_recover = std::mem::replace(&mut rt.elab().tactic_recover, recover);
    let r = super::term_reader::with_caller(rt, unsafe { Ref::from_raw(a[3] as O).cast() }, unsafe { Ref::from_raw(a[7] as O).cast() }, |rt| with_error_recovery(rt, a[3] as O, |rt|
        super::options::with_core(rt, a[7] as O, a[8] as O, |e| {
            let lctx = e.m.lctx();
            e.with_tactic_context(lctx, |e| e.eval_tactic(&stx, &mut goals))
        }))).and_then(|r| r);
    if let Some(reference) = outer_ref { rt.elab().reference = reference; }
    let r = r.and_then(|r| commit_command_aux(rt, a[7] as O, a[8] as O).map(|c| r.and_then(|x| c.map(|()| x))));
    rt.elab().tactic_recover = outer_recover;
    let r = entered_try!(rt, ms_ref, old, r);
    if rt.trace_frames
        && let Err(e) = &r
    {
        eprintln!("[meta] evalTactic `{}` failed: {e:?}", rt.elab().text(&stx).chars().take(200).collect::<String>());
    }
    let roots: Vec<Expr> = goals.iter().map(|&g| rt.elab().m.st().mvar(g)).collect();
    leave(rt, ms_ref, old, &roots)?;
    hand_realizations(rt, realized0, a[8] as O);
    hand_info_trees(rt, trees0, a[8] as O, ms_ref)?;
    let gl = super::lean_goals(&mut rt.host, &goals);
    unsafe {
        dec(*cell_val(ts_ref));
        *cell_val(ts_ref) = gl;
    }
    match r {
        Ok(()) => ok(bx(0)),
        Err(e) => ex_error(rt, e),
    }
}

/// The native elaborator's metavariable error registrations made since `mark`, into the Lean caller's term state (the
/// reference `term_ref`), where Lean's `logUnassignedUsingErrorInfos` reads them.
fn hand_mvar_errors<C: Core>(rt: &mut Rt<H<C>>, mark: &crate::elab::mvar_errors::MVarErrorsMark, term_ref: O) -> R<()> {
    use crate::elab::mvar_errors::ExportedKind;
    let (infos, names) = rt.elab().mvar_errors.since(mark);
    // Only metavariables the caller's context still declares: a backtracking point can drop one after its registration.
    let declared = |rt: &mut Rt<H<C>>, id: u32| rt.elab().m.mdecl(id).declared();
    let infos: Vec<_> = infos.into_iter().filter(|(id, _, _)| declared(rt, *id)).collect();
    let names: Vec<_> = names.into_iter().filter(|(id, _)| declared(rt, *id)).collect();
    if infos.is_empty() && names.is_empty() {
        return Ok(());
    }
    let mvar = |rt: &mut Rt<H<C>>, id: u32| { let e = rt.elab().m.st().mvar(id); expr(&mut rt.host, e) };
    let mut objs = Vec::with_capacity(infos.len());
    for (id, reference, kind) in infos {
        let m = mvar(rt, id);
        let r = unsafe { Obj::from_raw(super::syntax::to_lean(&mut rt.host, &reference)) };
        let info = match kind {
            ExportedKind::Hole => call_fn(rt, "Leap.mvarErrorHole", vec![m, r])?,
            ExportedKind::ImplicitArg(ctx, app) => {
                let lctx = super::state::lean_lctx(rt, ctx)?;
                let app = expr(&mut rt.host, app);
                call_fn(rt, "Leap.mvarErrorImplicitArg", vec![m, r, lctx, app])?
            }
            ExportedKind::Custom(data) => {
                let msg = native_msg(rt, &data)?;
                call_fn(rt, "Leap.mvarErrorCustom", vec![m, r, msg])?
            }
        };
        objs.push(info);
    }
    let mut pairs = Vec::with_capacity(names.len());
    for (id, n) in names {
        let m = mvar(rt, id);
        let n = unsafe { Ref::from_raw(super::syntax::lean_name(&mut rt.host, n)) }.to_owned();
        pairs.push(Obj::ctor(0, [m, n], 0));
    }
    let state = unsafe { *cell_val(term_ref) };
    let next = call_fn(rt, "Leap.addMVarErrorInfos", vec![unsafe { Obj::from_raw(state) }, Obj::array(objs.into_iter()), Obj::array(pairs.into_iter())])?;
    unsafe { *cell_val(term_ref) = next.into_raw() };
    Ok(())
}

/// Call the Lean function `name` with the owned arguments `args`.
fn call_fn<C: Core>(rt: &mut Rt<H<C>>, name: &str, args: Vec<Obj>) -> R<Obj> {
    let f = super::fun(rt, name);
    let raw: Vec<u64> = args.into_iter().map(|a| a.into_raw() as u64).collect();
    owned(rt.call(f, &raw))
}

/// Where the native elaborator's realizations stood when a Lean caller's term elaboration began: its constants and
/// the memoized realizations it replayed.
fn realization_marks<C: Core>(rt: &mut Rt<H<C>>) -> (usize, usize) {
    let e = rt.elab();
    (e.effects.consts.len(), e.replayed.len())
}

/// The constants the native elaborator realized since `marks` (a reserved name it resolved, say) and the memoized
/// realizations it replayed, in the Lean caller's environment (its `Core.State` in `core_ref`), as Lean's
/// `realizeConst` adds them there.
fn hand_realizations<C: Core>(rt: &mut Rt<H<C>>, (consts, replayed): (usize, usize), core_ref: O) {
    let e = rt.elab();
    let added: Vec<crate::name::Name> = e.effects.consts[consts.min(e.effects.consts.len())..].iter().map(|c| c.name).collect();
    let replays: Vec<crate::name::Name> = { let at = replayed.min(e.replayed.len()); e.replayed.drain(at..).collect() };
    super::env::added_constants(rt, &added, core_ref);
    super::env::replayed_constants(rt, &replays, core_ref);
}

/// Where the native elaborator's info state stood when a Lean caller's elaboration began: its trees, and the holes it
/// had filled (`InfoState.assignment`).
struct InfoMark {
    trees: usize,
    assignment: crate::elab::info_tree::InfoAssignment,
}

fn info_mark<C: Core>(rt: &mut Rt<H<C>>) -> InfoMark {
    let info = &rt.elab().info;
    InfoMark { trees: info.trees.len(), assignment: info.assignment.clone() }
}

/// The trees the native elaborator recorded since `mark`, and the holes tactic blocks it ran filled since, in the Lean
/// caller's info state (its `Core.State` in `core_ref`): a tactic block the caller's synthesis runs fills the hole the
/// term's tree left for it, which the caller's tree has. A tactic block runs once; a postponed term's hole stays the
/// native elaborator's, which may elaborate it again (`withInfoHole` fills a hole at each attempt), its last attempt
/// the one its conversion takes.
fn hand_info_trees<C: Core>(rt: &mut Rt<H<C>>, mark: InfoMark, core_ref: O, ms_ref: O) -> R<()> {
    let trees = rt.elab().info.trees.split_off(mark.trees);
    let filled: Vec<(u32, std::rc::Rc<crate::elab::info_tree::Tree>)> = rt.elab().info.assignment.iter()
        .filter(|&(m, t)| t.is_tactic_block() && mark.assignment.get(m).is_none_or(|old| !std::rc::Rc::ptr_eq(old, t)))
        .map(|(&m, t)| (m, t.clone()))
        .collect();
    let mctx = unsafe { ctor_get(*cell_val(ms_ref), 0) };
    super::info::push_core_trees(rt, core_ref, mctx, &trees, &filled)
}


/// Build the throwing MetaM operation in the context in which the diagnostic arises.
pub(super) fn throw_action<C: Core>(rt: &mut Rt<H<C>>, text: &str, msg: &crate::meta::Msg) -> R<super::env::State> {
    use super::env::State;
    use crate::meta::Msg;
    let lean = match msg {
        Msg::Text => "Leap.throwText",
        Msg::Instance { kind, .. } => kind.function(),
        Msg::PatternCount { .. } => "Leap.throwMatchPatternCount",
        Msg::DeprecatedArg { .. } => "Leap.throwDeprecatedArg",
        Msg::InvalidNamedArg { .. } => "Leap.throwInvalidNamedArg",
        Msg::PatternNamedArgs { .. } => "Leap.throwInvalidPatternNamedArgs",
        Msg::ResolveLVal { .. } => "Leap.throwResolveLVal",
        Msg::Throw { lean, .. } => lean.name(),
        Msg::Data { .. } => "Leap.throwData",
    };
    let mut args: Vec<State> = match msg {
        Msg::Text => vec![State(mk_string(text))],
        Msg::Instance { args, note, .. } => {
            let mut args: Vec<State> = args.iter().map(|&e| State(expr(&mut rt.host, e).into_raw())).collect();
            let extra = match note {
                None => bx(0),
                Some(crate::meta::InstanceNote::Text(s)) => {
                    let f = super::fun(rt, "Leap.instanceNoteOfString");
                    super::env::some(rt.call(f, &[mk_string(s) as u64])? as O)
                }
                Some(crate::meta::InstanceNote::Lean(m)) => super::env::some(m.clone().into_raw()),
                Some(crate::meta::InstanceNote::Numeral(v, ty)) => {
                    let f = super::fun(rt, "Leap.numeralInstanceNote");
                    let ty = expr(&mut rt.host, *ty).into_raw();
                    super::env::some(rt.call(f, &[mk_string(v) as u64, ty as u64])? as O)
                }
            };
            args.push(State(extra));
            args
        }
        Msg::PatternCount { expected, patterns } => {
            let pats = patterns.iter().map(|p| super::syntax::to_lean(&mut rt.host, p)).collect::<Vec<_>>();
            vec![State(bx(*expected)), State(lean_rt::prims::array::mk_array(&pats))]
        }
        Msg::DeprecatedArg { reference, decl, old, rename } => vec![
            State(super::syntax::to_lean(&mut rt.host, reference)),
            State(super::syntax::lean_name(&mut rt.host, *decl)),
            State(super::syntax::lean_name(&mut rt.host, *old)),
            State(bx(usize::from(*rename))),
        ],
        Msg::InvalidNamedArg { reference, name, function, valid } => {
            let valid: Vec<_> = valid.iter().map(|&n| super::syntax::lean_name(&mut rt.host, n)).collect();
            vec![
                State(super::syntax::to_lean(&mut rt.host, reference)),
                State(super::syntax::lean_name(&mut rt.host, *name)),
                State(super::syntax::lean_name(&mut rt.host, *function)),
                State(lean_rt::prims::array::mk_array(&valid)),
            ]
        }
        Msg::PatternNamedArgs { fun_id, refs, names, params, used } => {
            let refs: Vec<_> = refs.iter().map(|r| super::syntax::to_lean(&mut rt.host, r)).collect();
            let mut names_of = |ns: &[crate::name::Name]| {
                let ns: Vec<_> = ns.iter().map(|&n| super::syntax::lean_name(&mut rt.host, n)).collect();
                State(lean_rt::prims::array::mk_array(&ns))
            };
            let (names, params, used) = (names_of(names), names_of(params), names_of(used));
            vec![State(super::syntax::to_lean(&mut rt.host, fun_id)), State(lean_rt::prims::array::mk_array(&refs)), names, params, used]
        }
        Msg::ResolveLVal { args, field_ref, full_ref } => {
            let field_ref = State(super::syntax::to_lean(&mut rt.host, field_ref));
            let full_ref = State(super::syntax::to_lean(&mut rt.host, full_ref));
            [field_ref, full_ref].into_iter()
                .chain(args.iter().map(|&e| State(expr(&mut rt.host, e).into_raw())))
                .collect()
        }
        Msg::Throw { lean: crate::meta::LeanThrow::RflUnsolved { heq }, args } => {
            let (goal, rest) = args.split_first().expect("rfl goal");
            let rest = Obj::array(rest.iter().map(|&e| expr(&mut rt.host, e)));
            vec![State(bx(usize::from(*heq))), State(expr(&mut rt.host, *goal).into_raw()), State(rest.into_raw())]
        }
        Msg::Throw { lean, args } => {
            let mut fixed: Vec<_> = lean.name_args().into_iter().map(|n| State(super::syntax::lean_name(&mut rt.host, n))).collect();
            if let crate::meta::LeanThrow::ApplyUnification { subject, conclusion } = lean {
                fixed.push(State(bx(*subject as usize)));
                fixed.push(State(bx(usize::from(*conclusion))));
            } else if let crate::meta::LeanThrow::ApplyArity(n) | crate::meta::LeanThrow::ApplyNMismatch(n) = lean {
                fixed.push(State(bx(*n)));
            } else if let crate::meta::LeanThrow::CalcEndpoint { right } = lean {
                fixed.push(State(bx(usize::from(*right))));
            } else if let crate::meta::LeanThrow::LValUnusableParameter { allow_named, coerced, .. } = lean {
                fixed.push(State(bx(usize::from(*allow_named))));
                fixed.push(State(bx(usize::from(*coerced))));
            } else if let crate::meta::LeanThrow::LValNoParameter { coerced, .. } = lean {
                fixed.push(State(bx(usize::from(*coerced))));
            }
            if let crate::meta::LeanThrow::RewriteEquations(decl, hint) = lean {
                fixed.push(State(super::syntax::lean_name(&mut rt.host, *decl)));
                fixed.push(State(bx(usize::from(*hint))));
            }
            fixed.extend(args.iter().map(|&x| State(expr(&mut rt.host, x).into_raw())));
            fixed
        }
        Msg::Data { data, .. } => vec![State(native_msg(rt, data)?.into_raw())],
    };
    meta_action(rt, lean, &mut args)
}

/// The structure of `msg` as Lean code observes it: a deferred context-free throw made now, at its reference.
pub(super) fn observed_structure<C: Core>(rt: &mut Rt<H<C>>, msg: &crate::meta::ErrMsg) -> R<Option<super::StructuredMessage>> {
    if let Some(data) = msg.structure() {
        return Ok(Some(data.clone()));
    }
    let Some(deferred) = msg.deferred() else { return Ok(None) };
    let reference = msg.reference().cloned().unwrap_or_else(|| rt.elab().get_ref().clone());
    super::StructuredMessage::capture(rt, reference, super::messages::NativeAction::Throw(deferred.clone())).map(Some)
}

pub(super) fn ambiguity_action<C: Core>(rt: &mut Rt<H<C>>, messages: &[crate::meta::ErrMsg]) -> R<super::env::State> {
    use super::env::State;
    let mut data = Vec::with_capacity(messages.len());
    for msg in messages {
        let message = observed_structure(rt, msg)?.ok_or_else(|| lean_rt::interp::Trap(super::messages::error_text(rt, msg).to_owned()))?;
        data.push(message.data(rt)?);
    }
    let data = data.into_iter().map(State::into_object).collect::<Vec<_>>();
    let mut args = vec![State(lean_rt::prims::array::mk_array(&data))];
    meta_action(rt, "Leap.throwAppAmbiguity", &mut args)
}

pub(super) fn wrap_diagnostic<C: Core>(rt: &mut Rt<H<C>>, msg: &crate::meta::ErrMsg, function: &'static str,
    roots: &[Expr],
) -> R<super::messages::Action> {
    use super::{env::State, messages::Action};
    if let Some(cause) = observed_structure(rt, msg)? {
        let reference = rt.elab().get_ref().clone();
        cause.bind(rt, &reference)?;
        let arguments = roots.iter().map(|&e| State(expr(&mut rt.host, e).into_raw())).collect();
        return Ok(Action::Rewrite { cause: cause.clone(), function, arguments });
    }
    let text = super::messages::error_text(rt, msg);
    let mut args = vec![throw_action(rt, text, &crate::meta::Msg::Text)?];
    args.extend(roots.iter().map(|&e| State(expr(&mut rt.host, e).into_raw())));
    meta_action(rt, function, &mut args).map(Action::Throw)
}

pub(super) fn hint_action<C: Core>(rt: &mut Rt<H<C>>, message: &crate::meta::ErrMsg, hint: &crate::meta::DiagnosticHint) -> R<super::env::State> {
    use super::env::State;
    use crate::meta::SuggestionReplacement;
    let k = match observed_structure(rt, message)? {
        Some(data) => {
            let data = data.data(rt)?;
            meta_action(rt, "Leap.raiseDiagnostic", &mut vec![data])?
        }
        None => {
            let text = super::messages::error_text(rt, message);
            throw_action(rt, text, &crate::meta::Msg::Text)?
        }
    };
    let f = super::fun(rt, "Leap.nativeHintSuggestion");
    let mut suggestions = Vec::with_capacity(hint.suggestions.len());
    for suggestion in &hint.suggestions {
        let replacement = State(match &suggestion.replacement {
            SuggestionReplacement::Text(text) => super::syntax::mk(1, &[mk_string(text)]),
            SuggestionReplacement::Syntax(cat, stx) => super::syntax::mk(0, &[
                super::syntax::lean_name(&mut rt.host, *cat), super::syntax::to_lean(&mut rt.host, stx),
            ]),
        });
        let span = State(suggestion.span.as_ref().map_or(bx(0), |r| {
            super::env::some(super::syntax::mk(0, &[bx(r.start as usize), bx(r.end as usize)]))
        }));
        let preview = State(suggestion.preview.as_ref().map_or(bx(0), |s| super::env::some(super::syntax::to_lean(&mut rt.host, s))));
        let title = State(suggestion.title.as_ref().map_or(bx(0), |t| super::env::some(mk_string(t))));
        let label = State(suggestion.constant_label.map_or(bx(0), |n| super::env::some(super::syntax::lean_name(&mut rt.host, n))));
        let pre_info = State(suggestion.pre_info.as_ref().map_or(bx(0), |t| super::env::some(mk_string(t))));
        suggestions.push(State(rt.call_borrowing(f, &[replacement.0 as u64, span.0 as u64, preview.0 as u64, title.0 as u64,
            label.0 as u64, u64::from(suggestion.without_diff), pre_info.0 as u64])? as O));
    }
    let edits = suggestions.into_iter().map(State::into_object).collect::<Vec<_>>();
    let mut args = vec![k, State(super::syntax::to_lean(&mut rt.host, &hint.reference)),
        State(native_msg(rt, &hint.text)?.into_raw()), State(lean_rt::prims::array::mk_array(&edits))];
    meta_action(rt, "Leap.throwWithHint", &mut args)
}

/// `Leap.NativeMsg` of `m` (owned).
pub(super) fn native_msg<C: Core>(rt: &mut Rt<H<C>>, m: &crate::meta::msg_data::MsgData) -> R<Obj> {
    use crate::meta::msg_data::MsgData;
    let name = |rt: &mut Rt<H<C>>, n| {
        unsafe { Ref::from_raw(super::syntax::lean_name(&mut rt.host, n)) }.to_owned()
    };
    Ok(match m {
        MsgData::Text(s) => Obj::ctor(0, [Obj::string(s)], 0),
        MsgData::Expr(e) => Obj::ctor(1, [expr(&mut rt.host, *e)], 0),
        MsgData::Goal(g) => Obj::ctor(2, [super::handles::mvar_name(&mut rt.host, *g).erase()], 0),
        MsgData::ConstName(n) => Obj::ctor(3, [name(rt, *n)], 0),
        MsgData::Name(n) => Obj::ctor(4, [name(rt, *n)], 0),
        MsgData::Line => Obj::scalar(5),
        MsgData::Nest(k, m) => Obj::ctor(6, [Obj::scalar(*k as usize), native_msg(rt, m)?], 0),
        MsgData::Compose(ms) => Obj::ctor(7, [Obj::array(ms.iter().map(|m| native_msg(rt, m)).collect::<R<Vec<_>>>()?.into_iter())], 0),
        MsgData::InlineExpr(e) => Obj::ctor(8, [expr(&mut rt.host, *e)], 0),
        MsgData::Note(ms) => Obj::ctor(9, [Obj::array(ms.iter().map(|m| native_msg(rt, m)).collect::<R<Vec<_>>>()?.into_iter())], 0),
        MsgData::Tagged(t, m) => Obj::ctor(10, [name(rt, *t), native_msg(rt, m)?], 0),
        MsgData::Indent(e) => Obj::ctor(11, [expr(&mut rt.host, *e)], 0),
        MsgData::HasTypeButIsExpected(a, b) => Obj::ctor(12, [expr(&mut rt.host, *a), expr(&mut rt.host, *b)], 0),
        MsgData::Hint(s) => Obj::ctor(13, [Obj::string(s)], 0),
        MsgData::ExprArray(es) => Obj::ctor(14, [Obj::array(es.iter().map(|&e| expr(&mut rt.host, e)))], 0),
        MsgData::OptionalExprArray(es) => Obj::ctor(15, [Obj::array(es.iter().map(|e| match e {
            Some(e) => Obj::ctor(1, [expr(&mut rt.host, *e)], 0),
            None => Obj::scalar(0),
        }))], 0),
        MsgData::Captured(msg) => match observed_structure(rt, msg)? {
            Some(data) => Obj::ctor(16, [unsafe { Obj::from_raw(data.data(rt)?.into_object()) }], 0),
            None => Obj::ctor(0, [Obj::string(super::messages::error_text(rt, msg))], 0),
        },
        MsgData::Syntax(stx) => Obj::ctor(17, [unsafe { Obj::from_raw(super::syntax::to_lean(&mut rt.host, stx)) }], 0),
        MsgData::AutoImplicitFailure { name: id, expected } => Obj::ctor(18, [name(rt, *id), Obj::string(expected)], 0),
        MsgData::InlineExprTrailing(e) => Obj::ctor(19, [expr(&mut rt.host, *e)], 0),
        MsgData::Level(l) => Obj::ctor(20, [super::handles::level(&mut rt.host, *l).erase()], 0),
        MsgData::ExprList(es) => Obj::ctor(21, [Obj::array(es.iter().map(|&e| expr(&mut rt.host, e)))], 0),
        MsgData::ExprDiff { before, lhs, between, rhs } => Obj::ctor(22, [
            Obj::string(before), expr(&mut rt.host, *lhs), Obj::string(between), expr(&mut rt.host, *rhs),
        ], 0),
        MsgData::LevelList(ls) => Obj::ctor(23, [Obj::array(ls.iter().map(|&l| super::handles::level(&mut rt.host, l).erase()))], 0),
        MsgData::UniverseConstraint { entry, stuck, .. } => {
            let message = Obj::ctor(24, [super::postponed::encode_entry(rt, entry, None)?.erase()], 1);
            unsafe { *ctor_scalar(message.borrow().raw(), 1, 0) = u8::from(*stuck); }
            message
        }
    })
}

/// A partially applied MetaM function, including any erased type arguments before its fixed arguments.
pub(super) fn meta_action<C: Core>(rt: &mut Rt<H<C>>, name: &str, fixed: &mut Vec<super::env::State>) -> R<super::env::State> {
    let f = super::fun(rt, name);
    let f = super::boxed_function(rt, f)?;
    let arity = rt.arity(f).expect("MetaM function arity");
    let nargs = arity - 5;
    let erased = nargs.checked_sub(fixed.len()).expect("MetaM function arguments");
    unsafe {
        let c = alloc_closure(f as usize, arity as u16, nargs as u16);
        for (i, o) in std::iter::repeat_n(bx(0), erased).chain(fixed.drain(..).map(super::env::State::into_object)).enumerate() {
            *closure_args(c).add(i) = o;
        }
        Ok(super::env::State(c))
    }
}

/// An exception crosses the boundary with the message data and source reference it acquired when raised.
pub(super) fn ex_error<C: Core>(rt: &mut Rt<H<C>>, e: crate::meta::Ex) -> R<u64> {
    match e {
        crate::meta::Ex::Error(msg) => {
            let Some(data) = observed_structure(rt, &msg)? else {
                // A plain error at the reference it has.
                let text = super::messages::error_text(rt, &msg).to_owned();
                let Some(reference) = msg.reference().cloned() else { return meta_error(rt, &text) };
                let reference = super::syntax::to_lean(&mut rt.host, &reference);
                let m = mk_string(&text);
                let ex = rt.call(rt.host.fns.mk_error_at, &[reference as u64, m as u64])? as O;
                return Ok(super::syntax::mk(1, &[ex]) as u64);
            };
            let reference = msg.reference().cloned().unwrap_or_else(|| rt.elab().get_ref().clone());
            data.bind(rt, &reference)?;
            let reference = super::syntax::to_lean(&mut rt.host, &reference);
            let data = data.data(rt)?;
            let ex = super::syntax::mk(0, &[reference, data.into_object()]);
            Ok(super::syntax::mk(1, &[ex]) as u64)
        }
        crate::meta::Ex::AutoBound(n) => {
            let f = rt.find_str("Leap.mkAutoBoundException").expect("auto-bound exception constructor");
            let n = super::syntax::lean_name(&mut rt.host, n);
            let ex = rt.call(f, &[n as u64])? as O;
            unsafe {
                let r = alloc_ctor(1, 1, 0);
                ctor_set(r, 0, ex);
                Ok(r as u64)
            }
        }
        crate::meta::Ex::Stuck | crate::meta::Ex::Postpone | crate::meta::Ex::AbortTactic | crate::meta::Ex::AbortTerm | crate::meta::Ex::Abort => {
            let f = match e {
                crate::meta::Ex::Stuck => rt.host.fns.mk_stuck_exception,
                crate::meta::Ex::Postpone => rt.host.fns.mk_postpone_exception,
                crate::meta::Ex::AbortTerm => rt.host.fns.mk_abort_term_exception,
                crate::meta::Ex::Abort => rt.host.fns.mk_abort_command_exception,
                _ => rt.host.fns.mk_abort_tactic_exception,
            };
            let e = rt.call(f, &[bx(0) as u64])? as O;
            unsafe {
                let r = alloc_ctor(1, 1, 0);
                ctor_set(r, 0, e);
                Ok(r as u64)
            }
        }
        crate::meta::Ex::Internal(ex) => Ok(super::syntax::mk(1, &[ex.value.into_object()]) as u64),
        crate::meta::Ex::UnsupportedSyntax => {
            let f = rt.find_str("Leap.mkUnsupportedSyntaxException").expect("unsupported-syntax exception constructor");
            let ex = rt.call(f, &[bx(0) as u64])? as O;
            Ok(super::syntax::mk(1, &[ex]) as u64)
        }
    }
}

#[derive(Clone, Copy)]
enum CommandEntry {
    Command,
    Declaration,
}

// A Lean command calls a native elaborator in its own scope and environment. The macro scopes continue from the
// caller and back; the native elaborator and the Lean code it runs have metavariable versions of their own.
fn elab_command_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], entry: CommandEntry) -> R<u64> {
    let s_ref = a[2] as O;
    let stx = super::parser::decode_stx(&mut rt.host, a[0] as O)?;
    let f = rt.find_str("Leap.commandSuppressElabErrors").expect("Leap.commandSuppressElabErrors");
    let suppress = rt.call_borrowing(f, &[a[1]])? != 0;
    // `Command.State`: env, messages, scopes, usedQuotCtxts, nextMacroScope, ….
    super::advance_macro_scope(unsafe { ctor_get(*cell_val(s_ref), 4) })?;
    // The Lean caller's state, which it goes on with whatever the command does (its declarations keep the engine's
    // terms: `Elab::reset` defers to the command the Lean code runs in).
    let outer = rt.host.sync.suspend();
    // `elabCommand` runs the command's steps in Core contexts of their own, which `Command.liftCoreM` starts at the
    // heartbeat count then: the command's budget starts now, at the caller's `maxHeartbeats`.
    let outer_budget = {
        let m = &mut rt.elab().m;
        let now = m.heartbeats();
        let outer_budget = m.replace_core_budget((now, 0));
        m.replace_core_budget((now, outer_budget.1));
        outer_budget
    };
    let outer_indices = state::replace_projection_counters(rt, (0, 0));
    let command = std::mem::replace(&mut rt.host.command, false);
    // The caller's `suppressElabErrors` (`Command.Context`) is the command's.
    let outer_suppress = std::mem::replace(&mut rt.elab().suppress_elab_errors, suppress);
    let outer_parser_entries = std::mem::take(&mut rt.host.forwarded_parser_entries);
    let forward_depth = rt.host.forward_depth;
    rt.host.forward_depth += 1;
    let scope = super::messages::enter(rt, super::messages::Caller::Command(s_ref));
    let outer_view = super::enter_caller(rt, s_ref);
    let r = forwarded_command(rt, a, &stx, entry);
    super::leave_caller(rt, outer_view);
    let messages = super::messages::leave(rt, scope);
    rt.host.forward_depth = forward_depth;
    rt.host.command = command;
    rt.elab().suppress_elab_errors = outer_suppress;
    state::replace_projection_counters(rt, outer_indices);
    rt.elab().m.replace_core_budget(outer_budget);
    rt.host.sync.resume(outer);
    // The parser entries of the command: also those of a command Lean code runs this one in.
    let entries = std::mem::replace(&mut rt.host.forwarded_parser_entries, outer_parser_entries);
    if forward_depth > 0 {
        rt.host.forwarded_parser_entries.extend(entries);
    } else {
        for e in entries {
            dec(e);
        }
    }
    // The scopes the elaborator leaves are the caller's.
    let scopes = super::scopes::all(rt).map(Obj::into_raw);
    unsafe {
        let mut st = *cell_val(s_ref);
        if !is_exclusive(st) {
            let c = copy_ctor(st);
            dec(st);
            st = c;
        }
        ctor_set(st, 4, bx(crate::elab::hygiene::next_scope() as usize));
        if let Ok(l) = scopes {
            dec(ctor_get(st, 2));
            ctor_set(st, 2, l);
        }
        *cell_val(s_ref) = st;
    }
    scopes?;
    messages?;
    match r? {
        Ok(Some(report)) => match entry {
            CommandEntry::Command => super::kernel_exception::log(rt, a, &report),
            CommandEntry::Declaration => {
                let opts = super::env::State(rt.call_borrowing(rt.host.fns.command_options, &[unsafe { *cell_val(s_ref) } as u64])? as O);
                super::kernel_exception::kernel_error(rt, Some(&report), "", opts.0)
            }
        },
        Ok(None) => ok(bx(0)),
        Err(ex) => ex_error(rt, ex),
    }
}

/// The command `stx` elaborated for the Lean caller of `elab_command` (its arguments `a`), in the namespace and
/// visibility of the caller's innermost scope: its kernel diagnostic, if the kernel refused a declaration.
/// Its info trees and parser entries are the caller's.
fn forwarded_command<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], stx: &crate::parse::stx::Stx, entry: CommandEntry) -> R<crate::meta::R<Option<crate::kernel::report::Report>>> {
    let s_ref = a[2] as O;
    super::take_up_before_native(rt, s_ref)?;
    let state = super::env::State::retain(unsafe { *cell_val(s_ref) });
    // The command elaborates in the caller's environment: what Lean code added that it no longer sees is gone
    // (`#eval` runs its action after dropping its `_eval`; the engine does not see its constants, `enter_caller`), and
    // the command's epochs descend from that environment's, so that none of them brings it back.
    super::env::select_constants_epoch(rt, unsafe { ctor_get(state.0, 0) });
    super::layers::select_environment(rt, unsafe { ctor_get(state.0, 0) }, super::layers::Selection::After(0)).map_err(lean_rt::interp::Trap)?;
    // In the caller's scopes (`Command.State.scopes`), which Lean code may have changed (`withWeakNamespace`,
    // `withScope`, `modifyScope`, the commands it ran).
    let outer_options = super::env::State(super::options::caller(rt)?.into_raw());
    if let Err(e) = super::scopes::set_native(rt, unsafe { Ref::from_raw(ctor_get(state.0, 2)).cast() })? {
        return Ok(Err(e));
    }
    let opts = super::env::State(rt.call_borrowing(rt.host.fns.command_options, &[state.0 as u64])? as O);
    let consts0 = rt.elab().effects.consts.len();
    let before = super::env::forwarded_start(rt);
    let parser0 = rt.elab().effects.parser.len();
    // A refusal of the kernel's before this command is not its.
    drop(rt.elab().m.take_kernel_report());
    super::info::freeze_command_trees(rt, s_ref)?;
    let trees0 = rt.elab().info.trees.len();
    rt.elab().info_readers += 1;
    // The command's records are in a layer of its own, in the caller's environment once it returns.
    let layer = super::layers::enter(rt);
    let r = super::env::with_forwarded_declarations(rt, consts0, |rt| {
        super::overlay::with(rt, unsafe { ctor_get(state.0, 0) }, |rt| {
            super::env::with_forwarded_extensions(rt, unsafe { ctor_get(state.0, 0) }, |rt| {
                super::options::with_native_from(rt, outer_options, opts, |rt| {
                    let el = rt.elab();
                    // In the caller's environment's scope, public when it `isExporting` (`withExporting`).
                    let exporting = el.exporting();
                    let outer = std::mem::replace(&mut el.command_exporting, super::env::exporting(unsafe { ctor_get(state.0, 0) }));
                    // The forwarded command publishes its own namespaces to the caller's environment.
                    let mut outer_namespaces = std::mem::take(&mut el.new_namespaces);
                    let r = elaborate_forwarded(rt, a, stx, entry).map_err(crate::meta::Ex::trap);
                    let el = rt.elab();
                    outer_namespaces.append(&mut el.new_namespaces);
                    el.new_namespaces = outer_namespaces;
                    el.command_exporting = outer;
                    el.set_exporting(exporting);
                    if let Err(ex) = r? {
                        if let crate::meta::Ex::Error(_) = ex && let Some(report) = el.m.take_kernel_report() {
                            return Ok(Some(report));
                        }
                        match entry {
                            CommandEntry::Command => el.with_ref(&stx.to_syntax(), |el| el.log_exception(&ex))?,
                            CommandEntry::Declaration => return Err(ex),
                        }
                    }
                    el.report_command_kernel_refusals(consts0)?;
                    Ok(None)
                })
            })
        })
    });
    rt.elab().info_readers -= 1;
    let layer = super::layers::leave(rt, layer);
    let (r, states) = r?;
    // The parser state changes as the command returns (`elabCommand`): what it registered is in force for the Lean
    // code's next commands and for the native elaborator's.
    let e = rt.elab();
    if e.effects.parser.len() > parser0
        && let Some(mut frontend) = e.parser_frontend.take()
    {
        let effects = e.effects.parser.split_off(parser0);
        let out = frontend.apply(rt.elab(), effects);
        rt.elab().parser_frontend = Some(frontend);
        if let Err(x) = out {
            return trap(format!("the parser state of a command Lean code elaborates: {x}"));
        }
    }
    // The command's info trees are the Lean caller's (`elabCommand`'s `withInfoTreeContext` adds them to its state).
    let trees = rt.elab().info.trees.split_off(trees0);
    let holes = std::mem::take(&mut rt.elab().info.assignment);
    super::info::push_command_trees(rt, s_ref, &trees, &holes)?;
    // What the command added is in the Lean caller's environment (`elabCommand` changes `Command.State.env`): Lean code
    // that goes back to an earlier environment drops it, as it drops what Lean code adds (`withoutModifyingEnv`, a
    // docstring's examples). Lean code's parser extension takes up the syntax it declared.
    let added: Vec<crate::name::Name> = rt.elab().effects.consts[consts0..].iter().map(|c| c.name).collect();
    let epoch = super::env::forwarded_effects(rt, before, &added, states, s_ref);
    if let Some(layer) = layer {
        super::env::bind_record_layer_at(rt, layer, epoch);
    }
    if !rt.host.forwarded_parser_entries.is_empty() {
        let entries = rt.host.forwarded_parser_entries.clone();
        for &e in &entries {
            inc(e);
        }
        let arr = lean_rt::prims::array::mk_array(&entries);
        let f = rt.host.fns.forwarded_parser_entries_command;
        // Lean's parser attribute hooks (the formatter's and parenthesizer's compilers) run MetaM code from an empty
        // metavariable context: it extends a base of its own, as in the frame of a Lean command the engine runs.
        drop(super::state::record_base(rt)?);
        let out = rt.call_borrowing(f, &[arr as u64, a[0], a[1], a[2], bx(0) as u64]);
        super::state::restore_base(rt);
        rt.host.sync.clear();
        dec(arr);
        let out = out? as O;
        let failed = unsafe { tag(out) } != 0;
        dec(out);
        if failed {
            return trap("Leap.parserEntriesCommand failed in Lean code's command state");
        }
    }
    Ok(r)
}

fn elaborate_forwarded<C: Core>(
    rt: &mut Rt<H<C>>, a: &[u64], stx: &crate::parse::stx::Stx, entry: CommandEntry,
) -> R<crate::meta::R<()>> {
    match entry {
        CommandEntry::Command => Ok(rt.elab().elab_nested_command(stx)),
        CommandEntry::Declaration => {
            let f = super::fun(rt, "Leap.commandDeclarationContext");
            let context = super::env::State(rt.call_borrowing(f, &[a[1]])? as O);
            let reference = super::syntax::of_lean(&mut rt.host, unsafe { Ref::from_raw(ctor_get(context.0, 0)) })?;
            let state = a[2] as O;
            let reader = unsafe { ctor_get(context.0, 1) };
            let scope: u64 = nat(unsafe { ctor_get(reader, 0) })?;
            let current: u64 = nat(unsafe { ctor_get(reader, 1) })?;
            let limit: u64 = nat(unsafe { ctor_get(*cell_val(state), 5) })?;
            let depth = crate::core::RecursionDepth {
                current: u32::try_from(current).unwrap_or(u32::MAX),
                limit: Some(u32::try_from(limit).unwrap_or(u32::MAX)),
            };
            let el = rt.elab();
            let saved = (el.aux_name_base, el.aux_name_idx, std::mem::take(&mut el.aux_name_parents));
            // `Command.State.auxDeclNGen`.
            let generator_field = 7;
            let result = set_decl_ngen(&mut rt.host, unsafe { ctor_get(*cell_val(state), generator_field) }).and_then(|()| {
                let outer = std::mem::replace(&mut rt.elab().command_scope, scope);
                let outer_depth = rt.elab().m.replace_recursion_depth(depth);
                let result = super::traces::with_command_traces(rt, state, |rt| {
                    rt.elab().elab_nested_declaration(stx, &reference)
                });
                rt.elab().m.replace_recursion_depth(outer_depth);
                rt.elab().command_scope = outer;
                let generator = decl_ngen(&mut rt.host);
                set_decl_ngen_field(state, generator_field, generator);
                result
            });
            let el = rt.elab();
            (el.aux_name_base, el.aux_name_idx, el.aux_name_parents) = saved;
            result
        }
    }
}

/// The scalar offset of `Term.Context.holesAsSyntheticOpaque` among the context's `Bool`s (`mayPostpone`, `errToSorry`,
/// `implicitLambda`, `heedElabAsElim`, `isNoncomputableSection`, `isMetaSection`, `ignoreTCFailures`, `inPattern`,
/// `saveRecAppSyntax`, `holesAsSyntheticOpaque`, `checkDeprecated`).
const TERM_CTX_HOLES_AS_SYNTHETIC_OPAQUE: usize = 9;

/// The second Bool in Lean's Term.Context.
fn term_err_to_sorry(ctx: O) -> bool {
    unsafe { *ctor_scalar(ctx, ctor_num_objs(ctx), 1) != 0 }
}
/// The offset of `Term.Context.ignoreTCFailures` among the same `Bool`s.
const TERM_CTX_IGNORE_TC_FAILURES: usize = 6;

/// Use the Lean caller's recovery policy for the entire native term operation, including postponed work.
fn with_error_recovery<C: Core, T>(rt: &mut Rt<H<C>>, ctx: O, f: impl FnOnce(&mut Rt<H<C>>) -> T) -> T {
    let recover = term_err_to_sorry(ctx);
    let outer = std::mem::replace(&mut rt.elab().err_to_sorry, recover);
    let result = f(rt);
    rt.elab().err_to_sorry = outer;
    result
}

/// The caller's `Term.Context.ignoreTCFailures` (`term_ctx` borrowed) in force natively; the native one, to restore.
fn enter_ignore_tc_failures<C: Core>(rt: &mut Rt<H<C>>, term_ctx: O) -> bool {
    let on = unsafe { *ctor_scalar(term_ctx, ctor_num_objs(term_ctx), TERM_CTX_IGNORE_TC_FAILURES) != 0 };
    std::mem::replace(&mut rt.elab().ignore_tc_failures, on)
}
/// `Term.Context.autoBoundImplicitContext`, its third object field.
const TERM_CTX_AUTO_BOUND: usize = 2;

/// The caller's `Term.Context.autoBoundImplicitContext` (`term_ctx` borrowed) in force natively: inside
/// `withAutoBoundImplicit`, the variables it bound so far. An empty scope with `autoImplicit` off still
/// affects unknown-identifier diagnostics. Return the native caller's context for restoration.
fn enter_auto_bound<C: Core>(rt: &mut Rt<H<C>>, term_ctx: O) -> R<Option<Vec<Expr>>> {
    let opt = unsafe { ctor_get(term_ctx, TERM_CTX_AUTO_BOUND) };
    let bound = if is_scalar(opt) {
        None
    } else {
        let ctx = unsafe { ctor_get(opt, 0) };
        if unsafe { *ctor_scalar(ctx, 1, 0) } == 0 {
            Some(Vec::new())
        } else {
            let f = rt.find_str("Lean.PersistentArray.toArray").expect("Lean.PersistentArray.toArray");
            let pa = unsafe { ctor_get(ctx, 0) };
            // Its IR signature: the array last, after an erased type argument when it keeps one.
            let params: Vec<bool> = rt.fns[f as usize].head.as_ref().expect("IR signature").params.iter().map(|p| p.borrow).collect();
            let mut args = vec![bx(0) as u64; params.len() - 1];
            if !params[params.len() - 1] { inc(pa); }
            args.push(pa as u64);
            let arr = rt.call(f, &args)? as O;
            let xs = (0..unsafe { array_size(arr) }).map(|i| to_expr(&mut rt.host, unsafe { Ref::from_raw(arr) }.array_get(i))).collect::<R<Vec<_>>>();
            dec(arr);
            Some(xs?)
        }
    };
    Ok(std::mem::replace(&mut rt.elab().auto_bound, bound))
}


/// `Term.withLevelNames` can narrow the caller's names. Auto-bound levels discovered during
/// elaboration belong to its term state and are visible before the caller leaves that scope.
fn with_term_levels<C: Core, T>(rt: &mut Rt<H<C>>, state: O, f: impl FnOnce(&mut Rt<H<C>>) -> T) -> T {
    let names = super::frame::decode_levels(rt, unsafe { ctor_get(*cell_val(state), 0) });
    let saved = std::mem::replace(&mut rt.elab().level_names, names.clone());
    let result = f(rt);
    if rt.elab().level_names != names {
        let current = rt.elab().level_names.clone();
        let levels = super::frame::encode_levels(rt, &current).into_raw();
        unsafe {
            let mut st = *cell_val(state);
            if !is_exclusive(st) {
                let next = copy_ctor(st);
                dec(st);
                st = next;
                *cell_val(state) = st;
            }
            dec(ctor_get(st, 0));
            ctor_set(st, 0, levels);
        }
    }
    rt.elab().level_names = saved;
    result
}

// `Term.elabTerm (stx) (expectedType?) (catchExPostpone) (implicitLambda)`, then the term, meta and core
// contexts and references: the native term elaborator.
fn elab_term_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (meta_ctx, ms_ref) = (a[6] as O, a[7] as O);
    let old = enter_elaborator(rt, meta_ctx, ms_ref, a[8] as O, a[9] as O)?;
    let stx = entered_try!(rt, ms_ref, old, super::syntax::of_lean(&mut rt.host, unsafe { Ref::from_raw(a[0] as O) }));
    let expected = if is_scalar(a[1] as O) { None } else { Some(entered_try!(rt, ms_ref, old, to_expr(&mut rt.host, unsafe { arg(a, 1) }.field(0)))) };
    // `Term.Context.mayPostpone` (its first `Bool`) and `holesAsSyntheticOpaque` (its tenth): the caller's, as Lean's
    // `elabTerm` runs under them.
    let (may_postpone, holes_opaque) = unsafe {
        let n = ctor_num_objs(a[4] as O);
        (*ctor_scalar(a[4] as O, n, 0) != 0, *ctor_scalar(a[4] as O, n, TERM_CTX_HOLES_AS_SYNTHETIC_OPAQUE) != 0)
    };
    let aux0 = entered_try!(rt, ms_ref, old, enter_aux_decls(rt, meta_ctx));
    let auto = enter_auto_bound(rt, a[4] as O);
    if auto.is_err() {
        std::rc::Rc::make_mut(&mut rt.elab().aux_rec_decls).truncate(aux0);
    }
    let outer_auto = entered_try!(rt, ms_ref, old, auto);
    let outer = std::mem::replace(&mut rt.elab().may_postpone, may_postpone);
    let outer_holes = std::mem::replace(&mut rt.elab().holes_as_synthetic_opaque, holes_opaque);
    let outer_sorry = std::mem::replace(&mut rt.elab().err_to_sorry, term_err_to_sorry(a[4] as O));
    let outer_ignore = enter_ignore_tc_failures(rt, a[4] as O);
    let trees0 = info_mark(rt);
    let errors0 = rt.elab().mvar_errors.mark();
    let realized0 = realization_marks(rt);
    let let_recs0 = rt.elab().let_recs_to_lift.len();
    let r = super::term_reader::with_caller(rt, unsafe { Ref::from_raw(a[4] as O).cast() }, unsafe { Ref::from_raw(a[8] as O).cast() }, |rt|
        with_error_recovery(rt, a[4] as O, |rt| with_term_levels(rt, a[5] as O, |rt|
            super::options::with_core(rt, a[8] as O, a[9] as O, |e| e.elab_term(&stx, expected, a[2] != 0, a[3] != 0))))).and_then(|r| r);
    std::rc::Rc::make_mut(&mut rt.elab().aux_rec_decls).truncate(aux0);
    let r = r.and_then(|r| commit_command_aux(rt, a[8] as O, a[9] as O).map(|c| r.and_then(|x| c.map(|()| x))));
    rt.elab().may_postpone = outer;
    rt.elab().holes_as_synthetic_opaque = outer_holes;
    rt.elab().err_to_sorry = outer_sorry;
    rt.elab().ignore_tc_failures = outer_ignore;
    rt.elab().auto_bound = outer_auto;
    let r = entered_try!(rt, ms_ref, old, r);
    if rt.trace_frames {
        let e = rt.elab();
        let shown = match &r {
            Ok(t) => e.show(*t),
            Err(err) => format!("{err:?}"),
        };
        eprintln!("[meta] elabTerm `{}`: {}", e.text(&stx).chars().take(200).collect::<String>(), shown.chars().take(600).collect::<String>());
    }
    // The `let rec`s registered for a term state of Lean code's own are that term state's, as Lean's `elabLetRec`
    // registers them in the caller's; a root's is the native caller's, whose declaration lifts them.
    let let_recs = if rt.host.term_states.is_root(a[5] as O) {
        Vec::new()
    } else {
        let e = rt.elab();
        e.let_recs_to_lift.split_off(let_recs0.min(e.let_recs_to_lift.len()))
    };
    let let_recs = if r.is_ok() { let_recs } else { Vec::new() };
    let mut roots: Vec<Expr> = r.as_ref().ok().copied().into_iter().collect();
    // The trees handed to the caller name their terms' metavariables in its context, where they are read: with the
    // assignments its later work makes, as Lean's own trees are.
    {
        let e = rt.elab();
        let trees = std::mem::take(&mut e.info.trees);
        let mut terms = Vec::new();
        for t in trees.get(trees0.trees..).unwrap_or_default() {
            t.terms(&mut |g| e.m.st().mvar(g), &mut terms);
        }
        for (m, t) in e.info.assignment.iter() {
            if trees0.assignment.get(m).is_none_or(|old| !std::rc::Rc::ptr_eq(old, t)) {
                t.terms(&mut |g| e.m.st().mvar(g), &mut terms);
            }
        }
        e.info.trees = trees;
        roots.extend(terms.into_iter().filter(|&t| e.m.st_ref().ex.has_any_mvar(t)));
    }
    for l in let_recs.iter().flatten() {
        let mvar = rt.elab().m.st().mvar(l.mvar);
        roots.extend([l.ty, l.val, mvar]);
        let m = &rt.elab().m;
        for x in m.ctx_fvars(l.lctx) {
            let d = m.fdecl(x);
            roots.extend(std::iter::once(d.ty).chain(d.val).filter(|&e| m.st_ref().ex.has_any_mvar(e)));
        }
    }
    leave(rt, ms_ref, old, &roots)?;
    hand_info_trees(rt, trees0, a[9] as O, ms_ref)?;
    hand_realizations(rt, realized0, a[9] as O);
    hand_mvar_errors(rt, &errors0, a[5] as O)?;
    if !let_recs.is_empty() {
        let registered = hand_let_recs(rt, let_recs, a)? as O;
        if unsafe { tag(registered) } != 0 {
            return Ok(registered as u64);
        }
        dec(registered);
    }
    match r {
        Ok(e) => ok(expr(&mut rt.host, e).into_raw()),
        Err(e) => ex_error(rt, e),
    }
}

/// `Leap.registerNativeLetRecs` on the `let rec` blocks `blocks` in the term state of `elab_term_in`'s arguments `a`:
/// its `EStateM` result.
fn hand_let_recs<C: Core>(rt: &mut Rt<H<C>>, blocks: Vec<Vec<crate::elab::let_rec::LetRecToLift>>, a: &[u64]) -> R<u64> {
    let stx = |rt: &mut Rt<H<C>>, s: &crate::syntax::Syntax| unsafe { Obj::from_raw(super::syntax::to_lean(&mut rt.host, s)) };
    let name = |rt: &mut Rt<H<C>>, n: crate::name::Name| unsafe { Ref::from_raw(super::syntax::lean_name(&mut rt.host, n)) }.to_owned();
    let mut objs = Vec::with_capacity(blocks.len());
    for block in blocks {
        let mut recs = Vec::with_capacity(block.len());
        for l in block {
            let (fvar, mvar) = { let st = rt.elab().m.st(); (st.fvar(l.fvar), st.mvar(l.mvar)) };
            let lctx = state::lean_lctx(rt, l.lctx)?;
            let insts = state::lean_insts(rt, l.lctx)?;
            let attrs = Obj::array(l.attrs.iter().map(|s| stx(rt, s)).collect::<Vec<_>>().into_iter());
            let parent = if l.parent_name.is_anon() { unsafe { Obj::from_raw(bx(0)) } } else { Obj::ctor(1, [name(rt, l.parent_name)], 0) };
            let doc = match &l.doc { None => unsafe { Obj::from_raw(bx(0)) }, Some(d) => Obj::ctor(1, [stx(rt, d)], 0) };
            let fields = [
                stx(rt, &l.ref_), expr(&mut rt.host, fvar), attrs, name(rt, l.short), name(rt, l.decl_name), parent,
                lctx, insts.erase(), expr(&mut rt.host, l.ty),
                expr(&mut rt.host, l.val), expr(&mut rt.host, mvar), stx(rt, &l.termination.ref_),
                unsafe { Obj::from_raw(bx(l.termination.extra_params)) }, stx(rt, &l.binders), doc,
            ];
            recs.push(Obj::ctor(0, fields, 0));
        }
        objs.push(Obj::array(recs.into_iter()));
    }
    let blocks = Obj::array(objs.into_iter());
    let f = rt.find_str("Leap.registerNativeLetRecs").expect("native let rec registration entry point");
    let blocks = blocks.into_raw();
    let r = rt.call_borrowing(f, &[blocks as u64, a[4], a[5], a[6], a[7], a[8], a[9], bx(0) as u64]);
    dec(blocks);
    r
}
/// Lean's builtin `do` elaborator (`Term.elabDo`, as Lean code calls it when its own `do` elaborator declines or
/// delegates): the native one, which stands in for it, under the caller's `Term.Context.mayPostpone`.
fn elab_do_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let stx = super::syntax::of_lean(&mut rt.host, unsafe { Ref::from_raw(a[0] as O) })?;
    run_term_callback(rt, a, |rt, expected| Ok(rt.elab().elab_do(&stx, expected)))
}

fn run_fixed_term_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let id = nat(a[0] as O)?;
    run_term_callback(rt, a, |rt, expected| Ok(rt.elab().run_native_fixed(id, expected)))
}

fn run_term_callback<C: Core>(rt: &mut Rt<H<C>>, a: &[u64],
    call: impl FnOnce(&mut Rt<H<C>>, Option<Expr>) -> R<crate::meta::R<Expr>>,
) -> R<u64> {
    with_term_state(rt, a[3] as O, |rt| term_callback_body(rt, a, call))
}

fn term_callback_body<C: Core>(rt: &mut Rt<H<C>>, a: &[u64],
    call: impl FnOnce(&mut Rt<H<C>>, Option<Expr>) -> R<crate::meta::R<Expr>>,
) -> R<u64> {
    let (meta_ctx, ms_ref) = (a[4] as O, a[5] as O);
    let old = enter_elaborator(rt, meta_ctx, ms_ref, a[6] as O, a[7] as O)?;
    let expected = if is_scalar(a[1] as O) { None } else { Some(entered_try!(rt, ms_ref, old, to_expr(&mut rt.host, unsafe { arg(a, 1) }.field(0)))) };
    let may_postpone = unsafe { *ctor_scalar(a[2] as O, ctor_num_objs(a[2] as O), 0) != 0 };
    let aux0 = entered_try!(rt, ms_ref, old, enter_aux_decls(rt, meta_ctx));
    let auto = enter_auto_bound(rt, a[2] as O);
    if auto.is_err() {
        std::rc::Rc::make_mut(&mut rt.elab().aux_rec_decls).truncate(aux0);
    }
    let outer_auto = entered_try!(rt, ms_ref, old, auto);
    let outer = std::mem::replace(&mut rt.elab().may_postpone, may_postpone);
    let trees0 = info_mark(rt);
    let errors0 = rt.elab().mvar_errors.mark();
    let realized0 = realization_marks(rt);
    let r = super::term_reader::with_caller(rt, unsafe { Ref::from_raw(a[2] as O).cast() }, unsafe { Ref::from_raw(a[6] as O).cast() }, |rt| with_error_recovery(rt, a[2] as O, |rt| with_term_levels(rt, a[3] as O, |rt|
        super::options::with_core_rt(rt, a[6] as O, a[7] as O, |rt| call(rt, expected))))).and_then(|r| r);
    std::rc::Rc::make_mut(&mut rt.elab().aux_rec_decls).truncate(aux0);
    let r = r.and_then(|r| commit_command_aux(rt, a[6] as O, a[7] as O).map(|c| r.and_then(|x| c.map(|()| x))));
    rt.elab().may_postpone = outer;
    rt.elab().auto_bound = outer_auto;
    let r = entered_try!(rt, ms_ref, old, r);
    leave(rt, ms_ref, old, r.as_ref().ok().copied().as_slice())?;
    hand_info_trees(rt, trees0, a[7] as O, ms_ref)?;
    hand_realizations(rt, realized0, a[7] as O);
    hand_mvar_errors(rt, &errors0, a[3] as O)?;
    match r {
        Ok(e) => ok(expr(&mut rt.host, e).into_raw()),
        Err(e) => ex_error(rt, e),
    }
}
fn postpone(b: u64) -> crate::elab::Postpone {
    match b {
        0 => crate::elab::Postpone::Yes,
        1 => crate::elab::Postpone::No,
        _ => crate::elab::Postpone::Partial,
    }
}
/// Run synthesis on the current term state's pending metavariables, including those registered in Lean.
fn synthesize_in<C: Core>(
    rt: &mut Rt<H<C>>, c: &[u64], run: impl FnOnce(&mut Elab<C>) -> crate::meta::R<usize>,
) -> R<u64> {
    let out = rt.call_borrowing(rt.host.fns.take_pending, c)? as O;
    if unsafe { tag(out) } != 0 {
        return Ok(out as u64);
    }
    let old = enter_elaborator(rt, c[2] as O, c[3] as O, c[4] as O, c[5] as O)?;
    let outer_ignore = enter_ignore_tc_failures(rt, c[0] as O);
    let r = super::register_pending(rt, unsafe { ctor_get(out, 0) });
    dec(out);
    let trees0 = info_mark(rt);
    let r = r.and_then(|()| super::term_reader::with_caller(rt, unsafe { Ref::from_raw(c[0] as O).cast() }, unsafe { Ref::from_raw(c[4] as O).cast() }, |rt| with_error_recovery(rt, c[0] as O, |rt|
        super::options::with_core(rt, c[4] as O, c[5] as O, run)))).and_then(|r| r);
    let r = r.and_then(|r| commit_command_aux(rt, c[4] as O, c[5] as O).map(|k| r.and_then(|x| k.map(|()| x))));
    rt.elab().ignore_tc_failures = outer_ignore;
    let r = entered_try!(rt, c[3] as O, old, r);
    leave(rt, c[3] as O, old, &[])?;
    hand_info_trees(rt, trees0, c[5] as O, c[3] as O)?;
    match r {
        Ok(value) => ok(bx(value)),
        Err(e) => ex_error(rt, e),
    }
}

/// A `TermElabM` read of the term state's error registries: `f` on the arguments `a` before the Term context (whose
/// Meta and Core contexts and state references start at `a[ctx]`), under the caller's term reader and Core context.
fn term_registry_in<C: Core, T>(
    rt: &mut Rt<H<C>>, a: &[u64], ctx: usize, f: impl FnOnce(&mut Rt<H<C>>) -> R<crate::meta::R<T>>,
) -> R<crate::meta::R<T>> {
    let (meta_ctx, ms_ref, core_ctx, cs_ref) = (a[ctx + 2] as O, a[ctx + 3] as O, a[ctx + 4] as O, a[ctx + 5] as O);
    let old = enter_elaborator(rt, meta_ctx, ms_ref, core_ctx, cs_ref)?;
    let r = super::term_reader::with_caller(rt, unsafe { Ref::from_raw(a[ctx] as O).cast() }, unsafe { Ref::from_raw(core_ctx).cast() }, |rt|
        super::options::with_core_rt(rt, core_ctx, cs_ref, f)).and_then(|r| r);
    let r = entered_try!(rt, ms_ref, old, r);
    leave(rt, ms_ref, old, &[])?;
    Ok(r)
}

/// A registration of Lean code (`registerMVarErrorInfo`, `registerMVarArgName`, `registerLevelMVarErrorInfo`, each
/// variant of which passes the term state `ts_ref`) in that term state's registries.
fn register_in<C: Core>(rt: &mut Rt<H<C>>, ts_ref: O, make: impl FnOnce(&mut Rt<H<C>>) -> R<super::LeanRegistration>) -> R<u64> {
    with_term_state(rt, ts_ref, |rt| {
        let registration = make(rt)?;
        rt.elab().push_lean_registration(registration);
        ok(bx(0))
    })
}

/// `Term.logUnassignedUsingErrorInfos (pendingMVarIds) (extraMsg?)`.
fn log_unassigned_using_error_infos_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let r = term_registry_in(rt, a, 2, |rt| {
        let pending = objs(a[0] as O).iter().map(|&n| super::registry::mvar_of(rt, unsafe { Ref::from_raw(n).cast() }, false)).collect::<R<Vec<_>>>()?;
        let extra = if is_scalar(a[1] as O) { None } else { Some(super::registry::lean_message(rt, unsafe { Ref::from_raw(ctor_get(a[1] as O, 0)) })?) };
        Ok(rt.elab().log_unassigned_using_error_infos(&pending, extra))
    })?;
    match r {
        Ok(logged) => ok(bx(usize::from(logged))),
        Err(e) => ex_error(rt, e),
    }
}

/// `Term.logUnassignedLevelMVarsUsingErrorInfos (pendingLevelMVarIds)`.
fn log_unassigned_levels_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let r = term_registry_in(rt, a, 1, |rt| {
        let pending = objs(a[0] as O).iter().map(|&n| super::registry::mvar_of(rt, unsafe { Ref::from_raw(n).cast() }, true)).collect::<R<Vec<_>>>()?;
        Ok(rt.elab().log_unassigned_levels(&pending))
    })?;
    match r {
        Ok(logged) => ok(bx(usize::from(logged))),
        Err(e) => ex_error(rt, e),
    }
}

/// `mkLambdaFVars`/`mkForallFVars`/`mkLetFVars`: the engine's binding in the caller's local context when the flags
/// are Lean's defaults and the variables are free variables; Lean's code otherwise (abstracting metavariables). `defaults` says whether the flags are
/// the defaults, `used_only` is `usedOnly`, `ctx` the position of `Meta.Context` among the arguments.
/// `mkLambdaFVars`/`mkForallFVars` with `xs` and `e` in `a[0]`, `a[1]`, the flags `o` and the Meta and Core contexts
/// and state references from `a[ctx]`: the engine's `mkBinding`.
fn binding<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], o: crate::meta::binding::BindingOpts, ctx: usize) -> R<u64> {
    use crate::meta::binding::Bound;
    let xs = objs(a[0] as O);
    if xs.is_empty() {
        inc(a[1] as O);
        return ok(a[1] as O);
    }
    let old = enter_independent(rt, a[ctx] as O, a[ctx + 1] as O, a[ctx + 2] as O)?;
    let mut bound = Vec::with_capacity(xs.len());
    for &x in xs.iter() {
        let x = entered_try!(rt, a[ctx + 1] as O, old, to_expr_here(rt, unsafe { Ref::from_raw(x).cast() }));
        bound.push(match rt.elab().m.st_ref().get(x) {
            E::FVar(i) => Bound::FVar(i),
            E::MVar(m) => Bound::MVar(m),
            _ => return abort(rt, a[ctx + 1] as O, old, lean_rt::interp::Trap("mkBinding of a term that is neither a free variable nor a metavariable".into())),
        });
    }
    let e = entered_try!(rt, a[ctx + 1] as O, old, to_expr_here(rt, unsafe { Ref::from_raw(a[1] as O).cast() }));
    // Lean's `mkFreshBinderName` for each bound metavariable without a user name, from the last to the first.
    let anonymous = bound.iter().filter(|x| matches!(x, Bound::MVar(m) if rt.elab().m.mdecl(*m).user_name == crate::name::Name::ANON)).count();
    let mut fresh = Vec::with_capacity(anonymous);
    let (core_ctx, cs_ref) = (a[ctx + 2] as O, a[ctx + 3] as O);
    for _ in 0..anonymous {
        let f = rt.find_str("Leap.freshBinderName").expect("Leap.freshBinderName");
        let st = unsafe { *cell_val(cs_ref) };
        inc(core_ctx);
        inc(st);
        let out = entered_try!(rt, a[ctx + 1] as O, old, rt.call(f, &[core_ctx as u64, st as u64])) as O;
        let (n, st2) = unsafe { (ctor_get(out, 0), ctor_get(out, 1)) };
        fresh.push(super::syntax::native_name(&mut rt.host, n));
        inc(st2);
        dec(out);
        unsafe {
            dec(*cell_val(cs_ref));
            *cell_val(cs_ref) = st2;
        }
    }
    let before = rt.elab().m.num_mvars();
    let r = rt.elab().m.mk_binding_vars(&bound, e, o, &fresh);
    let after = rt.elab().m.num_mvars();
    if after > before {
        let ngen = unsafe { ctor_get(*cell_val(cs_ref), 2) };
        let prefix = unsafe { ctor_get(ngen, 0) };
        let first = entered_try!(rt, a[ctx + 1] as O, old, super::nat::<usize>(unsafe { ctor_get(ngen, 1) }, "name generator index out of range"));
        for i in before..after {
            inc(prefix);
            let name = lean_rt::name::mk_name_num(prefix, first + i - before);
            rt.host.hs.binding_mvar_name(i as u32, name);
        }
        entered_try!(rt, a[ctx + 1] as O, old, advance_ngen(rt, cs_ref, (after - before) as u64));
    }
    leave(rt, a[ctx + 1] as O, old, r.as_ref().ok().copied().as_slice())?;
    match r {
        Ok(e) => ok(expr(&mut rt.host, e).into_raw()),
        Err(e) => ex_error(rt, e),
    }
}
fn binder_info(b: u64) -> crate::expr::BI {
    match b {
        0 => crate::expr::BI::Default,
        1 => crate::expr::BI::Implicit,
        2 => crate::expr::BI::StrictImplicit,
        _ => crate::expr::BI::Inst,
    }
}
// `mkLambdaFVars (xs) (e) (usedOnly) (usedLetOnly) (etaReduce) (generalizeNondepLet) (binderInfoForMVars)`.
fn mk_lambda_fvars_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let o = crate::meta::binding::BindingOpts {
        lambda: true, used_only: a[2] != 0, used_let_only: a[3] != 0, eta_reduce: a[4] != 0, generalize_nondep: a[5] != 0,
        mvar_bi: binder_info(a[6]),
    };
    binding(rt, a, o, 7)
}
// `mkForallFVars (xs) (e) (usedOnly) (usedLetOnly) (generalizeNondepLet) (binderInfoForMVars)`.
fn mk_forall_fvars_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let o = crate::meta::binding::BindingOpts {
        lambda: false, used_only: a[2] != 0, used_let_only: a[3] != 0, eta_reduce: false, generalize_nondep: a[4] != 0,
        mvar_bi: binder_info(a[5]),
    };
    binding(rt, a, o, 6)
}

/// `Match.getEquationsForImpl (matchDeclName)` and the Meta and Core contexts and states: the native elaborator's
/// equations and splitter of the matcher, realized on demand as Lean's, as Lean's `MatchEqns`.
fn get_match_equations_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let old = enter_independent(rt, a[1] as O, a[2] as O, a[3] as O)?;
    let n = super::syntax::native_name(&mut rt.host, a[0] as O);
    // `match_eqns` is the `realizeConst` keyed on the splitter.
    let r = entered_try!(rt, a[2] as O, old, super::reserved::realize(rt, a[3] as O, a[4] as O, |e| e.match_eqns(n)));
    leave(rt, a[2] as O, old, &[])?;
    let eqns = match r {
        Ok(x) => x,
        Err(e) => return ex_error(rt, e),
    };
    let info = super::records::matcher_info(rt, &eqns.splitter_info)?;
    let names: Vec<O> = eqns.eqn_names.iter().map(|&x| super::syntax::lean_name(&mut rt.host, x)).collect();
    let names = lean_rt::prims::array::mk_array(&names);
    let splitter = super::syntax::lean_name(&mut rt.host, eqns.splitter);
    let f = rt.find_str("Leap.matchEqnsOf").expect("Leap.matchEqnsOf");
    let value = rt.call(f, &[names as u64, splitter as u64, info as u64])? as O;
    ok(value)
}

/// `mkAppM (constName) (xs)` and `mkAppM' (f) (xs)` with the Meta and Core contexts and states: the engine's
/// application builder (`Elab::mk_app_m_built`), in the environment of Lean code's Core state. The application is
/// Lean code's own objects where unification left an argument (or `mkAppM'`'s head) as it was, as Lean's
/// `mkAppN f args` keeps them.
fn mk_app_m_with<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], by_name: bool) -> R<u64> {
    let old = enter(rt, a[2] as O, a[3] as O, a[4] as O, a[5] as O)?;
    let lean_xs = a[1] as O;
    let xs: Vec<Expr> = {
        let n = unsafe { array_size(lean_xs) };
        let mut v = Vec::with_capacity(n);
        for i in 0..n {
            v.push(entered_try!(rt, a[3] as O, old, to_expr_here(rt, unsafe { Ref::from_raw(array_get(lean_xs, i)).cast() })));
        }
        v
    };
    let head = if by_name {
        Err(super::syntax::native_name(&mut rt.host, a[0] as O))
    } else {
        Ok(entered_try!(rt, a[3] as O, old, to_expr_here(rt, unsafe { Ref::from_raw(a[0] as O).cast() })))
    };
    let env = unsafe { ctor_get(*cell_val(a[5] as O), 0) };
    let fresh0 = rt.elab().app_builder_fresh;
    let r = super::overlay::with(rt, env, |rt| {
        let e = rt.elab();
        Ok(match head {
            Err(c) => e.mk_app_m_built(c, &xs),
            Ok(f) => e.mk_app_m_term_built(f, &xs),
        })
    });
    let r = entered_try!(rt, a[3] as O, old, r);
    let drawn = rt.elab().app_builder_fresh - fresh0;
    entered_try!(rt, a[3] as O, old, advance_ngen(rt, a[5] as O, drawn));
    let built = match engine_err(rt, r) {
        Ok(b) => b,
        Err(e) => {
            leave(rt, a[3] as O, old, &[])?;
            return e;
        }
    };
    let app = rt.elab().m.st().apps(built.head, &built.args);
    leave(rt, a[3] as O, old, &[app])?;
    let lean_head = match head {
        Ok(f) if f == built.head => { inc(a[0] as O); a[0] as O }
        _ => expr(&mut rt.host, built.head).into_raw(),
    };
    let objs: Vec<O> = built.args.iter().zip(&built.from).map(|(&x, from)| match from {
        Some(k) if xs[*k] == x => unsafe { let o = array_get(lean_xs, *k); inc(o); o },
        _ => expr(&mut rt.host, x).into_raw(),
    }).collect();
    let arr = lean_rt::prims::array::mk_array(&objs);
    let out = mk_app_n_in(rt, &[lean_head as u64, arr as u64]);
    dec(arr);
    dec(lean_head);
    ok(out? as O)
}

fn mk_app_m_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    mk_app_m_with(rt, a, true)
}

fn mk_app_m_term_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    mk_app_m_with(rt, a, false)
}

/// `setComputedFields (computedFields)` with the Meta and Core contexts and states: the native port
/// (`Elab::lean_computed_fields`) in the environment of Lean code's Core state, whose constants Lean code's
/// environment has from then on, as Lean's `addDecl`s put them there.
fn set_computed_fields_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    if !(rt.host.command && rt.host.realizing.is_empty()) {
        return meta_error(rt, "setComputedFields from Lean code outside a command elaborator");
    }
    let old = enter_elaborator(rt, a[1] as O, a[2] as O, a[3] as O, a[4] as O)?;
    if let Err(e) = entered_try!(rt, a[2] as O, old, commit_command_aux(rt, a[3] as O, a[4] as O)) {
        leave(rt, a[2] as O, old, &[])?;
        return ex_error(rt, e);
    }
    let arr = a[0] as O;
    let env = unsafe { ctor_get(*cell_val(a[4] as O), 0) };
    let get_inline = rt.find_str("Lean.Compiler.getInlineAttribute?").expect("Lean.Compiler.getInlineAttribute?");
    let mut blocks = Vec::new();
    let mut inlines = rustc_hash::FxHashMap::default();
    for i in 0..unsafe { array_size(arr) } {
        let pair = unsafe { array_get(arr, i) };
        let ind = super::syntax::native_name(&mut rt.host, unsafe { ctor_get(pair, 0) });
        let fs = unsafe { ctor_get(pair, 1) };
        let mut fields = Vec::with_capacity(unsafe { array_size(fs) });
        for k in 0..unsafe { array_size(fs) } {
            let name = unsafe { array_get(fs, k) };
            let field = super::syntax::native_name(&mut rt.host, name);
            // The fields' definitions can already have attributes in this Lean command's environment.
            let inline = entered_try!(rt, a[2] as O, old, rt.call_borrowing(get_inline, &[env as u64, name as u64])) as O;
            if !is_scalar(inline) {
                inlines.insert(field, unbx(unsafe { ctor_get(inline, 0) }) as u8);
            }
            dec(inline);
            fields.push(field);
        }
        blocks.push((ind, fields));
    }
    let before = rt.elab().effects.consts.len();
    let r = entered_try!(rt, a[2] as O, old, for_core_state(rt, a[4] as O, |rt| super::overlay::with(rt, env, |rt| Ok(rt.elab().lean_computed_fields(&blocks, &inlines)))).and_then(|r| r));
    let names: Vec<crate::name::Name> = rt.elab().effects.consts[before..].iter().map(|c| c.name).collect();
    super::env::added_constants(rt, &names, a[4] as O);
    if let Err(e) = engine_err(rt, r) {
        leave(rt, a[2] as O, old, &[])?;
        return e;
    }
    leave(rt, a[2] as O, old, &[])?;
    ok(bx(0))
}

/// `mkAuxTheorem (type) (value) (zetaDelta) (kind?) (cache)` and the Meta context and state: the elaborator's
/// auxiliary lemma of the closure of `value : type`, named, made private or public and taken from the module's cache
/// as the native tactics' are, applied to what it closes over.
fn mk_aux_theorem_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let old = enter_independent(rt, a[5] as O, a[6] as O, a[7] as O)?;
    let ty = entered_try!(rt, a[6] as O, old, to_expr_here(rt, unsafe { Ref::from_raw(a[0] as O).cast() }));
    let value = entered_try!(rt, a[6] as O, old, to_expr_here(rt, unsafe { Ref::from_raw(a[1] as O).cast() }));
    let kind = match a[3] as O {
        k if is_scalar(k) => "_proof".to_string(),
        k => {
            let n = super::syntax::native_name(&mut rt.host, unsafe { ctor_get(k, 0) });
            rt.elab().m.st_ref().names.display(n).to_string()
        }
    };
    entered_try!(rt, a[6] as O, old, decl_ngen_from_core(&mut rt.host, a[8] as O));
    let env = unsafe { ctor_get(*cell_val(a[8] as O), 0) };
    // Marked in the caller's environment, after what it went back from left (`for_core_state`).
    let (r, before) = entered_try!(rt, a[6] as O, old, for_core_state(rt, a[8] as O, |rt| {
        let e = rt.elab();
        let before = e.aux_decls.len();
        let exporting = e.replace_exporting(super::env::exporting(env));
        let base = e.aux_name_base;
        let r = e.mk_aux_theorem_kind(ty, value, a[2] & 1 != 0, &kind, base, a[4] & 1 != 0);
        e.set_exporting(exporting);
        (r, before)
    }));
    let names: Vec<crate::name::Name> = rt.elab().aux_decls[before..].iter().map(|d| d.name).collect();
    decl_ngen_to_core(&mut rt.host, a[8] as O);
    super::env::added_constants(rt, &names, a[8] as O);
    let r = match engine_err(rt, r) {
        Ok(r) => r,
        Err(e) => {
            leave(rt, a[6] as O, old, &[])?;
            return e;
        }
    };
    leave(rt, a[6] as O, old, &[r])?;
    ok(expr(&mut rt.host, r).into_raw())
}

/// `Match.Extension.getMatcherInfo? (env) (declName)`: Lean's, and for a matcher the native elaborator made in a
/// declaration replay, whose extension states do not take the module's records (`log_record`), the native one: Lean
/// code sees it, as Lean's matcher creation adds it at once.
fn matcher_info_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let r = rt.fallback(a)? as O;
    if !is_scalar(r) || super::file_build() {
        return Ok(r as u64);
    }
    let n = super::syntax::native_name(&mut rt.host, a[1] as O);
    let e = rt.elab();
    let Some(mi) = e.m.info().matchers.get(&n).cloned() else { return Ok(r as u64) };
    let info = super::records::matcher_info(rt, &mi)?;
    unsafe {
        let some = alloc_ctor(1, 1, 0);
        ctor_set(some, 0, info);
        Ok(some as u64)
    }
}

lean_rt::prim! {
    /// Lean's match-equation query also sees equations realized by the native matcher compiler.
    fn is_match_eqn_theorem[C: Core](rt: H<C>, env: Obj, name: Obj) -> u8 {
        let n = super::syntax::native_name(&mut rt.host, name.borrow().raw());
        if rt.elab().is_match_eqn_theorem(n) {
            return Ok(1);
        }
        let f = rt.current();
        Ok(rt.call_ir(f, &[env.into_raw() as u64, name.into_raw() as u64])? as u8)
    }
}

lean_rt::prim! {
    /// Memoize `getReducibilityStatusCore (env) (declName)` in the caller's environment.
    fn reducibility_status[C: Core](rt: H<C>, env: Obj, name: Obj) -> u8 {
        rt.host.reducibility.at(env.borrow().raw());
        if let Some(&value) = rt.host.reducibility.values.get(&lean_rt::name::NameKey(name.borrow().raw())) {
            return Ok(value as u8);
        }
        let f = rt.current();
        let value = rt.call_ir(f, &[env.into_raw() as u64, name.clone().into_raw() as u64])?;
        rt.host.reducibility.values.insert(lean_rt::name::NameKey(name.into_raw()), value);
        Ok(value as u8)
    }
}

/// Lean's default transparency hierarchy, without rebuilding its monadic branches for each query.
fn can_unfold_default_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let mode = unsafe { *ctor_scalar(a[0] as O, 0, 9) };
    if mode == 0 { return ok(bx(1)); }
    if mode == 4 { return ok(bx(0)); }
    let name = unsafe { ctor_get(ctor_get(ctor_get(a[1] as O, 0), 0), 0) };
    let env = unsafe { ctor_get(*cell_val(a[3] as O), 0) };
    let f = match rt.host.reducibility.get_status {
        Some(f) => f,
        None => {
            let n = lean_rt::images::mk_name("Lean.getReducibilityStatusCore");
            let f = rt.find(n).expect("reducibility query");
            dec(n);
            rt.host.reducibility.get_status = Some(f);
            f
        }
    };
    let status = rt.call_borrowing(f, &[env as u64, name as u64])?;
    let result = match mode {
        1 => status != 2,
        2 => status == 0,
        3 => status == 0 || status == 4,
        5 => status == 0 || status == 4 || status == 3,
        _ => return trap("transparency mode"),
    };
    ok(bx(result as usize))
}

/// Projection metadata is immutable for a supplied environment, including negative queries.
fn projection_info_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (env, name) = (a[0] as O, a[1] as O);
    let key = lean_rt::name::NameKey(name);
    rt.host.reducibility.at(env);
    if let Some(&value) = rt.host.reducibility.projections.get(&key) { inc(value); return Ok(value as u64); }
    let value = rt.fallback(a)? as O;
    rt.host.reducibility.at(env);
    inc(name); inc(value);
    rt.host.reducibility.projections.insert(key, value);
    Ok(value as u64)
}

lean_rt::prim! {
    /// `Expr.abstract (e : @&) (xs : @&)`.
    pub(super) fn abstract_[C: Core](rt: H<C>, e: Ref, xs: Ref) -> Obj {
        owned(abstract_in(rt, &[e.raw() as u64, xs.raw() as u64]))
    }
}

lean_rt::prim! {
    /// `Expr.abstractRange (e : @&) (n : @&) (xs : @&)`.
    pub(super) fn abstract_range[C: Core](rt: H<C>, e: Ref, n: Ref, xs: Ref) -> Obj {
        owned(abstract_range_in(rt, &[e.raw() as u64, n.raw() as u64, xs.raw() as u64]))
    }
}

lean_rt::prim! {
    /// `Expr.data (e : @&)`.
    pub(super) fn e_data[C: Core](rt: H<C>, e: Ref) -> u64 {
        e_data_in(rt, &[e.raw() as u64])
    }
}

lean_rt::prim! {
    /// `Expr.dbgToString (e : @&)`.
    pub(super) fn dbg_to_string[C: Core](rt: H<C>, e: Ref<lean_rt::views::Expr>) -> Obj<lean_rt::view::Str> {
        terms::debug::to_string(rt, e)
    }
}

lean_rt::prim! {
    /// `Expr.equal (a : @&) (b : @&)`.
    pub(super) fn equal[C: Core](rt: H<C>, x: Ref, y: Ref) -> u8 {
        equal_in(rt, &[x.raw() as u64, y.raw() as u64]).map(|r| r as u8)
    }
}

lean_rt::prim! {
    /// `Expr.eqv (a : @&) (b : @&)`.
    pub(super) fn eqv[C: Core](rt: H<C>, x: Ref, y: Ref) -> u8 {
        eqv_in(rt, &[x.raw() as u64, y.raw() as u64]).map(|r| r as u8)
    }
}

lean_rt::prim! {
    /// `Expr.findExtImpl? (p : @&) (e : @&)`.
    pub(super) fn find_ext[C: Core](rt: H<C>, p: Ref, e: Ref) -> Obj {
        owned(find_ext_in(rt, &[p.raw() as u64, e.raw() as u64]))
    }
}

lean_rt::prim! {
    /// `Expr.findImpl? (p : @&) (e : @&)`.
    pub(super) fn find[C: Core](rt: H<C>, p: Ref, e: Ref) -> Obj {
        owned(find_in(rt, &[p.raw() as u64, e.raw() as u64]))
    }
}

lean_rt::prim! {
    /// `Expr.hasLooseBVar (e : @&) (bvarIdx : @&)`.
    pub(super) fn has_loose_bvar[C: Core](rt: H<C>, e: Ref, i: Ref) -> u8 {
        has_loose_bvar_in(rt, &[e.raw() as u64, i.raw() as u64]).map(|r| r as u8)
    }
}

lean_rt::prim! {
    /// `Expr.instantiate (e : @&) (subst : @&)`.
    pub(super) fn instantiate[C: Core](rt: H<C>, e: Ref, subst: Ref) -> Obj {
        owned(instantiate_in(rt, &[e.raw() as u64, subst.raw() as u64]))
    }
}

lean_rt::prim! {
    /// `Expr.instantiate1 (e : @&) (subst : @&)`.
    pub(super) fn instantiate1[C: Core](rt: H<C>, e: Ref, subst: Ref) -> Obj {
        owned(instantiate1_in(rt, &[e.raw() as u64, subst.raw() as u64]))
    }
}

lean_rt::prim! {
    /// `Expr.instantiateRange (e : @&) (beginIdx endIdx : @&) (subst : @&)`.
    pub(super) fn instantiate_range[C: Core](rt: H<C>, e: Ref, begin: Ref, end: Ref, subst: Ref) -> Obj {
        owned(instantiate_range_in(rt, &[e.raw() as u64, begin.raw() as u64, end.raw() as u64, subst.raw() as u64]))
    }
}

lean_rt::prim! {
    /// `Expr.instantiateRev (e : @&) (subst : @&)`.
    pub(super) fn instantiate_rev[C: Core](rt: H<C>, e: Ref, subst: Ref) -> Obj {
        owned(instantiate_rev_in(rt, &[e.raw() as u64, subst.raw() as u64]))
    }
}

lean_rt::prim! {
    /// `Expr.instantiateRevRange (e : @&) (beginIdx endIdx : @&) (subst : @&)`.
    pub(super) fn instantiate_rev_range[C: Core](rt: H<C>, e: Ref, begin: Ref, end: Ref, subst: Ref) -> Obj {
        owned(instantiate_rev_range_in(rt, &[e.raw() as u64, begin.raw() as u64, end.raw() as u64, subst.raw() as u64]))
    }
}

lean_rt::prim! {
    /// `Expr.liftLooseBVars (e : @&) (s d : @&)`.
    pub(super) fn lift_loose[C: Core](rt: H<C>, e: Ref, s: Ref, d: Ref) -> Obj {
        owned(lift_loose_in(rt, &[e.raw() as u64, s.raw() as u64, d.raw() as u64]))
    }
}

lean_rt::prim! {
    /// `Expr.lowerLooseBVars (e : @&) (s d : @&)`.
    pub(super) fn lower_loose[C: Core](rt: H<C>, e: Ref, s: Ref, d: Ref) -> Obj {
        owned(lower_loose_in(rt, &[e.raw() as u64, s.raw() as u64, d.raw() as u64]))
    }
}

lean_rt::prim! {
    /// `Expr.lt (a : @&) (b : @&)`.
    pub(super) fn expr_lt[C: Core](rt: H<C>, x: Ref, y: Ref) -> u8 {
        expr_lt_in(rt, &[x.raw() as u64, y.raw() as u64]).map(|r| r as u8)
    }
}

lean_rt::prim! {
    /// `Expr.mkAppData (fData) (aData)`.
    pub(super) fn mk_app_data[C: Core](rt: H<C>, f: u64, x: u64) -> u64 {
        mk_app_data_in(rt, &[f as u64, x as u64])
    }
}

lean_rt::prim! {
    /// `Expr.mkData (h) (looseBVarRange) (approxDepth) (hasFVar hasExprMVar hasLevelMVar hasLevelParam)`.
    pub(super) fn mk_data[C: Core](rt: H<C>, h: u64, range: Obj, depth: u32, fvar: u8, mvar: u8, lmvar: u8, param: u8) -> u64 {
        mk_data_in(rt, &[h as u64, range.borrow().raw() as u64, depth as u64, fvar as u64, mvar as u64, lmvar as u64, param as u64])
    }
}

lean_rt::prim! {
    /// `Expr.quickLt (a : @&) (b : @&)`.
    pub(super) fn expr_quick_lt[C: Core](rt: H<C>, x: Ref, y: Ref) -> u8 {
        expr_quick_lt_in(rt, &[x.raw() as u64, y.raw() as u64]).map(|r| r as u8)
    }
}

lean_rt::prim! {
    /// `Expr.replaceImpl (f? : @&) (e : @&)`.
    pub(super) fn replace[C: Core](rt: H<C>, f: Ref, e: Ref) -> Obj {
        owned(replace_in(rt, &[f.raw() as u64, e.raw() as u64]))
    }
}

lean_rt::prim! {
    /// `Level.beq (a : @&) (b : @&)`.
    pub(super) fn level_beq[C: Core](rt: H<C>, x: Ref, y: Ref) -> u8 {
        level_beq_in(rt, &[x.raw() as u64, y.raw() as u64]).map(|r| r as u8)
    }
}

lean_rt::prim! {
    /// `Level.mkData (h) (depth) (hasMVar hasParam)`.
    pub(super) fn level_mk_data[C: Core](rt: H<C>, h: u64, depth: Obj, mvar: u8, param: u8) -> u64 {
        level_mk_data_in(rt, &[h as u64, depth.borrow().raw() as u64, mvar as u64, param as u64])
    }
}

lean_rt::prim! {
    /// `inferType (e)` in `MetaM`.
    pub(super) fn infer_type[C: Core](rt: H<C>, e: Obj, ctx: Obj, sref: Obj, cctx: Obj, csref: Obj, _w: Erased) -> Obj {
        in_core_environment(rt, csref.borrow().raw(), &[e.borrow().raw() as u64, ctx.borrow().raw() as u64, sref.borrow().raw() as u64, cctx.borrow().raw() as u64, csref.borrow().raw() as u64, bx(0) as u64], infer_type_in)
    }
}

lean_rt::prim! {
    /// `isExprDefEqAux (t s)` in `MetaM`.
    pub(super) fn is_def_eq[C: Core](rt: H<C>, t: Obj, s: Obj, ctx: Obj, sref: Obj, cctx: Obj, csref: Obj, _w: Erased) -> Obj {
        in_core_environment(rt, csref.borrow().raw(), &[t.borrow().raw() as u64, s.borrow().raw() as u64, ctx.borrow().raw() as u64, sref.borrow().raw() as u64, cctx.borrow().raw() as u64, csref.borrow().raw() as u64, bx(0) as u64], is_def_eq_in)
    }
}

lean_rt::prim! {
    /// `isLevelDefEqAux (u v)` in `MetaM`.
    pub(super) fn is_level_def_eq[C: Core](rt: H<C>, u: Obj, v: Obj, ctx: Obj, sref: Obj, cctx: Obj, csref: Obj, _w: Erased) -> Obj {
        in_core_environment(rt, csref.borrow().raw(), &[u.borrow().raw() as u64, v.borrow().raw() as u64, ctx.borrow().raw() as u64, sref.borrow().raw() as u64, cctx.borrow().raw() as u64, csref.borrow().raw() as u64, bx(0) as u64], is_level_def_eq_in)
    }
}

lean_rt::prim! {
    /// `synthPending (mvarId)` in `MetaM`.
    pub(super) fn synth_pending[C: Core](rt: H<C>, mvar: Obj, ctx: Obj, sref: Obj, cctx: Obj, csref: Obj, _w: Erased) -> Obj {
        in_core_environment(rt, csref.borrow().raw(), &[mvar.borrow().raw() as u64, ctx.borrow().raw() as u64, sref.borrow().raw() as u64, cctx.borrow().raw() as u64, csref.borrow().raw() as u64, bx(0) as u64], synth_pending_in)
    }
}

lean_rt::prim! {
    /// `whnf (e)` in `MetaM`.
    pub(super) fn whnf[C: Core](rt: H<C>, e: Obj, ctx: Obj, sref: Obj, cctx: Obj, csref: Obj, _w: Erased) -> Obj {
        in_core_environment(rt, csref.borrow().raw(), &[e.borrow().raw() as u64, ctx.borrow().raw() as u64, sref.borrow().raw() as u64, cctx.borrow().raw() as u64, csref.borrow().raw() as u64, bx(0) as u64], whnf_in)
    }
}

lean_rt::prim! {
    /// `instantiateExprMVarsImp (mctx) (e)`.
    pub(super) fn instantiate_mvars[C: Core](rt: H<C>, mctx: Obj, e: Obj) -> Obj {
        owned(instantiate_mvars_in(rt, &[mctx.borrow().raw() as u64, e.borrow().raw() as u64]))
    }
}

lean_rt::prim! {
    /// `instantiateLevelMVarsImp (mctx) (l)`.
    pub(super) fn instantiate_lmvars[C: Core](rt: H<C>, mctx: Obj, l: Obj) -> Obj {
        owned(instantiate_lmvars_in(rt, &[mctx.borrow().raw() as u64, l.borrow().raw() as u64]))
    }
}

lean_rt::prim! {
    /// `Leap.termStateRoot (r : @&)`.
    fn term_state_root[C: Core](rt: H<C>, r: Ref, _w: Erased) -> Obj {
        owned(term_state_root_in(rt, &[r.raw() as u64, bx(0) as u64]))
    }
}

lean_rt::prim! {
    /// `Match.Extension.getMatcherInfo? (env) (declName)`.
    fn matcher_info[C: Core](rt: H<C>, env: Obj, name: Obj) -> Obj {
        owned(matcher_info_in(rt, &[env.borrow().raw() as u64, name.borrow().raw() as u64]))
    }
}

lean_rt::prim! {
    /// `Environment.getProjectionFnInfo? (env) (projName)`.
    fn projection_info[C: Core](rt: H<C>, env: Obj, name: Obj) -> Obj {
        owned(projection_info_in(rt, &[env.borrow().raw() as u64, name.borrow().raw() as u64]))
    }
}

lean_rt::prim! {
    /// `Core.checkSystem (moduleName)` in `CoreM`.
    fn check_system_prim[C: Core](rt: H<C>, module: Obj, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        owned(check_system(rt, &[module.borrow().raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64]))
    }
}

lean_rt::prim! {
    /// `whnfD`, `whnfR` and `whnfI` (e) in `MetaM`.
    fn whnf_fixed[C: Core, const MODE: u8](rt: H<C>, e: Obj, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        in_core_environment(rt, csref.raw(), &[e.borrow().raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], whnf_fixed_in::<C, MODE>)
    }
}

lean_rt::prim! {
    /// `getUnfoldableConst? (constName)` in `MetaM`.
    fn get_unfoldable_const[C: Core](rt: H<C>, name: Obj, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        in_core_environment(rt, csref.raw(), &[name.borrow().raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], get_unfoldable_const_in)
    }
}

lean_rt::prim! {
    /// `getUnfoldableConstNoEx? (constName)` in `MetaM`.
    fn get_unfoldable_const_no_ex[C: Core](rt: H<C>, name: Obj, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        in_core_environment(rt, csref.raw(), &[name.borrow().raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], get_unfoldable_const_no_ex_in)
    }
}

lean_rt::prim! {
    /// `whnfCore (e)` and `whnfCore.go (e)` in `MetaM`.
    fn whnf_core[C: Core](rt: H<C>, e: Obj, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        in_core_environment(rt, csref.raw(), &[e.borrow().raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], whnf_core_in)
    }
}

lean_rt::prim! {
    /// `whnfEasyCases (e) (k)` in `MetaM`.
    fn whnf_easy_cases[C: Core](rt: H<C>, e: Obj, k: Obj, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        in_core_environment(rt, csref.raw(), &[e.borrow().raw() as u64, k.borrow().raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], whnf_easy_cases_in)
    }
}

lean_rt::prim! {
    /// `Match.getEquationsForImpl (matchDeclName)` in `MetaM`.
    fn get_match_equations[C: Core](rt: H<C>, name: Obj, ctx: Obj, sref: Obj, cctx: Obj, csref: Obj, _w: Erased) -> Obj {
        in_core_environment(rt, csref.borrow().raw(), &[name.borrow().raw() as u64, ctx.borrow().raw() as u64, sref.borrow().raw() as u64, cctx.borrow().raw() as u64, csref.borrow().raw() as u64, bx(0) as u64], get_match_equations_in)
    }
}

lean_rt::prim! {
    /// `canUnfoldDefault (cfg : @&) (info : @&)` in `CoreM`.
    fn can_unfold_default[C: Core](rt: H<C>, cfg: Ref, info: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        in_core_environment(rt, csref.raw(), &[cfg.raw() as u64, info.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], can_unfold_default_in)
    }
}

lean_rt::prim! {
    /// `Leap.initHeartbeats : BaseIO Nat`.
    fn init_heartbeats[C: Core](rt: H<C>, _w: Erased) -> Obj {
        owned(init_heartbeats_in(rt, &[bx(0) as u64]))
    }
}

lean_rt::prim! {
    /// `Leap.keptFrameOptions (opts : @&) (traces : @&)`.
    fn frame_options[C: Core](rt: H<C>, opts: Ref, traces: Ref) -> Obj {
        owned(frame_options_in(rt, &[opts.raw() as u64, traces.raw() as u64]))
    }
}

lean_rt::prim! {
    /// `Leap.keptKeyedConfig (key)`.
    fn keyed_config[C: Core](rt: H<C>, key: u64) -> Obj {
        owned(keyed_config_in(rt, &[key as u64]))
    }
}

lean_rt::prim! {
    /// `Leap.auxDeclNGen : BaseIO NameGenerator`.
    fn aux_decl_ngen[C: Core](rt: H<C>, _w: Erased) -> Obj {
        owned(aux_decl_ngen_in(rt, &[bx(0) as u64]))
    }
}

lean_rt::prim! {
    /// `Leap.setAuxDeclNGen (g) : BaseIO Unit`.
    fn set_aux_decl_ngen[C: Core](rt: H<C>, g: Obj, _w: Erased) -> Obj {
        owned(set_aux_decl_ngen_in(rt, &[g.borrow().raw() as u64, bx(0) as u64]))
    }
}

lean_rt::prim! {
    /// `inferConstType (c) (us)` in `MetaM`.
    fn infer_const_type[C: Core](rt: H<C>, name: Obj, us: Obj, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        in_core_environment(rt, csref.raw(), &[name.borrow().raw() as u64, us.borrow().raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], infer_const_type_in)
    }
}

lean_rt::prim! {
    /// `synthInstance? (type) (maxResultSize?)` and `synthInstanceCore?` in `MetaM`.
    fn synth_instance[C: Core](rt: H<C>, ty: Obj, max: Obj, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        in_core_environment(rt, csref.raw(), &[ty.borrow().raw() as u64, max.borrow().raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], synth_instance_in)
    }
}

lean_rt::prim! {
    /// `mkAppN (f) (args : @&)`.
    fn mk_app_n[C: Core](rt: H<C>, f: Obj, args: Ref) -> Obj {
        owned(mk_app_n_in(rt, &[f.borrow().raw() as u64, args.raw() as u64]))
    }
}

/// Enter the engine only for a `Core.State` carrying its environment. A separately imported Lean environment
/// uses Lean's own elaborators on the same runtime.
/// `f` with the Lean caller's `Core.State` reference `state` as the one the native elaborator runs in, seeing the
/// module's constants that environment sees (`enter_caller`): what it adds for Lean code is in that caller's
/// environment, as Lean's `addDecl` puts it in the environment of the code calling it.
pub(super) fn for_core_state<C: Core, T>(rt: &mut Rt<H<C>>, state: O, f: impl FnOnce(&mut Rt<H<C>>) -> T) -> R<T> {
    let engine = super::layers::prepare_caller(rt, state)?;
    let view = super::enter_caller(rt, state);
    let records = engine.then(|| super::layers::enter(rt));
    let outer = rt.host.core_state.replace(Some(state));
    let r = f(rt);
    if let Some(records) = records {
        super::layers::leave_into(rt, records, state);
    }
    rt.host.core_state.set(outer);
    super::leave_caller(rt, view);
    Ok(r)
}

fn in_core_environment<C: Core>(rt: &mut Rt<H<C>>, csref: O, args: &[u64], native: impl FnOnce(&mut Rt<H<C>>, &[u64]) -> R<u64>) -> R<Obj> {
    let env = unsafe { ctor_get(*cell_val(csref), 0) };
    if super::env::elaborates_natively(rt, env) {
        owned(native(rt, args))
    } else {
        owned(rt.fallback(args))
    }
}

fn elaborator_in<C: Core>(rt: &mut Rt<H<C>>, csref: Ref, tsref: Ref, args: &[u64], native: impl FnOnce(&mut Rt<H<C>>, &[u64]) -> R<u64>) -> R<Obj> {
    in_core_environment(rt, csref.raw(), args, |rt, args| with_term_state(rt, tsref.raw(), |rt| native(rt, args)))
}

lean_rt::prim! {
    /// `Tactic.evalTactic (stx)` in `TacticM`.
    fn eval_tactic[C: Core](rt: H<C>, stx: Obj, tctx: Ref, tsref: Ref, ttctx: Ref, ttsref: Ref, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        elaborator_in(rt, csref, ttsref, &[stx.borrow().raw() as u64, tctx.raw() as u64, tsref.raw() as u64, ttctx.raw() as u64, ttsref.raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], eval_tactic_in)
    }
}

lean_rt::prim! {
    /// `Term.elabTerm (stx) (expectedType?) (catchExPostpone implicitLambda)` in `TermElabM`.
    fn elab_term[C: Core](rt: H<C>, stx: Obj, expected: Obj, catch: u8, implicit: u8, tctx: Ref, tsref: Ref, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        elaborator_in(rt, csref, tsref, &[stx.borrow().raw() as u64, expected.borrow().raw() as u64, catch as u64, implicit as u64, tctx.raw() as u64, tsref.raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], elab_term_in)
    }
}

lean_rt::prim! {
    /// `Term.elabDo (stx) (expectedType?)` in `TermElabM`.
    fn elab_do[C: Core](rt: H<C>, stx: Obj, expected: Obj, tctx: Ref, tsref: Ref, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        elaborator_in(rt, csref, tsref, &[stx.borrow().raw() as u64, expected.borrow().raw() as u64, tctx.raw() as u64, tsref.raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], elab_do_in)
    }
}
lean_rt::prim! {
    /// `Leap.runFixedTerm (id) : Term.FixedTermElab`: the native fixed term elaborator `id` on `(expectedType?)` in
    /// `TermElabM`.
    fn run_fixed_term[C: Core](rt: H<C>, id: Obj, expected: Obj, tctx: Ref, tsref: Ref, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        owned(run_fixed_term_in(rt, &[id.borrow().raw() as u64, expected.borrow().raw() as u64, tctx.raw() as u64, tsref.raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64]))
    }
}

lean_rt::prim! {
    fn run_native_do_action[C: Core](rt: H<C>, id: Obj, reader: Ref, arg: Obj, tctx: Ref, tsref: Ref, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        let args = [id.borrow().raw() as u64, arg.borrow().raw() as u64, tctx.raw() as u64,
            tsref.raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64,
            csref.raw() as u64, bx(0) as u64];
        let id = nat(id.borrow().raw())?;
        owned(run_term_callback(rt, &args, |rt, arg| {
            super::do_handlers::run_native_action(rt, id, reader, arg)
        }))
    }
}

lean_rt::prim! {
    /// `Command.elabCommand (stx)` in `CommandElabM`.
    fn elab_command[C: Core](rt: H<C>, stx: Obj, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        in_core_environment(rt, csref.raw(), &[stx.borrow().raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], |rt, a| {
            elab_command_in(rt, a, CommandEntry::Command)
        })
    }
}

lean_rt::prim! {
    /// `Command.elabDeclaration (stx)` in `CommandElabM`.
    fn elab_declaration[C: Core](rt: H<C>, stx: Obj, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        in_core_environment(rt, csref.raw(), &[stx.borrow().raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], |rt, a| {
            elab_command_in(rt, a, CommandEntry::Declaration)
        })
    }
}

lean_rt::prim! {
    /// `Term.synthesizeSyntheticMVars (postpone) (ignoreStuckTC)` in `TermElabM`.
    fn synthesize[C: Core](rt: H<C>, mode: u8, ignore: u8, tctx: Ref, tsref: Ref, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        let args = [mode as u64, ignore as u64, tctx.raw() as u64, tsref.raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64];
        elaborator_in(rt, csref, tsref, &args, |rt, args| synthesize_in(rt, &args[2..], |e| {
            e.synthesize_stuck_tc(postpone(mode as u64), ignore & 1 != 0).map(|()| 0)
        }))
    }
}

lean_rt::prim! {
    /// `Term.synthesizeSyntheticMVarsNoPostponing (ignoreStuckTC)` in `TermElabM`.
    fn synthesize_no_postponing[C: Core](rt: H<C>, ignore: u8, tctx: Ref, tsref: Ref, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        let args = [ignore as u64, tctx.raw() as u64, tsref.raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64];
        elaborator_in(rt, csref, tsref, &args, |rt, args| synthesize_in(rt, &args[1..], |e| {
            e.synthesize_stuck_tc(crate::elab::Postpone::No, ignore & 1 != 0).map(|()| 0)
        }))
    }
}

lean_rt::prim! {
    /// `Term.synthesizeUsingDefault` uses the same pending list as `synthesizeSyntheticMVars`.
    fn synthesize_using_default[C: Core](rt: H<C>, tctx: Ref, tsref: Ref, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        let args = [tctx.raw() as u64, tsref.raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64];
        elaborator_in(rt, csref, tsref, &args, |rt, args| synthesize_in(rt, args, |e| {
            e.synthesize_using_default_pub().map(usize::from)
        }))
    }
}

lean_rt::prim! {
    /// `Term.registerMVarErrorInfo (info)` in `TermElabM`.
    fn register_mvar_error_info[C: Core](rt: H<C>, info: Obj<TermMVarErrorInfo>, _tctx: Ref, tsref: Ref, _ctx: Ref, _sref: Ref, _cctx: Ref, _csref: Ref, _w: Erased) -> Obj {
        owned(register_in(rt, tsref.raw(), |rt| super::LeanRegistration::mvar_error(rt, info.borrow())))
    }
}

lean_rt::prim! {
    /// `Term.registerMVarErrorInfo._redArg (info) (tsref : @&)`.
    fn register_mvar_error_info_red[C: Core](rt: H<C>, info: Obj<TermMVarErrorInfo>, tsref: Ref, _w: Erased) -> Obj {
        owned(register_in(rt, tsref.raw(), |rt| super::LeanRegistration::mvar_error(rt, info.borrow())))
    }
}

lean_rt::prim! {
    /// `Term.registerMVarArgName (mvarId) (argName)` in `TermElabM`.
    fn register_mvar_arg_name[C: Core](rt: H<C>, id: Obj<lean::MVarId>, name: Obj<lean::Name>, _tctx: Ref, tsref: Ref, _ctx: Ref, _sref: Ref, _cctx: Ref, _csref: Ref, _w: Erased) -> Obj {
        owned(register_in(rt, tsref.raw(), |rt| super::LeanRegistration::arg_name(rt, id.borrow(), name.borrow())))
    }
}

lean_rt::prim! {
    /// `Term.registerMVarArgName._redArg (mvarId) (argName) (tsref : @&)`.
    fn register_mvar_arg_name_red[C: Core](rt: H<C>, id: Obj<lean::MVarId>, name: Obj<lean::Name>, tsref: Ref, _w: Erased) -> Obj {
        owned(register_in(rt, tsref.raw(), |rt| super::LeanRegistration::arg_name(rt, id.borrow(), name.borrow())))
    }
}

lean_rt::prim! {
    /// `Term.registerLevelMVarErrorInfo (info)` in `TermElabM`.
    fn register_level_mvar_error_info[C: Core](rt: H<C>, info: Obj<TermLevelMVarErrorInfo>, _tctx: Ref, tsref: Ref, _ctx: Ref, _sref: Ref, _cctx: Ref, _csref: Ref, _w: Erased) -> Obj {
        owned(register_in(rt, tsref.raw(), |rt| super::LeanRegistration::level(rt, info.borrow())))
    }
}

lean_rt::prim! {
    /// `Term.registerLevelMVarErrorInfo._redArg (info) (tsref : @&)`.
    fn register_level_mvar_error_info_red[C: Core](rt: H<C>, info: Obj<TermLevelMVarErrorInfo>, tsref: Ref, _w: Erased) -> Obj {
        owned(register_in(rt, tsref.raw(), |rt| super::LeanRegistration::level(rt, info.borrow())))
    }
}

lean_rt::prim! {
    /// `Term.logUnassignedUsingErrorInfos (pendingMVarIds : @&) (extraMsg?)` in `TermElabM`.
    fn log_unassigned_using_error_infos[C: Core](rt: H<C>, pending: Ref, extra: Obj, tctx: Ref, tsref: Ref, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        elaborator_in(rt, csref, tsref, &[pending.raw() as u64, extra.borrow().raw() as u64, tctx.raw() as u64, tsref.raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], log_unassigned_using_error_infos_in)
    }
}

lean_rt::prim! {
    /// `Term.logUnassignedLevelMVarsUsingErrorInfos (pendingLevelMVarIds : @&)` in `TermElabM`.
    fn log_unassigned_levels[C: Core](rt: H<C>, pending: Ref, tctx: Ref, tsref: Ref, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        elaborator_in(rt, csref, tsref, &[pending.raw() as u64, tctx.raw() as u64, tsref.raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], log_unassigned_levels_in)
    }
}

lean_rt::prim! {
    /// `mkLambdaFVars (xs : @&) (e) (usedOnly usedLetOnly etaReduce generalizeNondepLet) (binderInfoForMVars)` in `MetaM`.
    fn mk_lambda_fvars[C: Core](rt: H<C>, xs: Ref, e: Obj, used: u8, used_let: u8, eta: u8, nondep: u8, bi: u8, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        in_core_environment(rt, csref.raw(), &[xs.raw() as u64, e.borrow().raw() as u64, used as u64, used_let as u64, eta as u64, nondep as u64, bi as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], mk_lambda_fvars_in)
    }
}

lean_rt::prim! {
    /// `mkForallFVars (xs : @&) (e) (usedOnly usedLetOnly generalizeNondepLet) (binderInfoForMVars)` in `MetaM`.
    fn mk_forall_fvars[C: Core](rt: H<C>, xs: Ref, e: Obj, used: u8, used_let: u8, nondep: u8, bi: u8, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        in_core_environment(rt, csref.raw(), &[xs.raw() as u64, e.borrow().raw() as u64, used as u64, used_let as u64, nondep as u64, bi as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], mk_forall_fvars_in)
    }
}

lean_rt::prim! {
    /// `mkAuxTheorem (type) (value) (zetaDelta) (kind?) (cache)` in `MetaM`.
    fn mk_aux_theorem[C: Core](rt: H<C>, ty: Obj, value: Obj, zeta: u8, kind: Obj, cache: u8, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        in_core_environment(rt, csref.raw(), &[ty.borrow().raw() as u64, value.borrow().raw() as u64, zeta as u64, kind.borrow().raw() as u64, cache as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], mk_aux_theorem_in)
    }
}

lean_rt::prim! {
    /// `mkAppM (constName) (xs)` in `MetaM`.
    fn mk_app_m[C: Core](rt: H<C>, name: Obj, xs: Obj, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        in_core_environment(rt, csref.raw(), &[name.borrow().raw() as u64, xs.borrow().raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], mk_app_m_in)
    }
}

lean_rt::prim! {
    /// `mkAppM' (f) (xs)` in `MetaM`.
    fn mk_app_m_term[C: Core](rt: H<C>, f: Obj, xs: Obj, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        in_core_environment(rt, csref.raw(), &[f.borrow().raw() as u64, xs.borrow().raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], mk_app_m_term_in)
    }
}

lean_rt::prim! {
    /// `ComputedFields.setComputedFields (computedFields)` in `MetaM`.
    fn set_computed_fields[C: Core](rt: H<C>, fields: Obj, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        in_core_environment(rt, csref.raw(), &[fields.borrow().raw() as u64, ctx.raw() as u64, sref.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64], set_computed_fields_in)
    }
}

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_specialized("Lean.MessageData.formatAux", super::messages::format_message::<C>);
    rt.over_typed("Leap.termStateRoot", term_state_root::<C>());
    rt.over_typed("Lean.Meta.Match.Extension.getMatcherInfo?", matcher_info::<C>());
    if super::file_build() { rt.over_typed("Lean.Environment.getProjectionFnInfo?", projection_info::<C>()); }
    rt.over_typed("Lean.Core.checkSystem", check_system_prim::<C>());
    // Its body serves each arity it is called at.
    rt.over("Lean.FVarId.getType", fvar_type, Own::Borrow);
    rt.over("Lean.FVarId.getType._redArg", fvar_type, Own::Borrow);
    for imp in ["withSynthesizeImp", "withSynthesizeLightImp"] {
        for variant in ["", "._redArg"] {
            rt.over(&format!("_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.{imp}{variant}"), with_synthesis_scope, Own::Borrow);
        }
    }
    for variant in ["", "._redArg"] {
        rt.over(&format!("Lean.Elab.Term.saveState{variant}"), term_save_state, Own::Borrow);
    }
    rt.over("Lean.Elab.Term.SavedState.restore", term_saved_state_restore, Own::Borrow);
    terms::register(rt);
    let ps: &[(&str, Typed<H<C>>)] = &[
        ("Lean.Meta.whnfD", whnf_fixed::<C, 1>()),
        ("Lean.Meta.whnfR", whnf_fixed::<C, 2>()),
        ("Lean.Meta.whnfI", whnf_fixed::<C, 3>()),
        ("Lean.Meta.getUnfoldableConst?", get_unfoldable_const::<C>()),
        ("Lean.Meta.getUnfoldableConstNoEx?", get_unfoldable_const_no_ex::<C>()),
        ("Lean.Meta.whnfCore", whnf_core::<C>()),
        ("_private.Lean.Meta.WHNF.0.Lean.Meta.whnfCore.go", whnf_core::<C>()),
        ("Lean.Meta.whnfEasyCases", whnf_easy_cases::<C>()),
        ("Lean.Meta.Match.getEquationsForImpl", get_match_equations::<C>()),
        ("Lean.Meta.Match.isMatchEqnTheorem", is_match_eqn_theorem::<C>()),
        ("Lean.getReducibilityStatusCore", reducibility_status::<C>()),
        ("Lean.Meta.canUnfoldDefault", can_unfold_default::<C>()),
        ("Leap.initHeartbeats", init_heartbeats::<C>()),
        ("Leap.suppressElabErrors", suppress_elab_errors::<C>()),
        ("Leap.keptFrameOptions", frame_options::<C>()),
        ("Leap.keptKeyedConfig", keyed_config::<C>()),
        ("Leap.auxDeclNGen", aux_decl_ngen::<C>()),
        ("Leap.setAuxDeclNGen", set_aux_decl_ngen::<C>()),
        ("Leap.currentMessages", super::messages::current_prim::<C>()),
        ("Leap.commitMessages", super::messages::commit_prim::<C>()),
        ("Leap.currentSnapshotTasks", super::messages::current_snapshot_tasks_prim::<C>()),
        ("Leap.commitSnapshotTasks", super::messages::commit_snapshot_tasks_prim::<C>()),
        ("Leap.renderCapturedMessage", super::messages::render_captured_prim::<C>()),
        ("_private.Lean.Meta.InferType.0.Lean.Meta.inferConstType", infer_const_type::<C>()),
        ("Lean.Meta.synthInstance?", synth_instance::<C>()),
        ("Lean.Meta.synthInstanceCore?", synth_instance::<C>()),
        ("Lean.mkAppN", mk_app_n::<C>()),
        ("Lean.Elab.Tactic.evalTactic", eval_tactic::<C>()),
        ("Lean.Elab.Term.elabTerm", elab_term::<C>()),
        ("Lean.Elab.Term.elabDo", elab_do::<C>()),
        ("Leap.runFixedTerm", run_fixed_term::<C>()),
        ("Leap.runNativeDoAction", run_native_do_action::<C>()),
        ("Lean.Elab.Command.elabCommand", elab_command::<C>()),
        ("Lean.Elab.Command.elabDeclaration", elab_declaration::<C>()),
        ("Lean.Elab.Term.synthesizeSyntheticMVars", synthesize::<C>()),
        ("Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing", synthesize_no_postponing::<C>()),
        ("_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.synthesizeUsingDefault", synthesize_using_default::<C>()),
        ("Lean.Elab.Term.registerMVarErrorInfo", register_mvar_error_info::<C>()),
        ("Lean.Elab.Term.registerMVarErrorInfo._redArg", register_mvar_error_info_red::<C>()),
        ("Lean.Elab.Term.registerMVarArgName", register_mvar_arg_name::<C>()),
        ("Lean.Elab.Term.registerMVarArgName._redArg", register_mvar_arg_name_red::<C>()),
        ("Lean.Elab.Term.logUnassignedUsingErrorInfos", log_unassigned_using_error_infos::<C>()),
        ("Lean.Elab.Term.registerLevelMVarErrorInfo", register_level_mvar_error_info::<C>()),
        ("Lean.Elab.Term.registerLevelMVarErrorInfo._redArg", register_level_mvar_error_info_red::<C>()),
        ("Lean.Elab.Term.logUnassignedLevelMVarsUsingErrorInfos", log_unassigned_levels::<C>()),
        ("Lean.Meta.mkLambdaFVars", mk_lambda_fvars::<C>()),
        ("Lean.Meta.mkForallFVars", mk_forall_fvars::<C>()),
        ("Lean.Meta.mkAuxTheorem", mk_aux_theorem::<C>()),
        ("Lean.Meta.mkAppM", mk_app_m::<C>()),
        ("Lean.Meta.mkAppM'", mk_app_m_term::<C>()),
        ("Lean.Elab.ComputedFields.setComputedFields", set_computed_fields::<C>()),
    ];
    for &(n, f) in ps {
        rt.over_typed(n, f);
    }
}

#[cfg(test)]
mod expression_tests {
    use super::*;
    use crate::meta::Transparency;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn expression_search_keeps_lean_objects_and_matches_native_views() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            fn predicate<const EXTENDED: bool>(rt: &mut Rt<H<Native>>, a: &[u64]) -> R<u64> {
                let found = matches!(unsafe { arg(a, 0).cast::<lean::Expr>() }.view(rt)?, ExprView::Fvar(_));
                Ok(bx(if EXTENDED { usize::from(!found) } else { usize::from(found) }) as u64)
            }
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let ty = elab.m.st.prop();
            let name = elab.m.st.names.of("x");
            let local = elab.m.push_local(name, ty, None, crate::expr::BI::Default, true);
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let name = lean_rt::images::mk_name("x");
            let raw = rt.call_borrowing(rt.host.hs.expr_ctor[1], &[name as u64]).unwrap() as O;
            let view = expr(&mut rt.host, local).into_raw();
            let mut nodes = vec![raw, view];
            for child in [raw, view] {
                for (tag, args) in [
                    (5, vec![child as u64, child as u64]),
                    (6, vec![name as u64, child as u64, child as u64, 0]),
                    (7, vec![name as u64, child as u64, child as u64, 0]),
                    (8, vec![name as u64, child as u64, child as u64, child as u64, 0]),
                    (10, vec![bx(0) as u64, child as u64]),
                    (11, vec![name as u64, bx(0) as u64, child as u64]),
                ] {
                    nodes.push(rt.call_borrowing(rt.host.hs.expr_ctor[tag], &args).unwrap() as O);
                }
            }
            let missing = lean_rt::images::mk_name("unknown");
            nodes.push(rt.call_borrowing(rt.host.hs.expr_ctor[1], &[missing as u64]).unwrap() as O);
            for (extended, handler) in [(false, predicate::<false> as Prim<H<Native>>), (true, predicate::<true>)] {
                let f = rt.fun_id(lean_rt::images::mk_name(if extended { "testFindExt" } else { "testFind" }));
                rt.fns[f as usize].kind = lean_rt::interp::Kind::Prim(handler, Own::Borrow);
                let p = unsafe { alloc_closure(f as usize, 1, 0) };
                for &e in &nodes {
                    let expected = terms::find(rt, unsafe { Ref::from_raw(e).cast() }, unsafe { Ref::from_raw(p).cast() }, extended).unwrap().into_raw();
                    let expressions = rt.elab().m.st_ref().ex.len();
                    let out = if extended { find_ext_in(rt, &[p as u64, e as u64]) }
                        else { find_in(rt, &[p as u64, e as u64]) }.unwrap() as O;
                    assert_eq!(rt.elab().m.st_ref().ex.len(), expressions);
                    assert_eq!(is_scalar(out), is_scalar(expected));
                    if !is_scalar(out) { assert_eq!(unsafe { ctor_get(out, 0) }, unsafe { ctor_get(expected, 0) }); }
                    dec(out); dec(expected);
                }
                dec(p);
            }
            for e in nodes { dec(e); }
            dec(name); dec(missing);
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn fixed_transparency_queries_match_lean_and_preserve_the_callers_mode() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let ctx_init = super::super::fun(rt, "Lean.Meta.instInhabitedContext");
            let st_init = super::super::fun(rt, "Lean.Meta.instInhabitedState");
            let context = rt.call(ctx_init, &[]).unwrap() as O;
            let state = rt.call(st_init, &[]).unwrap() as O;
            let initial = state::initial(rt, &[]).unwrap();
            let state = unsafe { let s = copy_ctor(state); dec(ctor_get(s, 0)); ctor_set(s, 0, initial.into_raw()); s };
            let reference = unsafe { alloc_cell(REF, state, bx(0)) };
            let prop = elab.m.st.prop();
            let bound = elab.m.st.bvar(0);
            let identity = elab.m.st.lam(crate::name::Name::ANON, crate::expr::BI::Default, prop, bound);
            let beta = elab.m.st.app(identity, prop);
            // `whnf` reads the Core state's environment and the Core context's limits.
            let core_ctx = super::super::metam::testing::core_context(rt, 1000);
            let env = super::super::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
            let core_state = super::super::metam::testing::core_state(rt, env);
            for mode in 0..6 {
                let keyed = unsafe { ctor_get(context, MCTX_CONFIG) };
                let set = rt.host.fns.config_set_transparency;
                let keyed = rt.call_borrowing(set, &[mode, keyed as u64]).unwrap() as O;
                let ctx = unsafe { let c = copy_ctor(context); dec(ctor_get(c, MCTX_CONFIG)); ctor_set(c, MCTX_CONFIG, keyed); c };
                for (name, handler) in [("Lean.Meta.whnfD", whnf_fixed_in::<Native, 1> as Prim<H<Native>>),
                    ("Lean.Meta.whnfR", whnf_fixed_in::<Native, 2>), ("Lean.Meta.whnfI", whnf_fixed_in::<Native, 3>)] {
                    let f = super::super::fun(rt, name);
                    for term in [prop, identity, beta] {
                        let term = expr(&mut rt.host, term).into_raw();
                        let args = [term as u64, ctx as u64, reference as u64, core_ctx.borrow().raw() as u64, core_state.borrow().raw() as u64, 0];
                        for (p, &o) in rt.fns[f as usize].head.as_ref().unwrap().params.iter().zip(&args) {
                            if p.ty.is_obj() && !p.borrow { inc(o as O); }
                        }
                        let expected = rt.call_ir(f, &args).unwrap() as O;
                        let actual = handler(rt, &args).unwrap() as O;
                        unsafe {
                            assert_eq!(tag(expected), 0); assert_eq!(tag(actual), 0);
                            assert!(terms::eq(rt, unsafe { Ref::from_raw(ctor_get(expected, 0)).cast() }, unsafe { Ref::from_raw(ctor_get(actual, 0)).cast() }, false).unwrap());
                            assert_eq!(*ctor_scalar(ctor_get(keyed, 0), 0, 9) as u64, mode);
                            assert_eq!(ctor_get(ctx, MCTX_CONFIG), keyed);
                        }
                        assert_eq!(elab.m.transparency(), Transparency::Default);
                        dec(expected); dec(actual); dec(term);
                    }
                }
                dec(ctx);
            }
            dec(context); dec(reference);
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn searches_retain_the_found_handle_after_the_predicate_consumes_its_argument() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            fn yes(_: &mut Rt<H<Native>>, args: &[u64]) -> R<u64> { dec(args[0] as O); Ok(bx(1) as u64) }
            fn found(_: &mut Rt<H<Native>>, args: &[u64]) -> R<u64> { dec(args[0] as O); Ok(bx(0) as u64) }
            for (name, predicate) in [("search_yes", yes as Prim<H<Native>>), ("search_found", found)] {
                let function = rt.fun_id(lean_rt::images::mk_name(name));
                rt.fns[function as usize].kind = lean_rt::interp::Kind::Prim(predicate, Own::Decl);
            }
            let term = elab.m.st.prop();
            let input = expr(&mut rt.host, term).into_raw();
            for (name, query) in [("search_yes", find_in::<Native> as Prim<H<Native>>), ("search_found", find_ext_in::<Native>)] {
                let function = rt.fun_id(lean_rt::images::mk_name(name));
                let predicate = unsafe { alloc_closure(function as usize, 1, 0) };
                let before = unsafe { ref_count(input) };
                let result = query(rt, &[predicate as u64, input as u64]).unwrap() as O;
                assert_eq!(unsafe { ctor_get(result, 0) }, input);
                dec(result);
                assert_eq!(unsafe { ref_count(input) }, before);
                dec(predicate);
            }
            dec(input);
            rt.host.hs.end_declaration();
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn instantiation_ranges_keep_unchanged_terms_and_check_bounds() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let locals: Vec<_> = ["range.x", "range.y", "range.z"].into_iter().map(|text| {
                let name = lean_rt::images::mk_name(text);
                rt.call(rt.host.hs.expr_ctor[1], &[name as u64]).unwrap() as O
            }).collect();
            for &o in &locals { inc(o); }
            let values = lean_rt::prims::array::mk_array(&locals);
            let zero = elab.m.st.bvar(0);
            let one = elab.m.st.bvar(1);
            let app = elab.m.st.app(one, zero);
            let prop = elab.m.st.prop();
            let bound = elab.m.st.lam(crate::name::Name::ANON, crate::expr::BI::Default, prop, one);
            let closed = elab.m.st.lam(crate::name::Name::ANON, crate::expr::BI::Default, prop, zero);
            for term in [zero, app, bound, closed] {
                let term = expr(&mut rt.host, term).into_raw();
                let range = handles::expr_range(rt, unsafe { Ref::from_raw(term) }).unwrap();
                assert_eq!(range, (handles::expr_data(rt, unsafe { Ref::from_raw(term) }).unwrap() >> 44) as u32);
                for start in 0..=range + 1 {
                    // A shift by nothing, or of the bound variables past the range, keeps the term.
                    for (handler, delta) in [(lift_loose_in::<Native> as Prim<H<Native>>, 0), (lower_loose_in::<Native>, 0), (lift_loose_in::<Native>, 1)] {
                        let result = handler(rt, &[term as u64, bx(start as usize) as u64, bx(delta) as u64]).unwrap() as O;
                        if delta == 0 || start >= range { assert_eq!(result, term); }
                        dec(result);
                    }
                }
                for begin in 0..=locals.len() {
                    for end in begin..=locals.len() {
                        let args = [term as u64, bx(begin) as u64, bx(end) as u64, values as u64];
                        for handler in [instantiate_range_in::<Native> as Prim<H<Native>>, instantiate_rev_range_in::<Native>] {
                            let result = handler(rt, &args).unwrap() as O;
                            if begin == end || term == expr(&mut rt.host, closed).into_raw() { assert_eq!(result, term); }
                            dec(result);
                        }
                    }
                }
            }
            let name = lean_rt::images::mk_name("closedObject");
            let closed_object = rt.call_borrowing(rt.host.hs.expr_ctor[4], &[name as u64, bx(0) as u64]).unwrap() as O;
            dec(name);
            let before = rt.elab().m.st.ex.local_len();
            assert_eq!(has_loose_bvar_in(rt, &[closed_object as u64, bx(0) as u64]).unwrap(), 0);
            for handler in [lift_loose_in::<Native> as Prim<H<Native>>, lower_loose_in::<Native>] {
                let result = handler(rt, &[closed_object as u64, bx(0) as u64, bx(1) as u64]).unwrap() as O;
                assert_eq!(result, closed_object);
                dec(result);
            }
            assert_eq!(rt.elab().m.st.ex.local_len(), before);
            dec(closed_object);
            let closed_local = inst_go(rt, locals[0], &locals[1..], false).unwrap() as O;
            assert_eq!(closed_local, locals[0]);
            dec(closed_local);
            let closed = expr(&mut rt.host, closed).into_raw();
            assert!(instantiate_range_in(rt, &[closed as u64, bx(2) as u64, bx(1) as u64, values as u64]).is_err());
            assert!(instantiate_rev_range_in(rt, &[closed as u64, bx(0) as u64, bx(4) as u64, values as u64]).is_err());
            dec(values);
            for o in locals { dec(o); }
            rt.host.hs.end_declaration();
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn wide_bound_variable_indices_and_shifts_cannot_wrap() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let zero = terms::mk_bvar(rt, 0).unwrap();
            let native_zero = elab.m.st.bvar(0);
            let external_zero = expr(&mut rt.host, native_zero);
            let wide = 1usize << 32;
            let heap = Obj::of_big(num_bigint::BigInt::from(u64::MAX) + 1u32);
            for term in [zero.erase(), external_zero] {
                let value = term.borrow().raw() as u64;
                for index in [bx(wide) as u64, heap.borrow().raw() as u64] {
                    assert_eq!(has_loose_bvar_in(rt, &[value, index]).unwrap(), 0);
                    let lowered = owned(lower_loose_in(rt, &[value, bx(0) as u64, index])).unwrap();
                    assert!(lowered.borrow().same(term.borrow()));
                }
                assert!(lift_loose_in(rt, &[value, bx(0) as u64, bx(wide) as u64]).is_err());
                let boxed = owned(lift_loose_in(rt, &[value, bx(0) as u64, heap.borrow().raw() as u64])).unwrap();
                assert!(boxed.borrow().same(term.borrow()));
                assert!(lift_loose_in(rt, &[value, bx(0) as u64, bx(MAX_BVAR_RANGE as usize) as u64]).is_err());
                let unchanged = owned(lift_loose_in(rt, &[value, bx(wide) as u64, bx(1) as u64])).unwrap();
                assert!(unchanged.borrow().same(term.borrow()));
            }
            let invalid = Obj::ctor(tags::BVAR as u8, [Obj::scalar(wide)], 8);
            unsafe { (ctor_scalar(invalid.borrow().raw(), 1, 0) as *mut u64).write_unaligned(1 << 44); }
            assert!(matches!(handles::to_expr(&mut rt.host, invalid.borrow()), Err(Trap(message)) if message == "too many bound variables"));
            let invalid: Ref<lean::Expr> = unsafe { invalid.borrow().cast() };
            assert!(!terms::has_loose_bvar(rt, invalid, 0).unwrap());
            assert!(terms::lift(rt, invalid, 0, 1).unwrap().borrow().same(invalid));
            rt.host.hs.end_declaration();
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn local_queries_match_lean_for_variables_and_opaque_lets() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let prop = elab.m.st.prop();
            let one = elab.m.st.lv.succ(crate::level::Level(0));
            let ty = elab.m.st.sort(one);
            let mut locals = Vec::new();
            for i in 0..96 {
                let name = elab.m.st.names.of(&format!("locals.x{i}"));
                locals.push(elab.m.push_local(name, ty, if i % 2 == 0 { None } else { Some(prop) }, crate::expr::BI::Default, true));
            }
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let ctx_init = super::super::fun(rt, "Lean.Meta.instInhabitedContext");
            let empty_ctx = rt.call(ctx_init, &[]).unwrap() as O;
            let context = unsafe { copy_ctor(empty_ctx) };
            dec(empty_ctx);
            let lctx = state::lean_lctx(rt, elab.m.lctx()).unwrap();
            unsafe { dec(ctor_get(context, MCTX_LCTX)); ctor_set(context, MCTX_LCTX, lctx.clone().into_raw()); }
            let get_type = super::super::fun(rt, "Lean.FVarId.getType");
            let reduced = super::super::fun(rt, "Lean.FVarId.getType._redArg");
            for f in [get_type, reduced] { rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir; rt.fns[f as usize].host = false; }
            let options = rt.call(rt.host.fns.options_empty, &[]).unwrap() as O;
            let core_ctx = unsafe {
                let cold = alloc_ctor(0, 12, 0);
                for i in 0..12 { ctor_set(cold, i, bx(0)); }
                ctor_set(cold, 2, options);
                let ctx = alloc_ctor(0, 3, 2);
                ctor_set(ctx, 0, cold); ctor_set(ctx, 1, bx(0)); ctor_set(ctx, 2, bx(0));
                *ctor_scalar(ctx, 3, 0) = 0; *ctor_scalar(ctx, 3, 1) = 0;
                ctx
            };
            for e in locals {
                let e = expr(&mut rt.host, e).into_raw();
                let app = rt.call_borrowing(rt.host.hs.expr_ctor[5], &[e as u64, e as u64]).unwrap() as O;
                let ExprView::Fvar(var) = unsafe { Ref::from_raw(e).cast::<lean::Expr>() }.view(rt).unwrap() else { unreachable!("the local") };
                let id = var.fvar_id(rt).unwrap().raw();
                let Some(decl) = local_decl(lctx.borrow().raw(), id).unwrap() else { panic!("local lookup"); };
                assert_eq!(unsafe { ctor_get(decl, 1) }, id);
                for (f, input, handler) in [(get_type, id, fvar_type::<Native> as Prim<H<Native>>)] {
                    let args = [input as u64, context as u64, bx(0) as u64, core_ctx as u64, bx(0) as u64, 0];
                    for (p, &o) in rt.fns[f as usize].head.as_ref().unwrap().params.iter().zip(&args) { if p.ty.is_obj() && !p.borrow { inc(o as O); } }
                    let expected = rt.call_ir(f, &args).unwrap() as O;
                    let actual = handler(rt, &args).unwrap() as O;
                    unsafe {
                        assert_eq!(tag(expected), 0);
                        assert_eq!(tag(actual), 0);
                        assert!(terms::eq(rt, unsafe { Ref::from_raw(ctor_get(expected, 0)).cast() }, unsafe { Ref::from_raw(ctor_get(actual, 0)).cast() }, false).unwrap());
                    }
                    dec(expected); dec(actual);
                }
                dec(app); dec(e);
            }
            dec(core_ctx); dec(context);
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn system_check_matches_lean_at_heartbeat_boundaries_and_cancellation() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let f = rt.host.fns.check_system;
            let token_new = super::super::fun(rt, "IO.CancelToken.new");
            let token_set = super::super::fun(rt, "IO.CancelToken.set");
            let module = lean_rt::obj::mk_string("transform");
            let options = rt.call(rt.host.fns.options_empty, &[]).unwrap() as O;
            let saved_beats = lean_rt::obj::heartbeats();
            unsafe {
                let cold = alloc_ctor(0, 12, 0);
                for i in 0..12 { ctor_set(cold, i, bx(0)); }
                ctor_set(cold, 2, options);
                let ctx = alloc_ctor(0, 3, 2);
                ctor_set(ctx, 0, cold); ctor_set(ctx, 1, bx(0)); ctor_set(ctx, 2, bx(0));
                let args = [module as u64, ctx as u64, bx(0) as u64, 0];
                for cancel in 0..3 {
                    let tk = rt.call(token_new, &[0]).unwrap() as O;
                    let token = tk;
                    if cancel == 2 {
                        let out = rt.call_borrowing(token_set, &[token as u64, 0]).unwrap() as O;
                        dec(out);
                    }
                    let value = if cancel == 0 { bx(0) } else {
                        let some = alloc_ctor(1, 1, 0);
                        inc(token); ctor_set(some, 0, token); some
                    };
                    ctor_set(cold, 10, value);
                    for (init, max, now) in [(0, 0, 1000), (0, 100, 99), (0, 100, 100), (0, 100, 101), (100, 100, 200), (100, 100, 201), (1000, 1, 1)] {
                        ctor_set(cold, 6, bx(init)); ctor_set(cold, 7, bx(max));
                        lean_rt::obj::set_heartbeats(now);
                        inc(module);
                        let expected = rt.call_ir(f, &args).unwrap() as O;
                        lean_rt::obj::set_heartbeats(now);
                        let references = ref_count(ctx);
                        let actual = check_system(rt, &args).unwrap() as O;
                        assert_eq!(tag(expected), tag(actual), "cancel {cancel}, init {init}, max {max}, now {now}");
                        if tag(expected) == 0 { assert_eq!(ctor_get(expected, 0), ctor_get(actual, 0)); }
                        else { assert_eq!(obj_tag(ctor_get(expected, 0)), obj_tag(ctor_get(actual, 0))); }
                        dec(actual);
                        assert_eq!(ref_count(ctx), references, "checkSystem retained its caller's context");
                        dec(expected);
                    }
                    ctor_set(cold, 10, bx(0)); dec(value); dec(tk);
                }
                dec(ctx); dec(module);
            }
            lean_rt::obj::set_heartbeats(saved_beats);
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn transparency_hierarchy_equals_lean_across_local_reducibility_changes() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let n = rt.elab().n("Reducibility.fixture");
            let name = super::super::syntax::lean_name(&mut rt.host, n);
            let prop = rt.elab().m.st().prop();
            let ty = expr(&mut rt.host, prop).into_raw();
            let mk = |fields: &[O], scalar| unsafe {
                let o = alloc_ctor(0, fields.len(), scalar);
                for (i, &a) in fields.iter().enumerate() { ctor_set(o, i, a); }
                o
            };
            let cv = mk(&[name, bx(0), ty], 0);
            let ax = mk(&[cv], 1);
            unsafe { *ctor_scalar(ax, 1, 0) = 0; }
            let info = mk(&[ax], 0);
            let env_root = super::super::env::environment(rt, crate::name::Name::ANON).unwrap();
            let env = env_root.0;
            let cfg = mk(&[], 16);
            let f_name = lean_rt::images::mk_name("Lean.Meta.canUnfoldDefault");
            let f = rt.find(f_name).unwrap();
            dec(f_name);
            rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[f as usize].host = false;
            let set = rt.find_str("_private.Lean.ReducibilityAttrs.0.Lean.setReducibilityStatusCore").unwrap();
            for status in [crate::info::Red::Reducible, crate::info::Red::Semireducible, crate::info::Red::Irreducible,
                crate::info::Red::ImplicitReducible, crate::info::Red::InstanceReducible] {
                let env = rt.call_borrowing(set, &[env as u64, name as u64, status as u64, 1, bx(0) as u64]).unwrap() as O;
                let state = unsafe { alloc_cell(REF, mk(&[env], 0), bx(0)) };
                for mode in 0..6 {
                    unsafe { *ctor_scalar(cfg, 0, 9) = mode; }
                    let args = [cfg as u64, info as u64, bx(0) as u64, state as u64, bx(0) as u64];
                    let expected = rt.call_borrowing(f, &args).unwrap() as O;
                    let actual = can_unfold_default_in(rt, &args).unwrap() as O;
                    unsafe {
                        assert_eq!(tag(actual), tag(expected));
                        assert_eq!(ctor_get(actual, 0), ctor_get(expected, 0), "{status:?}, mode {mode}");
                    }
                    dec(actual); dec(expected);
                }
                dec(state);
            }
            dec(info); dec(cfg);
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn projection_queries_follow_immutable_environment_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let env_root = super::super::env::environment(rt, crate::name::Name::ANON).unwrap();
            let env = env_root.0;
            let projection = lean_rt::images::mk_name("ProjectionQuery.field");
            let ctor = lean_rt::images::mk_name("ProjectionQuery.mk");
            let add = super::super::fun(rt, "Lean.addProjectionFnInfo");
            let f = super::super::fun(rt, "Lean.Environment.getProjectionFnInfo?");
            let extended = rt.call_borrowing(add, &[env as u64, projection as u64, ctor as u64, bx(2) as u64, bx(1) as u64, 1]).unwrap() as O;
            for source in [env, env, extended, extended, env, extended] {
                let a = [source as u64, projection as u64];
                rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                rt.fns[f as usize].host = false;
                let expected = rt.call_borrowing(f, &a).unwrap() as O;
                rt.fns[f as usize].kind = lean_rt::interp::Kind::Prim(projection_info_in, Own::Borrow);
                rt.fns[f as usize].host = true;
                let actual = rt.call_borrowing(f, &a).unwrap() as O;
                assert_eq!(is_scalar(expected), is_scalar(actual));
                assert_eq!(is_scalar(actual), source == env);
                if !is_scalar(expected) { unsafe { assert_eq!(ctor_get(expected, 0), ctor_get(actual, 0)); } }
                dec(expected); dec(actual);
            }
            rt.host.reducibility.clear();
            dec(extended); dec(env); dec(projection); dec(ctor);
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn application_array_fold_equals_lean_on_objects_and_native_handles() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let prop = elab.m.st().prop();
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let f = rt.find(lean_rt::images::mk_name("Lean.mkAppN")).unwrap();
            let head = expr(&mut rt.host, prop).into_raw();
            for n in 0..=3 {
                let args = lean_rt::prims::array::mk_array(&vec![head; n]);
                let mut expected_head = head;
                for _ in 0..3 {
                    let input = [expected_head as u64, args as u64];
                    for (p, a) in rt.fns[f as usize].head.as_ref().unwrap().params.iter().zip(input) {
                        if p.ty.is_obj() && !p.borrow { inc(a as O); }
                    }
                    let expected = rt.call_ir(f, &input).unwrap() as O;
                    let actual = mk_app_n_in(rt, &input).unwrap() as O;
                    assert!(terms::eq(rt, unsafe { Ref::from_raw(expected).cast() }, unsafe { Ref::from_raw(actual).cast() }, true).unwrap());
                    assert_eq!(handles::expr_data(rt, unsafe { Ref::from_raw(expected) }).unwrap(), handles::expr_data(rt, unsafe { Ref::from_raw(actual) }).unwrap());
                    if expected_head != head { dec(expected_head); }
                    expected_head = expected;
                    dec(actual);
                }
                dec(expected_head);
                dec(args);
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
