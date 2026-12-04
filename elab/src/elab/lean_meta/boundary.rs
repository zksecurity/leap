//! The functions of Lean's meta code that run on the engine instead of from their IR: `MetaM`'s core queries,
//! the term primitives Lean implements in C++, and re-entry into the elaborator.
//!
//! A `MetaM` function takes its arguments, then `Meta.Context`, the `Meta.State` reference, `Core.Context`,
//! the `Core.State` reference and the world, and returns `EST.Out`. Before an engine call the engine takes the
//! local context and transparency of `Meta.Context` and the metavariable context of `Meta.State`
//! ([`state::sync`]); after it, what the engine added is written back into `Meta.State`.
use crate::elab::Elab;
use crate::elab::lean_meta::lend::Lend as _;
use super::handles::{self, expr, level, to_expr, to_level};
use super::{MetaHost, state, terms};
use crate::core::Core;
use crate::expr::{E, Expr};
use lean_rt::interp::{R, Rt, Trap, trap};
#[cfg(test)]
use lean_rt::interp::Prim;
use lean_rt::typed::{Erased, Typed};
use lean_rt::obj::*;
use lean_rt::view::{Array, IoResult, List, Nat, Opt, Prod, StRef};
use lean_rt::views::{self as lean, ExprView};

type H<C> = MetaHost<C>;

/// Reducibility queries of one immutable Lean environment. Owning the keys keeps pointer identities valid.
#[derive(Default)]
pub(super) struct Reducibility {
    env: Option<O>,
    values: rustc_hash::FxHashMap<lean_rt::name::NameKey, u64>,
    projections: rustc_hash::FxHashMap<lean_rt::name::NameKey, Obj<Opt<Any>>>,
}

impl Reducibility {
    pub fn clear(&mut self) {
        if let Some(env) = self.env.take() { dec(env); }
        for (name, _) in self.values.drain() { dec(name.0); }
        for (name, _) in self.projections.drain() { dec(name.0); }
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

/// `Leap.termStateRoot r`: `r` is the term state of the `runTerm` or `runTactic` running.
fn term_state_root_of<C: Core>(rt: &mut Rt<H<C>>, r: Ref<'_, StRef<lean::TermState>>) -> R<Obj<Any>> {
    let owner = rt.host.term_states.current;
    let (persistent, key) = r.with_value(rt, |st| (!st.is_scalar() && st.is_persistent(), st.addr()));
    // A state that cannot be written in place, or one already recorded as a version of the owner's, is replaced by a
    // fresh copy, whose identity keys this root.
    if persistent || rt.host.term_states.own.get(&owner).is_some_and(|slot| slot.versions.contains_key(&key)) {
        let fresh = r.with_value(rt, |st| st.copy_ctor());
        drop(r.swap(rt, fresh)?);
    }
    let st = r.get_owned();
    let key = st.borrow().addr();
    let captured = NativeTermState::capture(rt.elab());
    rt.host.term_states.own.entry(owner).or_default().record_version(key, st.erase(), captured);
    rt.host.term_states.roots.push((r.erase().to_owned().into_raw(), owner, key));
    Ok(Obj::scalar(0))
}

/// Release the root term states pushed since `mark`, syncing any direct `Term.State` restore they left behind.
pub(super) fn end_term_state_roots<C: Core>(rt: &mut Rt<H<C>>, mark: usize) {
    let popped: Vec<(O, usize, usize)> = rt.host.term_states.roots.drain(mark..).collect();
    for (r, owner, last) in popped.into_iter().rev() {
        let key = lent_cell::<lean::TermState>(r).with_value(rt, |st| st.addr());
        if key != last {
            sync_restored_term_state_from(rt, r, owner, key);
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
fn sync_restored_term_state_from<C: Core>(rt: &mut Rt<H<C>>, r: O, owner: usize, saved_key: usize) {
    let cell = lent_cell::<lean::TermState>(r);
    let after_key = cell.with_value(rt, |st| st.addr());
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
                slot.record_version(after_key, cell.get_owned().erase(), current);
            }
        }
        rt.host.term_states.set_last_of(r, owner, after_key);
    }
}

/// Sync the currently installed owner's native term state with `*r` on entry to a native `TermElabM` call.
fn sync_in_term_state<C: Core>(rt: &mut Rt<H<C>>, r: O) {
    let cell = lent_cell::<lean::TermState>(r);
    let owner = rt.host.term_states.current;
    let key = cell.with_value(rt, |st| st.addr());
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
        let st = cell.get_owned();
        rt.host.term_states.own.entry(owner).or_default().record_version(key, st.erase(), captured);
        rt.host.term_states.set_last_of(r, owner, key);
    }
}

/// Publish native term-state changes on `*r` so an earlier `Term.SavedState` keeps its own `Term.State` pointer.
fn sync_out_term_state<C: Core>(rt: &mut Rt<H<C>>, r: O) {
    let cell = lent_cell::<lean::TermState>(r);
    let owner = rt.host.term_states.current;
    let key = cell.with_value(rt, |st| st.addr());
    let existing_holds = {
        let el = rt.host.elab_ref();
        rt.host.term_states.own.get(&owner).and_then(|slot| slot.versions.get(&key).map(|(_, saved)| saved.holds(el)))
    };
    let final_key = match existing_holds {
        Some(true) => key,
        Some(false) => {
            let fresh = cell.with_value(rt, |st| st.copy_ctor());
            let fresh_key = fresh.borrow().addr();
            drop(cell.swap(rt, fresh.clone()).expect("the term state reference takes its fresh copy"));
            let captured = NativeTermState::capture(rt.elab());
            rt.host.term_states.own.entry(owner).or_default().record_version(fresh_key, fresh.erase(), captured);
            fresh_key
        }
        None => {
            let captured = NativeTermState::capture(rt.elab());
            let st = cell.get_owned();
            rt.host.term_states.own.entry(owner).or_default().record_version(key, st.erase(), captured);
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

/// `Meta.Context`'s fields, which the tests build by hand.
#[cfg(test)]
const MCTX_CONFIG: usize = 0;
#[cfg(test)]
const MCTX_LCTX: usize = 2;

/// Set the engine up for a `MetaM` operation called from Lean code (Meta context, Meta state, Core context and Core
/// state references, all borrowed): `enter_elaborator`'s setup, in the view of the constants of the caller's
/// environment (the exported one when it `isExporting`, as Lean's `Environment.find?` reads it).
pub(super) fn enter<'a, C: Core>(rt: &mut Rt<H<C>>, m: MetaRefs<'a>) -> R<EnteredMeta<'a>> {
    let exported = m.csref.with_value(rt, |st| super::env::exporting(st.env().raw()));
    enter_in_view(rt, m, exported)
}

/// [`enter`] from a raw primitive's words `[ctx, sref, cctx, csref]`, borrowed for the call.
pub(super) fn enter_words<'a, C: Core>(rt: &mut Rt<H<C>>, a: &'a [u64]) -> R<EnteredMeta<'a>> {
    // SAFETY: the words are a `MetaM` call's references, which its caller lends for the call.
    enter(rt, unsafe { MetaRefs::of_words(a) })
}

/// Set the engine up for a call of the native elaborator from Lean code (Meta context, Meta state, Core context and
/// Core state references, all borrowed): metavariable context, local context, and every Meta setting of the caller's
/// (`Core::enter_meta_config`), in the declaration's view of the constants. The elaborator takes the caller's public
/// scope (`options::with_core_rt`) and decides from it where it reads the exported view, as it does for the
/// module's own commands.
pub(super) fn enter_elaborator<'a, C: Core>(rt: &mut Rt<H<C>>, m: MetaRefs<'a>) -> R<EnteredMeta<'a>> {
    enter_in_view(rt, m, false)
}

fn enter_in_view<'a, C: Core>(rt: &mut Rt<H<C>>, m: MetaRefs<'a>, exported: bool) -> R<EnteredMeta<'a>> {
    let engine = super::layers::prepare_caller(rt, m.csref.raw())?;
    let outer = super::enter_caller(rt, m.csref.raw());
    match enter_caller_view(rt, m, exported, outer.clone()) {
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

fn enter_caller_view<'a, C: Core>(rt: &mut Rt<H<C>>, m: MetaRefs<'a>, exported: bool, branch: crate::meta::BranchState) -> R<EnteredMeta<'a>> {
    sync_context(rt, m)?;
    let pending = super::postponed::read_state(rt, m.sref)?;
    let mctx = m.ctx;
    let mut zeta_set = rustc_hash::FxHashSet::default();
    if !mctx.zeta_delta_set().is_scalar() {
        let ids = lean_rt::calls::zeta_delta_fvars(rt, mctx.to_owned())?;
        let here: rustc_hash::FxHashSet<u32> = {
            let m = &rt.elab().m;
            m.ctx_fvars(m.lctx()).into_iter().collect()
        };
        for id in ids.borrow().iter() {
            // An `FVarId` is its unboxed name.
            let key = lean_rt::name::NameKey(id.raw());
            // The ID's variable in the caller's context, of the declarations Lean code made under it (`in_context`).
            let alt = rt.host.hs.fvar_alts().get(&key).and_then(|xs| xs.iter().copied().find(|x| here.contains(x)));
            match alt.or_else(|| rt.host.hs.fvar_of.get(&key).copied()) {
                Some(x) => { zeta_set.insert(x); }
                None => return trap("a zetaDeltaSet variable the engine does not know"),
            }
        }
    }
    let (track, univ_approx, in_tc) = (mctx.track_zeta_delta(), mctx.univ_approx(), mctx.in_type_class_resolution());
    let can_unfold: Option<crate::meta::CanUnfold> = mctx.custom_can_unfold_predicate().get().map(|custom| {
        // The predicate and configuration, which the caller holds for the call, as words the closure carries.
        let (p, cfg) = (custom.raw() as usize, mctx.keyed_config().config().raw() as usize);
        let (core_ctx, cs_ref) = (m.cctx.raw() as usize, m.csref.raw() as usize);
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
    let key = mctx.keyed_config().key();
    let mark = rt.elab().m.lean_fresh();
    let scope = super::messages::enter(rt, super::messages::Caller::Core(m.csref.raw()));
    let outer_depth = rt.elab().m.replace_recursion_depth(core_recursion_depth(m.cctx.raw()));
    rt.host.fresh_marks.push((mark, m.csref.raw(), scope, outer_depth));
    let engine = &mut rt.elab().m;
    let view = engine.enter_view(exported);
    let config = engine.enter_meta_config(key, zeta_set, univ_approx, in_tc, track, can_unfold);
    let pending = engine.replace_postponed_levels(pending);
    let diagnostics = m.cctx.diag();
    let outer_diagnostics = std::mem::replace(&mut engine.opts_mut().diagnostics, diagnostics);
    let reduction = diagnostics.then(|| std::mem::take(engine.reduction_diagnostics()));
    let smart_unfolding = engine.enter_smart_unfolding(super::options::smart_unfolding(m.cctx.raw()));
    Ok(EnteredMeta { m, config: Some(config), pending, reduction,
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
    ($rt:expr, $entered:expr, $result:expr) => {
        match $result {
            Ok(value) => value,
            Err(err) => return abort($rt, $entered, err),
        }
    };
}

fn sync_context<C: Core>(rt: &mut Rt<H<C>>, m: MetaRefs<'_>) -> R<()> {
    // The metavariable context first: the local context's types mention its metavariables.
    let st = m.sref.get_owned();
    state::sync(rt, st.borrow().mctx().raw())?;
    drop(st);
    let c = state::to_ctx(rt, m.ctx.lctx().erase())?;
    rt.elab().m.set_lctx(c);
    Ok(())
}

pub(super) struct EnteredMeta<'a> {
    /// The call's contexts and state references, borrowed from its caller.
    m: MetaRefs<'a>,
    config: Option<crate::core::MetaConfigSaved>,
    pending: Vec<crate::meta::Postponed>,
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
fn enter_independent<'a, C: Core>(rt: &mut Rt<H<C>>, m: MetaRefs<'a>) -> R<EnteredMeta<'a>> {
    sync_context(rt, m)?;
    let pending = super::postponed::read_state(rt, m.sref)?;
    let pending = rt.elab().m.replace_postponed_levels(pending);
    Ok(EnteredMeta { m, config: None, pending, reduction: None,
        outer_diagnostics: rt.elab().m.opts().diagnostics, smart_unfolding: None, view: None, branch: None, records: None })
}

/// After the call: write what the engine added that Lean reaches from `roots` (the call's results) into
/// `Meta.State`.
pub(super) fn leave<C: Core>(rt: &mut Rt<H<C>>, old: EnteredMeta<'_>, roots: &[Expr]) -> R<()> {
    let m = old.m.sref.with_value(rt, |st| st.mctx().to_owned());
    leave_from(rt, old, roots, m)
}

/// Publish against the supplied (owned) entry context, even if a callback changed Lean's current context.
pub(super) fn leave_from<C: Core>(rt: &mut Rt<H<C>>, old: EnteredMeta<'_>, roots: &[Expr], m: Obj<lean_rt::views::MetavarContext>) -> R<()> {
    let sref = old.m.sref;
    // The call's Meta traces join the caller's at its end, before the caller's next own trace node.
    emit_meta_traces(rt, old.m.cctx.raw())?;
    let mut roots = std::borrow::Cow::Borrowed(roots);
    super::postponed::extend_roots(&mut rt.elab().m, &mut roots);
    exit_config(rt, old)?;
    let m2 = state::write_back(rt, m, &roots)?;
    if sref.with_value(rt, |st| st.mctx().same(m2.borrow())) {
        return Ok(());
    }
    sref.modify(rt, |st| {
        let mut st = st.into_mut();
        st.set_mctx(m2);
        (st.into_obj(), ())
    })
}

/// Advance the name generator of the Core state `cs_ref` (borrowed) by `drawn` names (`Leap.advanceNGen`).
fn advance_ngen<C: Core>(rt: &mut Rt<H<C>>, csref: Ref<'_, StRef<lean::CoreState>>, drawn: u64) -> R<()> {
    if drawn == 0 {
        return Ok(());
    }
    let n = Obj::<Nat>::of_u64(drawn);
    csref.take_with(rt, |rt, st| Ok((lean_rt::calls::advance_ngen(rt, st, n.borrow())?, ())))
}

/// Bring back the engine's Meta settings `enter` replaced: the let variables `whnf` unfolded under
/// `trackZetaDelta` go to `Meta.State.zetaDeltaFVarIds`, and an exception of Lean code's unfolding predicate stops
/// the call.
pub(super) fn exit_config<C: Core>(rt: &mut Rt<H<C>>, old: EnteredMeta<'_>) -> R<()> {
    exit_meta(rt, old, true)
}

pub(super) fn abort<C: Core, T>(rt: &mut Rt<H<C>>, old: EnteredMeta<'_>, err: lean_rt::interp::Trap) -> R<T> {
    let _ = exit_meta(rt, old, false);
    Err(err)
}

fn exit_meta<C: Core>(rt: &mut Rt<H<C>>, old: EnteredMeta<'_>, publish: bool) -> R<()> {
    let m = old.m;
    if let Some(outer) = old.branch { super::leave_caller(rt, outer); }
    let pending = rt.elab().m.replace_postponed_levels(old.pending);
    let written = if publish { super::postponed::write_state(rt, m.sref, &pending, m.cctx, m.ctx) } else { Ok(()) };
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
        log_refused_exponents(rt, m, refused)?;
    }
    if publish && let Some(reduction) = reduction {
        super::diagnostics::publish(rt, m.sref.raw(), reduction)?;
    }
    let drawn = rt.elab().m.lean_fresh() - mark;
    advance_ngen(rt, m.csref, drawn)?;
    if let Some(msg) = rt.host.unfold_failure.take() {
        return trap(msg);
    }
    if tracked.is_empty() {
        return Ok(());
    }
    let mut ids: Vec<_> = tracked.into_iter().map(|x| handles::fvar_name(&mut rt.host, x)).collect();
    ids.sort_by_key(|o| o.borrow().addr());
    add_zeta_delta_fvar_ids(rt, m.sref, Obj::array_of(ids.into_iter()))
}

/// The warnings of Lean's `checkExponent` for the exponents a call refused (`Leap.warnExponent`), in the caller's Core
/// context and state (borrowed): its reference, and its message log's kinds logged once.
fn log_refused_exponents<C: Core>(rt: &mut Rt<H<C>>, m: MetaRefs<'_>, refused: Vec<num_bigint::BigUint>) -> R<()> {
    for n in refused {
        let n = Obj::<Nat>::of_big(num_bigint::BigInt::from(n));
        let r = lean_rt::calls::warn_exponent(rt, n, m.cctx, m.csref, Erased)?;
        if r.borrow().tag() != 0 { return trap("logging an exponent warning threw an exception"); }
    }
    Ok(())
}

/// Interpret the free variable names of a Lean expression in the caller's local context.
pub(super) fn in_context<C: Core>(rt: &mut Rt<H<C>>, e: Expr) -> Expr {
    let m = &mut rt.elab().m;
    m.fvars_in_context(m.lctx(), e)
}

/// Add the caller's auxiliary declarations (`LocalContext.auxDeclToFullName` of `mctx`'s local context) to the native
/// elaborator's for a term elaboration, as name resolution reads them; returns how many it had.
fn enter_aux_decls<C: Core>(rt: &mut Rt<H<C>>, mctx: Ref<'_, lean::MetaContext>) -> R<usize> {
    let before = rt.elab().aux_rec_decls.len();
    let ds = lean_rt::calls::aux_decls(rt, mctx.lctx())?;
    let here: rustc_hash::FxHashSet<u32> = {
        let m = &rt.elab().m;
        m.ctx_fvars(m.lctx()).into_iter().collect()
    };
    for d in ds.borrow().iter() {
        // `FVarId`, a structure of one field, is its `Name`.
        let key = lean_rt::name::NameKey(d.fst().raw());
        let alt = rt.host.hs.fvar_alts().get(&key).and_then(|xs| xs.iter().copied().find(|x| here.contains(x)));
        let Some(x) = alt.or_else(|| rt.host.hs.fvar_of.get(&key).copied()) else {
            std::rc::Rc::make_mut(&mut rt.elab().aux_rec_decls).truncate(before);
            return trap("an auxiliary declaration the engine does not know");
        };
        let n = super::syntax::native_name_ref(&mut rt.host, d.snd());
        let e = rt.elab();
        if e.aux_rec_name(x).is_none() {
            std::rc::Rc::make_mut(&mut e.aux_rec_decls).push((x, n));
        }
    }
    Ok(before)
}

/// The engine term of Lean code's `o` (borrowed) in the current context (`in_context`).
pub(super) fn to_expr_here<C: Core>(rt: &mut Rt<H<C>>, o: Ref<'_, lean::Expr>) -> R<Expr> {
    let e = to_expr(&mut rt.host, o.erase())?;
    Ok(in_context(rt, e))
}


/// The error `throwError msg` raises: `Exception.error ref (MessageData.ofFormat (format msg))`.
pub(super) fn meta_error<C: Core>(rt: &mut Rt<H<C>>, msg: &str) -> R<u64> {
    if rt.trace_frames {
        eprintln!("[meta] error {msg} (in {})", rt.current_frames());
    }
    let e = lean_rt::calls::mk_error(rt, Obj::string_of(msg))?;
    Ok(Obj::<IoResult<Any>>::error(e).into_raw() as u64)
}

fn engine_err<C: Core, T>(rt: &mut Rt<H<C>>, r: crate::meta::R<T>) -> Result<T, R<u64>> {
    match r {
        Ok(v) => Ok(v),
        Err(e) => Err(ex_error(rt, e)),
    }
}

/// Weak-head normalization returns binders, sorts and literals with their original
/// subterms. Lean code can index those subterms by pointer after hash-consing them.
fn whnf_value<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>) -> R<Option<Obj<IoResult<lean::Expr>>>> {
    let value = matches!(e.view(rt)?, ExprView::Sort(_) | ExprView::Lam(_) | ExprView::ForallE(_) | ExprView::Lit(_));
    Ok(value.then(|| Obj::<IoResult<lean::Expr>>::ok(e.to_owned())))
}

/// An inductive type at the head has no reduction rule. Its arguments are not
/// inspected by weak-head normalization, so a saved context need not be imported.
fn whnf_frozen_inductive<C: Core>(rt: &mut Rt<H<C>>, term: Ref<'_, lean::Expr>, m: MetaRefs<'_>) -> R<Option<Obj<IoResult<lean::Expr>>>> {
    if !rt.host.frozen_mctxs.is_frozen(m.sref.get_owned().borrow().mctx().raw()) { return Ok(None); }
    if m.cctx.diag() { return Ok(None); }
    let mut head = term;
    while let ExprView::App(app) = head.view(rt)? { head = app.fn_(rt)?; }
    let ExprView::Const(constant) = head.view(rt)? else { return Ok(None) };
    let name = constant.decl_name(rt)?;
    // The state is read, not held: a write to it while a copy is alive would copy it whole.
    let info = { let core = m.csref.get_owned(); super::env::lookup_constant_info(rt, core.borrow().env(), name)? };
    let Some(info) = info else { return Ok(None) };
    if !matches!(info.borrow().view(), lean::ConstantInfoView::InductInfo(_)) { return Ok(None); }
    let name = super::syntax::native_name_ref(&mut rt.host, name);
    let info = rt.elab().m.info();
    if info.matchers.contains_key(&name) || info.projections.contains_key(&name) { return Ok(None); }
    let mut depth = core_recursion_depth(m.cctx.raw());
    if let Err(error) = depth.enter(0) { return io_result(ex_error(rt, error)).map(Some); }
    let label = Obj::<lean_rt::view::Str>::string_of("whnf");
    let checked = check_system_of(rt, label.borrow(), m.cctx, m.csref)?;
    if checked.borrow().tag() != 0 { return Ok(Some(checked.rethrow())); }
    Ok(Some(Obj::<IoResult<lean::Expr>>::ok(term.to_owned())))
}

// `whnf (e) (ctx) (sref) (cctx) (csref) (world)`.
/// `whnf e` in the caller's `MetaM` (`m`).
fn whnf_of<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, m: MetaRefs<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    if let Some(value) = whnf_value(rt, e)? { return Ok(value); }
    if let Some(value) = whnf_frozen_inductive(rt, e, m)? { return Ok(value); }
    let old = m.enter(rt)?;
    let x = entered_try!(rt, old, to_expr_here(rt, e));
    let r = rt.elab().m.whnf(x);
    let r = match engine_err(rt, r) {
        Ok(r) => r,
        Err(e) => {
            leave(rt, old, &[])?;
            return io_result(e);
        }
    };
    if rt.elab().m.take_rec_depth_exceeded() {
        leave(rt, old, &[])?;
        return io_result(ex_error(rt, crate::meta::Ex::Error(crate::meta::MAX_REC_DEPTH_MESSAGE.into())));
    }
    leave(rt, old, &[r])?;
    Ok(Obj::<IoResult<lean::Expr>>::ok(lean_expr(&mut rt.host, r)))
}

/// `whnfD`, `whnfR` and `whnfI` (`MODE`, a transparency) change only the reader's transparency before calling `whnf`.
fn whnf_fixed_of<C: Core, const MODE: u8>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, m: MetaRefs<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    let keyed = m.ctx.keyed_config();
    if keyed.config().transparency() == MODE {
        return whnf_of(rt, e, m);
    }
    let keyed = lean_rt::calls::config_set_transparency(rt, MODE, keyed.to_owned())?;
    let mut ctx = m.ctx.to_owned().into_mut();
    ctx.set_keyed_config(keyed);
    let ctx = ctx.into_obj();
    whnf_of(rt, e, MetaRefs { ctx: ctx.borrow(), ..m })
}

/// `Core.checkSystem moduleName`'s common case in the caller's `CoreM` (`cctx`, `csref`); Lean constructs cancellation
/// and timeout exceptions.
pub(super) fn check_system_of<C: Core>(rt: &mut Rt<H<C>>, module: Ref<'_, lean_rt::view::Str>, cctx: Ref<'_, lean::CoreContext>, csref: Ref<'_, StRef<lean::CoreState>>) -> R<Obj<IoResult<Any>>> {
    let cold = cctx.to_cold();
    // `checkInterrupted`: a cancellation token that is set (`IO.CancelToken.setRef`).
    if let Some(token) = cold.cancel_tk().get() && token.set_ref().with_value(rt, |set| set.obj_tag() != 0) {
        return lean_rt::calls::throw_interrupt(rt, cctx, csref, Erased);
    }
    // `checkMaxHeartbeats`.
    let (limit, init) = (cold.max_heartbeats(), cold.init_heartbeats());
    if let Some(max) = limit.to_machine::<u64>() && max != 0
        && lean_rt::obj::heartbeats().saturating_sub(init.to_machine().unwrap_or(u64::MAX)) > max
    {
        return lean_rt::calls::throw_heartbeats(rt, module.to_owned(), limit, cctx, csref, Erased);
    }
    Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(0)))
}

#[cfg(test)]
fn local_decl(context: O, id: O) -> R<Option<O>> {
    Ok(super::phm::id_value::<Any>(unsafe { Ref::from_raw(ctor_get(context, 0)).cast() }, unsafe { Ref::from_raw(id).cast() }).map(Ref::raw))
}

/// `withSynthesizeImp k postpone` and `withSynthesizeLightImp k` with the term state reference `tsref`: Lean's body
/// (`lean`), whose `pendingMVars := []` and `pendingMVars ++ pendingMVarsSaved` scope the engine's pending list too,
/// so that its synthesis sees only what `k` registered.
fn with_synthesis_scope<C: Core, T>(rt: &mut Rt<H<C>>, tsref: O, lean: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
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
        let r = lean(rt);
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

/// `Lean.Elab.Term.saveState` (and `._redArg`), Lean's result `r` for the term state reference `tsref`: record the
/// saved `Term.State` pointer with the owner's current native term state so a later `SavedState.restore` always finds
/// it, even if Lean mutated `Term.State` between native calls before calling `saveState`.
fn term_save_state_of<C: Core>(rt: &mut Rt<H<C>>, tsref: O, r: Obj<IoResult<lean::TermSavedState>>) -> R<Obj<IoResult<lean::TermSavedState>>> {
    let (saved, key) = match r.borrow().view() {
        lean::EstOutView::Ok(v) => (v.field0().to_owned(), v.field0().elab().addr()),
        lean::EstOutView::Error(_) => return Ok(r),
    };
    let owner = rt.host.term_states.root_owner(tsref).unwrap_or(tsref as usize);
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
            // The saved state and the reference (when it still holds it) take a fresh copy, the native state's version.
            drop(r);
            let fresh = saved.borrow().elab().copy_ctor();
            let fresh_key = fresh.borrow().addr();
            let cell = lent_cell::<lean::TermState>(tsref);
            if cell.with_value(rt, |st| st.addr()) == key {
                drop(cell.swap(rt, fresh.clone())?);
            }
            let mut saved = saved.into_mut();
            saved.set_elab(fresh.clone());
            let captured = NativeTermState::capture(rt.elab());
            rt.host.term_states.own.entry(owner).or_default().record_version(fresh_key, fresh.erase(), captured);
            rt.host.term_states.set_last_of(tsref, owner, fresh_key);
            return Ok(Obj::<IoResult<lean::TermSavedState>>::ok(saved.into_obj()));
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
                        TermStateSlot { _reference: Some(lent_cell::<lean::TermState>(tsref).erase().to_owned()), ..Default::default() }
                    });
                }
                let elab = saved.borrow().elab().to_owned();
                rt.host.term_states.own.entry(owner).or_default().record_version(key, elab.erase(), captured);
            }
            rt.host.term_states.set_last_of(tsref, owner, key);
        }
    }
    Ok(r)
}

/// `Lean.Elab.Term.SavedState.restore s` with the term state reference `tsref`, after Lean's (`lean`), which restores
/// `s.meta`, writes `s.elab` into `tsref`, and (when `restoreInfo == false`) calls `setInfoState`, which allocates a
/// fresh `Term.State` copy in `tsref`: look up `s.elab` to restore the native term state and record the post-restore
/// `*tsref` pointer.
fn term_saved_state_restore_of<C: Core>(rt: &mut Rt<H<C>>, s: Ref<'_, lean::TermSavedState>, tsref: O, lean: impl FnOnce(&mut Rt<H<C>>) -> R<Obj<IoResult<Any>>>) -> R<Obj<IoResult<Any>>> {
    let saved_key = s.elab().addr();
    let r = lean(rt)?;
    if r.borrow().tag() == 0 {
        let owner = rt.host.term_states.root_owner(tsref).unwrap_or(tsref as usize);
        sync_restored_term_state_from(rt, tsref, owner, saved_key);
    }
    Ok(r)
}

/// `FVarId.getType id` in the caller's `MetaM` (`mctx`): the declared type, else `throwUnknownFVarId` in the Core
/// context and state reference `core`.
fn fvar_type_of<C: Core>(rt: &mut Rt<H<C>>, id: Ref<'_, lean::Name>, mctx: Ref<'_, lean::MetaContext>, cctx: Ref<'_, lean::CoreContext>, csref: Ref<'_, StRef<lean::CoreState>>) -> R<Obj<IoResult<lean::Expr>>> {
    if let Some(decl) = super::phm::id_value(mctx.lctx().fvar_id_to_decl(), id) {
        let ty = match decl.view() {
            lean::LocalDeclView::Cdecl(c) => c.type_(),
            lean::LocalDeclView::Ldecl(l) => l.type_(),
        };
        return Ok(Obj::<IoResult<lean::Expr>>::ok(ty.to_owned()));
    }
    lean_rt::calls::throw_unknown_fvar_id(rt, id.to_owned(), cctx, csref, Erased).map(Obj::rethrow)
}

/// `whnfCore (e)` and the Meta and Core contexts and states: the engine's, in the caller's settings.
/// `whnfCore e` in the caller's `MetaM` (`m`).
fn whnf_core_of<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, m: MetaRefs<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    if let Some(value) = whnf_value(rt, e)? { return Ok(value); }
    let old = m.enter(rt)?;
    let x = entered_try!(rt, old, to_expr(&mut rt.host, e.erase()));
    let r = rt.elab().m.whnf_core(x);
    let r = match engine_err(rt, r) {
        Ok(r) => r,
        Err(e) => {
            leave(rt, old, &[])?;
            return io_result(e);
        }
    };
    leave(rt, old, &[r])?;
    Ok(Obj::<IoResult<lean::Expr>>::ok(lean_expr(&mut rt.host, r)))
}

/// `whnfEasyCases e k` in the caller's `MetaM` (`m`): binders, sorts, literals and unassigned metavariables as they
/// are, through annotations, assigned metavariables and the let variables `zetaDelta` unfolds (recorded under
/// `trackZetaDelta`), `k` on the rest.
fn whnf_easy_cases_of<C: Core>(rt: &mut Rt<H<C>>, e: Obj<lean::Expr>, k: Obj<Any>, m: MetaRefs<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    let done = |e| Ok(Obj::<IoResult<lean::Expr>>::ok(e));
    let mut e = e;
    loop {
        let next = match e.borrow().view(rt)? {
            ExprView::Bvar(_) | ExprView::Sort(_) | ExprView::Lam(_) | ExprView::ForallE(_) | ExprView::Lit(_) => return done(e),
            ExprView::Mdata(v) => v.expr(rt)?.to_owned(),
            ExprView::Fvar(v) => {
                let id = v.fvar_id(rt)?;
                let Some(decl) = super::phm::id_value(m.ctx.lctx().fvar_id_to_decl(), id) else {
                    return lean_rt::calls::throw_unknown_fvar_id(rt, id.to_owned(), m.cctx, m.csref, Erased).map(Obj::rethrow);
                };
                let lean::LocalDeclView::Ldecl(decl) = decl.view() else { return done(e) };
                if decl.nondep() {
                    return done(e);
                }
                // `LocalDecl.isImplementationDetail`: any kind but `default`.
                let impl_detail = decl.kind() != 0;
                let zeta_delta = m.ctx.keyed_config().key() >> 15 & 1 == 1;
                if !impl_detail && !zeta_delta && !in_zeta_delta_set(rt, m.ctx, id)? {
                    return done(e);
                }
                if m.ctx.track_zeta_delta() {
                    add_zeta_delta_fvar_ids(rt, m.sref, Obj::array_of(std::iter::once(id.to_owned())))?;
                }
                decl.value().to_owned()
            }
            ExprView::Mvar(v) => {
                let st = m.sref.get_owned();
                let id = v.mvar_id(rt)?;
                let assigned = lean_rt::calls::get_expr_assignment(rt, st.borrow().mctx(), id)?;
                match assigned.borrow().get() {
                    Some(value) => value.to_owned(),
                    None => return done(e),
                }
            }
            // Applications, constants, projections and lets.
            _ => {
                let args = [e.erase(), m.ctx.to_owned().erase(), m.sref.to_owned().erase(), m.cctx.to_owned().erase(), m.csref.to_owned().erase(), Obj::scalar(0)];
                return rt.apply_obj(k, args);
            }
        };
        e = next;
    }
}

/// Whether the free variable `id` is in the caller's `zetaDeltaSet` (all borrowed).
fn in_zeta_delta_set<C: Core>(rt: &mut Rt<H<C>>, mctx: Ref<'_, lean::MetaContext>, id: Ref<'_, lean::FVarId>) -> R<bool> {
    if mctx.zeta_delta_set().is_scalar() {
        return Ok(false);
    }
    let ids = lean_rt::calls::zeta_delta_fvars(rt, mctx.to_owned())?;
    Ok(ids.borrow().iter().any(|x| lean_rt::name::name_eq(x.erase(), id.erase())))
}

/// `Meta.State.zetaDeltaFVarIds` of the state `sref` extended by `ids` (`Leap.addZetaDeltaFVarIds`).
fn add_zeta_delta_fvar_ids<C: Core>(rt: &mut Rt<H<C>>, sref: Ref<'_, StRef<lean::MetaState>>, ids: Obj<Array<lean::Name>>) -> R<()> {
    sref.take_with(rt, |rt, st| Ok((lean_rt::calls::add_zeta_delta_fvar_ids(rt, st, ids.borrow())?, ())))
}

/// Only definitions need the unfolding predicate; avoid building completed async tasks for the query.
fn get_unfoldable<C: Core>(rt: &mut Rt<H<C>>, name: Ref<'_, lean::Name>, m: MetaRefs<'_>, no_exception: bool) -> R<Obj<IoResult<Opt<lean::ConstantInfo>>>> {
    let none = || Ok(Obj::<IoResult<Opt<lean::ConstantInfo>>>::ok(Obj::none()));
    // The state is read, not held: `canUnfold` may write it, which would copy it whole while a copy is alive.
    let info = { let core = m.csref.get_owned(); super::env::lookup_constant_info(rt, core.borrow().env(), name)? };
    let Some(info) = info else {
        if no_exception { return none(); }
        return lean_rt::calls::throw_unknown_const(rt, name.to_owned(), m.cctx, m.csref, Erased).map(Obj::rethrow);
    };
    match info.borrow().view() {
        lean::ConstantInfoView::DefnInfo(_) => {
            let allowed = lean_rt::calls::can_unfold(rt, info.clone(), m.ctx, m.sref, m.cctx, m.csref, Erased)?;
            match allowed.into_result() {
                Err(e) => Ok(Obj::<IoResult<Opt<lean::ConstantInfo>>>::error(e)),
                Ok(yes) if yes.borrow().unbox() != 0 => Ok(Obj::<IoResult<Opt<lean::ConstantInfo>>>::ok(Obj::some(info))),
                Ok(_) => none(),
            }
        }
        // The NoEx query records the axiom it would unfold (`recordUnfoldAxiom`).
        lean::ConstantInfoView::AxiomInfo(_) if no_exception => {
            let r = lean_rt::calls::record_unfold_axiom_of(rt, name.to_owned(), m.ctx, m.sref, m.cctx, m.csref, Erased)?;
            if r.borrow().tag() != 0 { return Ok(r.rethrow()); }
            none()
        }
        _ => none(),
    }
}

/// `inferType e` in the caller's `MetaM` (`m`).
fn infer_type_of<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, m: MetaRefs<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    // inferFVarType and inferMVarType return the actual declaration type. Its subterms may
    // be hash-consed in the caller's state (for example, in grind's E-graph).
    let declared = match e.view(rt)? {
        ExprView::Const(v) => {
            let name = v.decl_name(rt)?;
            let bound = { let core = m.csref.get_owned(); super::env::has_current_type_binding(rt, core.borrow().env().raw(), name.raw()) };
            if !bound {
                let levels = v.us(rt)?;
                return infer_const_type_of(rt, name, levels, m);
            }
            None
        }
        ExprView::Fvar(v) => {
            let id = v.fvar_id(rt)?;
            super::phm::id_value(m.ctx.lctx().fvar_id_to_decl(), id).map(|d| match d.view() {
                lean::LocalDeclView::Cdecl(c) => c.type_().to_owned(),
                lean::LocalDeclView::Ldecl(l) => l.type_().to_owned(),
            })
        }
        ExprView::Mvar(v) => {
            let id = v.mvar_id(rt)?;
            let st = m.sref.get_owned();
            super::phm::id_value(st.borrow().mctx().decls(), id).map(|d| d.type_().to_owned())
        }
        _ => None,
    };
    if let Some(ty) = declared {
        return Ok(Obj::<IoResult<lean::Expr>>::ok(ty));
    }
    let old = m.enter(rt)?;
    // A variable no context declares (grind's `introNext` takes the level of a type that mentions the hypothesis
    // it is about to add) is looked up only where its type is needed, as Lean's `inferType` does.
    let x = entered_try!(rt, old, to_expr_here(rt, e));
    let r = rt.elab().m.infer(x);
    let r = match engine_err(rt, r) {
        Ok(r) => r,
        Err(e) => {
            leave(rt, old, &[])?;
            return io_result(e);
        }
    };
    leave(rt, old, &[r])?;
    Ok(Obj::<IoResult<lean::Expr>>::ok(lean_expr(&mut rt.host, r)))
}

/// `inferConstType name us` in the caller's `MetaM` (`m`): the constant's type at the levels `us`, which must be as
/// many as its parameters (`getConstVal`, `throwIncorrectNumberOfLevels`).
fn infer_const_type_of<C: Core>(rt: &mut Rt<H<C>>, name: Ref<'_, lean::Name>, us: Ref<'_, List<lean::Level>>, m: MetaRefs<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    // The state is read, not held: `coreTypeInst` writes its cache, which would copy it whole while a copy is alive.
    let found = { let core = m.csref.get_owned(); super::env::find_const_val_in(rt, core.borrow().env().raw(), name.raw())? };
    // SAFETY: `find_const_val_in` gives an `Option ConstantVal`, owned.
    let found: Obj<Opt<lean::ConstantVal>> = unsafe { Obj::from_raw(found).cast() };
    let Some(cv) = found.borrow().get() else {
        return lean_rt::calls::throw_unknown_const(rt, name.to_owned(), m.cctx, m.csref, Erased).map(Obj::rethrow);
    };
    if cv.level_params().iter().count() == us.iter().count() {
        return lean_rt::calls::core_type_inst(rt, cv.to_owned(), us.to_owned(), m.csref.erase(), Erased);
    }
    lean_rt::calls::throw_incorrect_levels(rt, name.to_owned(), us.to_owned(), m.ctx, m.sref, m.cctx, m.csref, Erased).map(Obj::rethrow)
}
/// `isExprDefEqAux t s` in the caller's `MetaM` (`m`), in the caller's environment: what its Lean code added
/// (reducibility, instances, …) is in force.
fn is_def_eq_of<C: Core>(rt: &mut Rt<H<C>>, t: Ref<'_, lean::Expr>, s: Ref<'_, lean::Expr>, m: MetaRefs<'_>) -> R<Obj<IoResult<Any>>> {
    let old = m.enter(rt)?;
    let x = entered_try!(rt, old, to_expr_here(rt, t));
    let y = entered_try!(rt, old, to_expr_here(rt, s));
    let env = m.csref.get_owned().borrow().env().raw();
    let r = match traced_meta(rt, m.cctx, |rt| super::overlay::with(rt, env, |rt| Ok(rt.elab().m.is_def_eq(x, y)))) {
        Ok(r) => r,
        Err(t) => {
            leave(rt, old, &[])?;
            return Err(t);
        }
    };
    let r = match engine_err(rt, r) {
        Ok(r) => r,
        Err(e) => {
            leave(rt, old, &[])?;
            return io_result(e);
        }
    };
    leave(rt, old, &[])?;
    Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(r as usize)))
}
/// `isLevelDefEqAux u v` in the caller's `MetaM` (`m`).
fn is_level_def_eq_of<C: Core>(rt: &mut Rt<H<C>>, u: Ref<'_, lean::Level>, v: Ref<'_, lean::Level>, m: MetaRefs<'_>) -> R<Obj<IoResult<Any>>> {
    let old = m.enter(rt)?;
    let x = entered_try!(rt, old, to_level(&mut rt.host, u.erase()));
    let y = entered_try!(rt, old, to_level(&mut rt.host, v.erase()));
    let r = rt.elab().m.is_level_def_eq(x, y);
    leave(rt, old, &[])?;
    match r {
        Ok(equal) => Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(equal as usize))),
        Err(e) => io_result(ex_error(rt, e)),
    }
}
/// Direct Meta callbacks see their Core reader's trace options and append their events to its trace state.
fn traced_meta<C: Core, T>(rt: &mut Rt<H<C>>, core: Ref<'_, lean::CoreContext>, action: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    let opts = core.to_cold().options().to_owned();
    super::options::with_native(rt, opts.into_raw(), |rt| {
        let result = action(rt);
        emit_meta_traces(rt, core.raw())?;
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
/// `synthPending mvar` in the caller's `MetaM` (`m`), in the caller's environment.
fn synth_pending_of<C: Core>(rt: &mut Rt<H<C>>, mvar: Ref<'_, lean_rt::views::Name>, m: MetaRefs<'_>) -> R<Obj<IoResult<Any>>> {
    let old = m.enter(rt)?;
    let Some(&mv) = rt.host.hs.mvar_bindings().get(&lean_rt::name::NameKey(mvar.raw())) else {
        return trap(format!("synthPending of a metavariable the engine does not know: {}", lean_rt::name::name_string(mvar.raw())));
    };
    let Some(depth) = m.ctx.synth_pending_depth().small().and_then(|d| u32::try_from(d).ok()) else {
        leave(rt, old, &[])?;
        return trap("index out of range");
    };
    let env = m.csref.get_owned().borrow().env().raw();
    let r = entered_try!(rt, old, traced_meta(rt, m.cctx, |rt| {
        super::overlay::with(rt, env, |rt| Ok(rt.elab().m.synth_pending(mv, depth)))
    }));
    let e = rt.elab().m.st().mvar(mv);
    let r = match engine_err(rt, r) {
        Ok(r) => r,
        Err(e) => {
            leave(rt, old, &[])?;
            return io_result(e);
        }
    };
    leave(rt, old, &[e])?;
    Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(r as usize)))
}
// `synthInstance? (type) (maxResultSize?) (ctx) (sref) (cctx) (csref) (world)`, the contexts borrowed.
/// `synthInstance? ty` in the caller's `MetaM` (`m`).
fn synth_instance_of<C: Core>(rt: &mut Rt<H<C>>, ty: Ref<'_, lean::Expr>, m: MetaRefs<'_>) -> R<Obj<IoResult<Opt<lean::Expr>>>> {
    let old = m.enter(rt)?;
    let ty = entered_try!(rt, old, to_expr_here(rt, ty));
    // `Meta.Context.localInstances`: the context's instances Lean leaves out (`withLCtx lctx rest`, as Qq's
    // `isRedundantLocalInst?` does) are not candidates.
    let mut lean_insts: Vec<u32> = Vec::new();
    for inst in m.ctx.local_instances().iter() {
        let fv = entered_try!(rt, old, to_expr(&mut rt.host, inst.fvar().erase()));
        let st = rt.elab().m.st_ref();
        if let E::FVar(x) = st.get(fv) {
            lean_insts.push(st.fvar_root(x));
        }
    }
    let engine = &mut rt.elab().m;
    let c = engine.lctx();
    let left_out: Vec<u32> = engine.ctx_insts(c).into_iter().filter(|&x| !lean_insts.contains(&engine.st_ref().fvar_root(x))).collect();
    if !left_out.is_empty() {
        let c2 = engine.ctx_erase(c, &left_out);
        engine.set_lctx(c2);
    }
    // What Lean code brought into force in its environment (`classical`, `open … in`, its instances).
    let env = m.csref.get_owned().borrow().env().raw();
    let r = traced_meta(rt, m.cctx, |rt| {
        super::overlay::with(rt, env, |rt| {
            Ok(rt.elab().with_exporting(super::env::exporting(env), |elab| elab.m.synth_instance(ty)))
        })
    });
    rt.elab().m.set_lctx(c);
    let r = entered_try!(rt, old, r);
    let r = match engine_err(rt, r) {
        Ok(r) => r,
        Err(e) => {
            leave(rt, old, &[])?;
            return io_result(e);
        }
    };
    leave(rt, old, r.as_slice())?;
    let v = match r {
        None => Obj::none(),
        Some(e) => Obj::some(lean_expr(&mut rt.host, e)),
    };
    Ok(Obj::<IoResult<Opt<lean::Expr>>>::ok(v))
}
/// `instantiateExprMVarsImp mctx e`: `(mctx, e')`.
fn instantiate_mvars_of<C: Core>(rt: &mut Rt<H<C>>, mctx: Ref<'_, lean::MetavarContext>, e: Ref<'_, lean::Expr>) -> R<Obj<Prod<lean::MetavarContext, lean::Expr>>> {
    // Metavariable-free terms leave both the term and Lean's metavariable context unchanged.
    if (handles::expr_flags(rt, e.erase())? >> 41) & 3 == 0 {
        return Ok(Obj::pair(mctx.to_owned(), e.to_owned()));
    }
    let h = if rt.host.frozen_mctxs.is_frozen(mctx.raw()) {
        terms::instantiate_frozen_mvars(rt, mctx, e)?
    } else {
        state::sync(rt, mctx.raw())?;
        // Once Lean code assigned values of its own, a term Lean code made takes the assignments of Lean's context
        // first: a value Lean code assigned is that very term wherever it is substituted, as Lean's
        // `instantiateMVars` gives it (grind's pointer-keyed tables rely on it). What is left is the engine's to
        // instantiate when it knows the term, else Lean's context's (its delayed assignments over Lean code's own
        // variables).
        let mut term = e.to_owned();
        let mut lean_first = None;
        if rt.host.hs.lean_assigned_values && !term.borrow().is_external() {
            // Lean's context's assignments alone, as a materialized context is read.
            let lean = terms::instantiate_frozen_mvars(rt, mctx, term.borrow())?;
            if !lean.borrow().same(term.borrow()) {
                lean_first = Some(terms::instantiate_mvars_in(rt, mctx, lean.borrow())?);
            } else {
                term = lean;
            }
        }
        match lean_first {
            Some(h) => h,
            None => match handles::known_expr(&mut rt.host, term.borrow().erase())? {
                Some(x) => {
                    let r = rt.elab().m.instantiate_mvars(x);
                    lean_expr(&mut rt.host, r)
                }
                None => terms::instantiate_mvars_in(rt, mctx, term.borrow())?,
            },
        }
    };
    Ok(Obj::pair(mctx.to_owned(), h))
}

/// `instantiateLevelMVarsImp mctx l`: `(mctx, l')`.
fn instantiate_lmvars_of<C: Core>(rt: &mut Rt<H<C>>, mctx: Ref<'_, lean::MetavarContext>, l: Ref<'_, lean::Level>) -> R<Obj<Prod<lean::MetavarContext, lean::Level>>> {
    let u = l.erase();
    let data = if u.is_scalar() { 0 } else if u.is_external() { handles::level_data(rt, u)? } else { u.scalar_field::<u64>(u.num_objs(), 0) };
    // Metavariable-free levels leave both the level and Lean's metavariable context unchanged.
    if data & (1 << 32) == 0 {
        return Ok(Obj::pair(mctx.to_owned(), l.to_owned()));
    }
    let h = if rt.host.frozen_mctxs.is_frozen(mctx.raw()) {
        terms::instantiate_frozen_level(rt, mctx, l)?
    } else {
        state::sync(rt, mctx.raw())?;
        let x = to_level(&mut rt.host, u)?;
        let r = rt.elab().m.instantiate_level(x);
        level(&mut rt.host, r)
    };
    Ok(Obj::pair(mctx.to_owned(), h))
}

// Term primitives (all arguments borrowed).

/// The scopes' option objects kept by `frame_options` at most.
const FRAME_OPTIONS_KEPT: usize = 64;

/// `Leap.keptFrameOptions opts traces`: `Leap.frameOptionsOf`, kept for each options object while no trace class is
/// enabled (the scopes' options objects are the host's, memoized).
fn frame_options_of<C: Core>(rt: &mut Rt<H<C>>, opts: Ref<'_, lean::Options>, traces: Ref<'_, List<lean::Name>>) -> R<Obj<Any>> {
    let keep = traces.is_scalar();
    if keep && let Some((_, v)) = rt.host.frame_options.iter().find(|(o, _)| o.borrow().same(opts)) {
        return Ok(v.clone());
    }
    let v = lean_rt::calls::frame_options_of(rt, opts.to_owned(), traces.to_owned())?;
    if keep {
        if rt.host.frame_options.len() == FRAME_OPTIONS_KEPT {
            rt.host.frame_options.clear();
        }
        rt.host.frame_options.push((opts.to_owned(), v.clone()));
    }
    Ok(v)
}

/// `Leap.keptKeyedConfig key`: `Leap.keyedConfigOf`, kept for each key.
fn keyed_config_of<C: Core>(rt: &mut Rt<H<C>>, key: u64) -> R<Obj<lean::MetaConfigWithKey>> {
    if let Some(v) = rt.host.keyed_configs.get(&key) {
        return Ok(v.clone());
    }
    let v = lean_rt::calls::keyed_config_of(rt, key)?;
    rt.host.keyed_configs.insert(key, v.clone());
    Ok(v)
}

lean_rt::prim! {
    /// `Leap.suppressElabErrors : BaseIO Bool`: the running command's `suppressElabErrors`.
    fn suppress_elab_errors[C: Core](rt: H<C>) for lean_rt::overrides::LeapSuppressElabErrors => (_w) -> u8 {
        Ok(rt.elab().suppress_elab_errors as u8)
    }
}

/// The native elaborator's declaration name generator as Lean's `DeclNameGenerator` (`namePrefix`, `idx`,
/// `parentIdxs` innermost first).
pub(super) fn decl_ngen<C: Core>(h: &mut MetaHost<C>) -> Obj<lean::DeclNameGenerator> {
    let (base, idx, parents) = { let e = h.elab_held(); (e.aux_name_base, e.aux_name_idx, e.aux_name_parents.clone()) };
    let parents = Obj::list_of(parents.iter().rev().map(|&i| Obj::<Nat>::small(i)));
    Obj::<lean::DeclNameGenerator>::new(super::syntax::lean_name_owned(h, base), Obj::<Nat>::small(idx), parents)
}
/// Make Lean's `DeclNameGenerator` `g` the native elaborator's.
pub(super) fn set_decl_ngen<C: Core>(h: &mut MetaHost<C>, g: Ref<'_, lean::DeclNameGenerator>) -> R<()> {
    let small = |n: Ref<'_, Nat>| n.small().map_or_else(|| trap("index out of range"), Ok);
    let base = super::syntax::native_name_ref(h, g.name_prefix());
    let idx = small(g.idx())?;
    let mut parents = g.parent_idxs().iter().map(small).collect::<R<Vec<usize>>>()?;
    parents.reverse();
    let e = h.elab_held();
    e.aux_name_base = base;
    e.aux_name_idx = idx;
    e.aux_name_parents = parents;
    Ok(())
}
/// The generator of the Core state `state` (an `ST.Ref`, borrowed) becomes the native elaborator's.
pub(super) fn decl_ngen_from_core<C: Core>(h: &mut MetaHost<C>, state: O) -> R<()> {
    set_decl_ngen(h, lent_cell::<lean::CoreState>(state).get_owned().borrow().aux_decl_n_gen())
}
/// The native elaborator's generator becomes that of the Core state `state` (an `ST.Ref`, borrowed).
pub(super) fn decl_ngen_to_core<C: Core>(rt: &mut Rt<H<C>>, state: O) -> R<()> {
    let g = decl_ngen(&mut rt.host);
    lent_cell::<lean::CoreState>(state).modify(rt, |st| {
        let mut st = st.into_mut();
        st.set_aux_decl_n_gen(g);
        (st.into_obj(), ())
    })
}
/// The state reference `cell` Lean code lends for a call, borrowed while it does.
pub(super) fn lent_cell<'a, T>(cell: O) -> Ref<'a, lean_rt::view::StRef<T>> {
    // SAFETY: an `ST.Ref` Lean code passed, alive for the call.
    unsafe { Ref::from_raw(cell).cast() }
}
/// The `MetaM` reader and state references a call from Lean code passes (`Meta.Context`, its `Meta.State` reference,
/// `Core.Context`, its `Core.State` reference), borrowed for the call.
#[derive(Clone, Copy)]
pub(super) struct MetaRefs<'a> {
    pub(super) ctx: Ref<'a, lean::MetaContext>,
    pub(super) sref: Ref<'a, lean_rt::view::StRef<lean::MetaState>>,
    pub(super) cctx: Ref<'a, lean::CoreContext>,
    pub(super) csref: Ref<'a, lean_rt::view::StRef<lean::CoreState>>,
}

impl<'a> MetaRefs<'a> {
    /// The references a `MetaM` primitive's signature gives it.
    pub(super) fn of(ctx: &'a Obj<lean::MetaContext>, sref: &'a Obj<lean_rt::view::StRef<lean::MetaState>>,
        cctx: &'a Obj<lean::CoreContext>, csref: &'a Obj<lean_rt::view::StRef<lean::CoreState>>) -> Self {
        MetaRefs { ctx: ctx.borrow(), sref: sref.borrow(), cctx: cctx.borrow(), csref: csref.borrow() }
    }
    /// Those of a raw primitive's words `[ctx, sref, cctx, csref]`.
    ///
    /// # Safety
    /// The words are a `MetaM` call's references, alive for `'a`.
    pub(super) unsafe fn of_words(a: &'a [u64]) -> Self {
        unsafe { MetaRefs { ctx: Ref::from_raw(a[0] as O).cast(), sref: Ref::from_raw(a[1] as O).cast(), cctx: Ref::from_raw(a[2] as O).cast(), csref: Ref::from_raw(a[3] as O).cast() } }
    }
    /// Whether the caller's environment is one the engine elaborates in; Lean's code runs for the others.
    pub(super) fn native<C: Core>(self, rt: &Rt<H<C>>) -> bool {
        elaborates_in(rt, self.csref)
    }
    /// Set the engine up for the call (`enter`).
    pub(super) fn enter<C: Core>(self, rt: &mut Rt<H<C>>) -> R<EnteredMeta<'a>> {
        enter(rt, self)
    }
}

/// A `TermElabM` caller's Term context and state reference with its `MetaM` contexts and state references, borrowed
/// for the call.
#[derive(Clone, Copy)]
pub(super) struct TermRefs<'a> {
    tctx: Ref<'a, lean::TermContext>,
    tsref: Ref<'a, StRef<lean::TermState>>,
    m: MetaRefs<'a>,
}

impl<'a> TermRefs<'a> {
    /// Set the native elaborator up for the call (`enter_elaborator`).
    fn enter<C: Core>(self, rt: &mut Rt<H<C>>) -> R<EnteredMeta<'a>> {
        enter_elaborator(rt, self.m)
    }
}

/// Whether the environment of the Core state `csref` holds is one the engine elaborates in.
fn elaborates_in<C: Core>(rt: &Rt<H<C>>, csref: Ref<'_, lean_rt::view::StRef<lean::CoreState>>) -> bool {
    csref.with_value(rt, |st| super::env::elaborates_natively(rt, st.env().raw()))
}
/// Whether the environment of the Command state `csref` elaborates natively.
fn elaborates_command_in<C: Core>(rt: &Rt<H<C>>, csref: Ref<'_, StRef<lean::CommandState>>) -> bool {
    csref.with_value(rt, |st| super::env::elaborates_natively(rt, st.env().raw()))
}
/// `Leap.commandOptions`: the options of the innermost scope of the Command state `csref`.
fn command_options<C: Core>(rt: &Rt<H<C>>, csref: Ref<'_, StRef<lean::CommandState>>) -> R<Obj<lean::Options>> {
    csref.with_value(rt, |st| match st.scopes().uncons() {
        Some((scope, _)) => Ok(scope.opts().to_owned()),
        None => trap("a command state without scopes"),
    })
}

/// A raw result word (`ok`, `ex_error`): an `IO` result.
fn io_result<T>(r: R<u64>) -> R<Obj<IoResult<T>>> {
    // SAFETY: the words those give are owned `IO` results.
    r.map(|w| unsafe { Obj::from_raw(w as O).cast() })
}

/// Set field `field` of the structure the state reference `cell` (borrowed) holds to `v`: taken, updated in place when
/// exclusive, put back, as `ST.Ref.modify` does, also for a reference shared between threads.
pub(super) fn set_state_field<C: Core>(rt: &mut Rt<H<C>>, cell: O, field: usize, v: Obj) -> R<()> {
    lent_cell(cell).modify(rt, |st| {
        let mut st = st.unshared();
        st.set(field, v);
        (st, ())
    })
}
/// Set the generator of the Core state `state` (an `ST.Ref`, borrowed) to `g` (consumed).
pub(super) fn set_core_decl_ngen<C: Core>(rt: &mut Rt<H<C>>, state: O, g: O) -> R<()> {
    // SAFETY: the generator, owned.
    set_state_field(rt, state, 3, unsafe { Obj::from_raw(g) })
}
/// `mkAppN f args`: a left fold of Lean's application constructor over borrowed arguments.
fn mk_app_n_of<C: Core>(rt: &mut Rt<H<C>>, f: Obj<lean::Expr>, args: Ref<'_, Array<lean::Expr>>) -> R<Obj<lean::Expr>> {
    if args.is_empty() {
        return Ok(f);
    }
    let mut data = handles::expr_data(rt, f.borrow().erase())?;
    let mut f = f;
    for arg in args.iter() {
        data = lean_rt::prog::expr_app_data(data, handles::expr_data(rt, arg.erase())?);
        f = Obj::<lean::Expr>::app_impl(data, f, arg.to_owned());
    }
    Ok(f)
}

pub(super) const MAX_BVAR_RANGE: u32 = (1 << 20) - 1;

pub(super) fn objs(arr: O) -> Vec<O> {
    (0..unsafe { array_size(arr) }).map(|i| unsafe { array_get(arr, i) }).collect()
}
/// The Lean value of store term `e`.
pub(super) fn lean_expr<C: Core>(h: &mut H<C>, e: Expr) -> Obj<lean::Expr> {
    // SAFETY: `handles::expr` gives an `Expr`.
    unsafe { expr(h, e).cast() }
}
/// The store terms of `os`, when the engine has a variable for each they mention (`known_expr`).
fn known_terms<C: Core>(rt: &mut Rt<H<C>>, os: &[Ref<'_, lean::Expr>]) -> R<Option<Vec<Expr>>> {
    let mut v = Vec::with_capacity(os.len());
    for &o in os {
        match handles::known_expr(&mut rt.host, o.erase())? {
            Some(e) => v.push(e),
            None => return Ok(None),
        }
    }
    Ok(Some(v))
}
/// `instantiate` and its variants: bound variable `i` (past `s`) becomes `subst[i]`, or `subst[n - 1 - i]`
/// when `rev`.
fn inst_go<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, subst: &[Ref<'_, lean::Expr>], rev: bool) -> R<Obj<lean::Expr>> {
    if subst.is_empty() || handles::expr_range(rt, e.erase())? == 0 {
        return Ok(e.to_owned());
    }
    if let Some(native) = handles::known_expr(&mut rt.host, e.erase())?
        && let Some(mut values) = known_terms(rt, subst)?
    {
        if !rev { values.reverse(); }
        let r = rt.elab().m.st().instantiate_rev(native, &values);
        return Ok(lean_expr(&mut rt.host, r));
    }
    terms::instantiate(rt, e, 0, subst, rev)
}
/// `instantiateRange` and `instantiateRevRange`: `subst[begin..end]`, which must be within it.
fn inst_range<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, begin: Ref<'_, Nat>, end: Ref<'_, Nat>, subst: Ref<'_, Array<lean::Expr>>, rev: bool) -> R<Obj<lean::Expr>> {
    let s = subst.as_slice();
    match (begin.to_machine::<usize>(), end.to_machine::<usize>()) {
        (Some(b), Some(en)) if b <= en && en <= s.len() => inst_go(rt, e, &s[b..en], rev),
        (Some(_), Some(_)) => trap(if rev { "instantiateRevRange: invalid range" } else { "instantiateRange: invalid range" }),
        _ => trap("index out of range"),
    }
}
/// `abstract`: free variables (or metavariables) `xs` to bound variables, `xs[n - 1]` the innermost.
fn abstract_go<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, xs: &[Ref<'_, lean::Expr>]) -> R<Obj<lean::Expr>> {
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
            return Ok(lean_expr(&mut rt.host, r));
        }
    }
    // Lean code's own variables, or metavariables abstracted (`abstractM`).
    terms::abstract_(rt, e, xs)
}
/// `Expr.liftLooseBVars e s d`.
fn lift_loose_of<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, s: Ref<'_, Nat>, d: Ref<'_, Nat>) -> R<Obj<lean::Expr>> {
    let Some(d) = d.small() else { return Ok(e.to_owned()) };
    let Some(s) = s.to_machine::<u32>().filter(|_| d != 0) else { return Ok(e.to_owned()) };
    let range = handles::expr_range(rt, e.erase())?;
    if s >= range { return Ok(e.to_owned()); }
    let d: u32 = u32::try_from(d).ok().filter(|&d| d <= MAX_BVAR_RANGE.saturating_sub(range))
        .ok_or_else(|| Trap("too many bound variables".into()))?;
    match handles::known_expr(&mut rt.host, e.erase())? {
        Some(e) => {
            let r = rt.elab().m.st().lift_loose(e, s, d);
            Ok(lean_expr(&mut rt.host, r))
        }
        None => terms::lift(rt, e, s, d),
    }
}
/// `Expr.lowerLooseBVars e s d`.
fn lower_loose_of<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, s: Ref<'_, Nat>, d: Ref<'_, Nat>) -> R<Obj<lean::Expr>> {
    let Some(s) = s.to_machine::<u32>() else { return Ok(e.to_owned()) };
    let Some(d) = d.to_machine::<u32>().filter(|&d| d != 0 && d <= s) else { return Ok(e.to_owned()) };
    if s >= handles::expr_range(rt, e.erase())? { return Ok(e.to_owned()); }
    match handles::known_expr(&mut rt.host, e.erase())? {
        Some(e) => {
            let r = rt.elab().m.st().lower_loose(e, s, d);
            Ok(lean_expr(&mut rt.host, r))
        }
        None => terms::lower(rt, e, s, d),
    }
}
/// `Expr.hasLooseBVar e index`.
pub(super) fn has_loose_bvar_of<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, index: Ref<'_, Nat>) -> R<bool> {
    let Some(i) = index.to_machine::<u32>() else { return Ok(false) };
    if i >= handles::expr_range(rt, e.erase())? { return Ok(false); }
    match handles::known_expr(&mut rt.host, e.erase())? {
        Some(e) => Ok(rt.elab().m.st_ref().has_loose_bvar(e, i)),
        None => terms::has_loose_bvar(rt, e, i),
    }
}
/// `replaceImpl (f? : Expr → Option Expr) (e)`: replace subterms where `f?` gives a replacement, top-down.
/// `Expr.replaceImpl f e`: replace subterms where `f` gives a replacement, top-down.
fn replace_of<C: Core>(rt: &mut Rt<H<C>>, f: Ref<'_>, e: Ref<'_, lean::Expr>) -> R<Obj<lean::Expr>> {
    // On store terms while the replacements are terms the engine knows; on Lean objects otherwise.
    if let Some(x) = handles::known_expr(&mut rt.host, e.erase())? {
        let mut memo = rustc_hash::FxHashMap::default();
        if let Some(r) = replace_go(rt, f, x, &mut memo)? {
            // Nothing replaced: the term itself, as Lean's `replace` gives it back (`update*` keeps what did not
            // change), which `ptrEq` tells apart from a copy.
            if r == x {
                return Ok(e.to_owned());
            }
            return Ok(lean_expr(&mut rt.host, r));
        }
    }
    terms::replace_with(rt, e, f)
}
/// `None` when a replacement mentions variables the engine does not know yet.
fn replace_go<C: Core>(rt: &mut Rt<H<C>>, f: Ref<'_>, e: Expr, memo: &mut rustc_hash::FxHashMap<Expr, Expr>) -> R<Option<Expr>> {
    if let Some(&r) = memo.get(&e) {
        return Ok(Some(r));
    }
    let h = expr(&mut rt.host, e);
    let r: Obj<Opt<lean::Expr>> = rt.apply_obj(f.to_owned(), [h])?;
    let out = if let Some(v) = r.borrow().get() {
        match handles::known_expr(&mut rt.host, v.erase())? {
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
/// `Expr.findImpl? p e`, or `findExtImpl? p e` when `ext` (`p` gives a `FindStep`: `found` 0, `visit` 1, `done` 2):
/// the first subterm `p` accepts, in Lean's order.
fn find_of<C: Core>(rt: &mut Rt<H<C>>, p: Ref<'_>, e: Ref<'_, lean::Expr>, ext: bool) -> R<Obj<Opt<lean::Expr>>> {
    // Lean-owned expressions are searched in place; only external views use the native store.
    if !e.is_external() {
        return terms::find(rt, e, p, ext);
    }
    let e = to_expr(&mut rt.host, e.erase())?;
    let mut seen = rustc_hash::FxHashSet::default();
    let mut todo = vec![e];
    while let Some(x) = todo.pop() {
        if !seen.insert(x) {
            continue;
        }
        let h = lean_expr(&mut rt.host, x);
        let step: Obj = rt.apply_obj(p.to_owned(), [h.clone().erase()])?;
        match (ext, step.borrow().unbox()) {
            (false, 1) | (true, 0) => return Ok(Obj::some(h)),
            (true, 2) => continue,
            _ => {}
        }
        match rt.elab().m.st_ref().get(x) {
            E::App(mut g, y) if ext => {
                todo.push(y);
                while let E::App(f, a) = rt.elab().m.st_ref().get(g) {
                    todo.push(a);
                    g = f;
                }
                todo.push(g);
            }
            E::App(g, y) => todo.extend([y, g]),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([b, t]),
            E::Let(_, t, v, b, _) => todo.extend([b, v, t]),
            E::Proj(_, _, y) | E::MData(_, y) => todo.push(y),
            _ => {}
        }
    }
    Ok(Obj::none())
}

/// `evalTactic stx` in the caller's `TacticM` (`tctx`, `goals_ref`, `t`): the elaborator's tactic, on the goals of
/// `Tactic.State`.
fn eval_tactic_of<C: Core>(rt: &mut Rt<H<C>>, stx: Ref<'_, lean::Syntax>, tctx: Ref<'_, lean::TacticContext>, goals_ref: Ref<'_, StRef<List<lean::MVarId>>>, t: TermRefs<'_>) -> R<Obj<IoResult<Any>>> {
    let old = t.enter(rt)?;
    let stx = entered_try!(rt, old, super::syntax::of_lean(&mut rt.host, stx.erase()));
    // `Tactic.State` has one field, so its reference holds the goal list itself.
    let mut goals = entered_try!(rt, old, super::goals_of(&mut rt.host, goals_ref.get_owned().borrow().raw()));
    let trees0 = info_mark(rt);
    let realized0 = realization_marks(rt);
    // `evalTactic`'s `withRef` falls back to the caller's reference when the tactic has no position.
    let outer_ref = if stx.head_pos().is_none() {
        let reference = entered_try!(rt, old, super::syntax::of_lean(&mut rt.host, t.m.cctx.ref_().erase()));
        Some(std::mem::replace(&mut rt.elab().reference, reference))
    } else { None };
    let outer_recover = std::mem::replace(&mut rt.elab().tactic_recover, tctx.recover());
    let r = super::term_reader::with_caller(rt, t.tctx, t.m.cctx, |rt| with_error_recovery(rt, t.tctx, |rt|
        super::options::with_core(rt, t.m.cctx.raw(), t.m.csref.raw(), |e| {
            let lctx = e.m.lctx();
            e.with_tactic_context(lctx, |e| e.eval_tactic(&stx, &mut goals))
        }))).and_then(|r| r);
    if let Some(reference) = outer_ref { rt.elab().reference = reference; }
    let r = r.and_then(|r| commit_command_aux(rt, t.m.cctx.raw(), t.m.csref.raw()).map(|c| r.and_then(|x| c.map(|()| x))));
    rt.elab().tactic_recover = outer_recover;
    let r = entered_try!(rt, old, r);
    if rt.trace_frames
        && let Err(e) = &r
    {
        eprintln!("[meta] evalTactic `{}` failed: {e:?}", rt.elab().text(&stx).chars().take(200).collect::<String>());
    }
    let roots: Vec<Expr> = goals.iter().map(|&g| rt.elab().m.st().mvar(g)).collect();
    leave(rt, old, &roots)?;
    hand_realizations(rt, realized0, t.m.csref.raw());
    hand_info_trees(rt, trees0, t.m)?;
    let gl = super::lean_goals(&mut rt.host, &goals);
    drop(goals_ref.swap(rt, gl)?);
    match r {
        Ok(()) => Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(0))),
        Err(e) => io_result(ex_error(rt, e)),
    }
}

/// The native elaborator's metavariable error registrations made since `mark`, into the Lean caller's term state (the
/// reference `term_ref`), where Lean's `logUnassignedUsingErrorInfos` reads them.
fn hand_mvar_errors<C: Core>(rt: &mut Rt<H<C>>, mark: &crate::elab::mvar_errors::MVarErrorsMark, tsref: Ref<'_, StRef<lean::TermState>>) -> R<()> {
    use crate::elab::mvar_errors::ExportedKind;
    let (infos, names) = rt.elab().mvar_errors.since(mark);
    // Only metavariables the caller's context still declares: a backtracking point can drop one after its registration.
    let declared = |rt: &mut Rt<H<C>>, id: u32| rt.elab().m.mdecl(id).declared();
    let infos: Vec<_> = infos.into_iter().filter(|(id, _, _)| declared(rt, *id)).collect();
    let names: Vec<_> = names.into_iter().filter(|(id, _)| declared(rt, *id)).collect();
    if infos.is_empty() && names.is_empty() {
        return Ok(());
    }
    let mvar = |rt: &mut Rt<H<C>>, id: u32| { let e = rt.elab().m.st().mvar(id); lean_expr(&mut rt.host, e) };
    let mut objs = Vec::with_capacity(infos.len());
    for (id, reference, kind) in infos {
        let m = mvar(rt, id);
        let r = lean_syntax(&mut rt.host, &reference);
        let info = match kind {
            ExportedKind::Hole => lean_rt::calls::mvar_error_hole(rt, m.borrow(), r)?,
            ExportedKind::ImplicitArg(ctx, app) => {
                let lctx = super::state::lean_lctx(rt, ctx)?;
                let app = lean_expr(&mut rt.host, app);
                lean_rt::calls::mvar_error_implicit_arg(rt, m.borrow(), r, lctx, app)?
            }
            ExportedKind::Custom(data) => {
                let msg = native_msg(rt, &data)?;
                lean_rt::calls::mvar_error_custom(rt, m.borrow(), r, msg)?
            }
        };
        objs.push(info);
    }
    let mut pairs = Vec::with_capacity(names.len());
    for (id, n) in names {
        let m = mvar(rt, id);
        pairs.push(Obj::pair(m, super::syntax::lean_name_owned(&mut rt.host, n)));
    }
    let (objs, pairs) = (Obj::array_of(objs.into_iter()), Obj::array_of(pairs.into_iter()));
    tsref.take_with(rt, |rt, state| Ok((lean_rt::calls::add_mvar_error_infos(rt, state, objs.borrow(), pairs.borrow())?, ())))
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
fn hand_info_trees<C: Core>(rt: &mut Rt<H<C>>, mark: InfoMark, m: MetaRefs<'_>) -> R<()> {
    let trees = rt.elab().info.trees.split_off(mark.trees);
    let filled: Vec<(u32, std::rc::Rc<crate::elab::info_tree::Tree>)> = rt.elab().info.assignment.iter()
        .filter(|&(m, t)| t.is_tactic_block() && mark.assignment.get(m).is_none_or(|old| !std::rc::Rc::ptr_eq(old, t)))
        .map(|(&m, t)| (m, t.clone()))
        .collect();
    // The Meta state is read, not written, while its trees go to the Core state.
    let st = m.sref.get_owned();
    super::info::push_core_trees(rt, m.csref.raw(), st.borrow().mctx().raw(), &trees, &filled)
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
            let extra: Obj<Opt<Any>> = match note {
                None => Obj::none(),
                Some(crate::meta::InstanceNote::Text(s)) => Obj::some(lean_rt::calls::instance_note_of_string(rt, Obj::string_of(s))?.erase()),
                Some(crate::meta::InstanceNote::Lean(m)) => Obj::some(m.clone()),
                Some(crate::meta::InstanceNote::Numeral(v, ty)) => {
                    let ty = lean_expr(&mut rt.host, *ty);
                    Obj::some(lean_rt::calls::numeral_instance_note(rt, Obj::string_of(v), ty)?.erase())
                }
            };
            args.push(State(extra.into_raw()));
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
    use crate::meta::Ex;
    let ex: Obj = match e {
        Ex::Error(msg) => match observed_structure(rt, &msg)? {
            None => {
                // A plain error at the reference it has.
                let text = super::messages::error_text(rt, &msg).to_owned();
                let Some(reference) = msg.reference().cloned() else { return meta_error(rt, &text) };
                let reference = lean_syntax(&mut rt.host, &reference);
                lean_rt::calls::mk_error_at(rt, reference, Obj::string_of(&text))?
            }
            Some(data) => {
                let reference = msg.reference().cloned().unwrap_or_else(|| rt.elab().get_ref().clone());
                data.bind(rt, &reference)?;
                let reference = lean_syntax(&mut rt.host, &reference);
                // `Exception.error ref msg`.
                Obj::ctor(0, [reference.erase(), data.data(rt)?.into_obj()], 0)
            }
        },
        Ex::AutoBound(n) => {
            let n = super::syntax::lean_name_owned(&mut rt.host, n);
            lean_rt::calls::mk_auto_bound_exception(rt, n)?
        }
        Ex::Stuck => lean_rt::calls::mk_stuck_exception(rt, Obj::scalar(0))?,
        Ex::Postpone => lean_rt::calls::mk_postpone_exception(rt, Obj::scalar(0))?,
        Ex::AbortTerm => lean_rt::calls::mk_abort_term_exception(rt, Obj::scalar(0))?,
        Ex::Abort => lean_rt::calls::mk_abort_command_exception(rt, Obj::scalar(0))?,
        Ex::AbortTactic => lean_rt::calls::mk_abort_tactic_exception(rt, Obj::scalar(0))?,
        Ex::Internal(ex) => ex.value.into_obj(),
        Ex::UnsupportedSyntax => lean_rt::calls::mk_unsupported_syntax_exception(rt, Obj::scalar(0))?,
    };
    Ok(Obj::<IoResult<Any>>::error(ex).into_raw() as u64)
}

/// The Lean syntax of `s`, owned.
pub(super) fn lean_syntax<C: Core>(h: &mut H<C>, s: &crate::syntax::Syntax) -> Obj<lean::Syntax> {
    // SAFETY: `syntax::to_lean` gives an owned `Syntax`.
    unsafe { Obj::from_raw(super::syntax::to_lean(h, s)).cast() }
}

#[derive(Clone, Copy)]
enum CommandEntry {
    Command,
    Declaration,
}

// A Lean command calls a native elaborator in its own scope and environment. The macro scopes continue from the
// caller and back; the native elaborator and the Lean code it runs have metavariable versions of their own.
fn elab_command_of<C: Core>(rt: &mut Rt<H<C>>, syntax: Ref<'_, lean::Syntax>, cctx: Ref<'_, lean::CommandContext>, csref: Ref<'_, StRef<lean::CommandState>>, entry: CommandEntry) -> R<Obj<IoResult<Any>>> {
    let a = [syntax.raw() as u64, cctx.raw() as u64, csref.raw() as u64, bx(0) as u64];
    let s_ref = csref.raw();
    let stx = super::parser::decode_stx(&mut rt.host, syntax.raw())?;
    let suppress = cctx.suppress_elab_errors();
    super::advance_macro_scope(csref.get_owned().borrow().next_macro_scope().raw())?;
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
    let r = forwarded_command(rt, syntax, cctx, csref, &stx, entry);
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
    let scopes = super::scopes::all(rt);
    let (scopes, set) = match scopes {
        Ok(l) => (Ok(()), Some(l)),
        Err(e) => (Err(e), None),
    };
    csref.modify(rt, |st| {
        let mut st = st.into_mut();
        st.set_next_macro_scope(Obj::<Nat>::small(crate::elab::hygiene::next_scope() as usize));
        if let Some(l) = set { st.set_scopes(l); }
        (st.into_obj(), ())
    })?;
    scopes?;
    messages?;
    match r? {
        Ok(Some(report)) => match entry {
            CommandEntry::Command => io_result(super::kernel_exception::log(rt, &a, &report)),
            CommandEntry::Declaration => {
                let opts = command_options(rt, csref)?;
                io_result(super::kernel_exception::kernel_error(rt, Some(&report), "", opts.borrow().raw()))
            }
        },
        Ok(None) => Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(0))),
        Err(ex) => io_result(ex_error(rt, ex)),
    }
}

/// The command `stx` elaborated for the Lean caller of `elab_command` (its arguments `a`), in the namespace and
/// visibility of the caller's innermost scope: its kernel diagnostic, if the kernel refused a declaration.
/// Its info trees and parser entries are the caller's.
fn forwarded_command<C: Core>(rt: &mut Rt<H<C>>, syntax: Ref<'_, lean::Syntax>, cctx: Ref<'_, lean::CommandContext>, csref: Ref<'_, StRef<lean::CommandState>>, stx: &crate::parse::stx::Stx, entry: CommandEntry) -> R<crate::meta::R<Option<crate::kernel::report::Report>>> {
    let s_ref = csref.raw();
    super::take_up_before_native(rt, s_ref)?;
    let state = csref.get_owned();
    let env = state.borrow().env().raw();
    // The command elaborates in the caller's environment: what Lean code added that it no longer sees is gone
    // (`#eval` runs its action after dropping its `_eval`; the engine does not see its constants, `enter_caller`), and
    // the command's epochs descend from that environment's, so that none of them brings it back.
    super::env::select_constants_epoch(rt, env);
    super::layers::select_environment(rt, env, super::layers::Selection::After(0)).map_err(lean_rt::interp::Trap)?;
    // In the caller's scopes (`Command.State.scopes`), which Lean code may have changed (`withWeakNamespace`,
    // `withScope`, `modifyScope`, the commands it ran).
    let outer_options = super::env::State(super::options::caller(rt)?.into_raw());
    if let Err(e) = super::scopes::set_native(rt, state.borrow().scopes())? {
        return Ok(Err(e));
    }
    let opts = super::env::State(command_options(rt, csref)?.into_raw());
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
        super::overlay::with(rt, env, |rt| {
            super::env::with_forwarded_extensions(rt, env, |rt| {
                super::options::with_native_from(rt, outer_options, opts, |rt| {
                    let el = rt.elab();
                    // In the caller's environment's scope, public when it `isExporting` (`withExporting`).
                    let exporting = el.exporting();
                    let outer = std::mem::replace(&mut el.command_exporting, super::env::exporting(env));
                    // The forwarded command publishes its own namespaces to the caller's environment.
                    let mut outer_namespaces = std::mem::take(&mut el.new_namespaces);
                    let r = elaborate_forwarded(rt, cctx, csref, stx, entry).map_err(crate::meta::Ex::trap);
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
        let out = rt.call_borrowing(f, &[arr as u64, syntax.raw() as u64, cctx.raw() as u64, s_ref as u64, bx(0) as u64]);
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
    rt: &mut Rt<H<C>>, cctx: Ref<'_, lean::CommandContext>, csref: Ref<'_, StRef<lean::CommandState>>, stx: &crate::parse::stx::Stx, entry: CommandEntry,
) -> R<crate::meta::R<()>> {
    match entry {
        CommandEntry::Command => Ok(rt.elab().elab_nested_command(stx)),
        CommandEntry::Declaration => {
            let small = |n: Ref<'_, Nat>| n.small().map_or_else(|| trap("index out of range"), |v| Ok(v as u64));
            let context = lean_rt::calls::command_declaration_context(rt, cctx)?;
            let reference = super::syntax::of_lean(&mut rt.host, context.borrow().fst().erase())?;
            let state = csref.raw();
            let reader = context.borrow().snd();
            let scope = small(reader.fst())?;
            let current = small(reader.snd())?;
            let limit = csref.with_value(rt, |st| small(st.max_rec_depth()))?;
            let depth = crate::core::RecursionDepth {
                current: u32::try_from(current).unwrap_or(u32::MAX),
                limit: Some(u32::try_from(limit).unwrap_or(u32::MAX)),
            };
            let el = rt.elab();
            let saved = (el.aux_name_base, el.aux_name_idx, std::mem::take(&mut el.aux_name_parents));
            let result = set_decl_ngen(&mut rt.host, csref.get_owned().borrow().aux_decl_n_gen()).and_then(|()| {
                let outer = std::mem::replace(&mut rt.elab().command_scope, scope);
                let outer_depth = rt.elab().m.replace_recursion_depth(depth);
                let result = super::traces::with_command_traces(rt, state, |rt| {
                    rt.elab().elab_nested_declaration(stx, &reference)
                });
                rt.elab().m.replace_recursion_depth(outer_depth);
                rt.elab().command_scope = outer;
                let generator = decl_ngen(&mut rt.host);
                csref.modify(rt, |st| {
                    let mut st = st.into_mut();
                    st.set_aux_decl_n_gen(generator);
                    (st.into_obj(), ())
                })?;
                result
            });
            let el = rt.elab();
            (el.aux_name_base, el.aux_name_idx, el.aux_name_parents) = saved;
            result
        }
    }
}



/// Use the Lean caller's recovery policy (`Term.Context.errToSorry`) for the entire native term operation, including
/// postponed work.
fn with_error_recovery<C: Core, T>(rt: &mut Rt<H<C>>, tctx: Ref<'_, lean::TermContext>, f: impl FnOnce(&mut Rt<H<C>>) -> T) -> T {
    let outer = std::mem::replace(&mut rt.elab().err_to_sorry, tctx.err_to_sorry());
    let result = f(rt);
    rt.elab().err_to_sorry = outer;
    result
}

/// The caller's `Term.Context.ignoreTCFailures` for the native operation; returns the native caller's.
fn enter_ignore_tc_failures<C: Core>(rt: &mut Rt<H<C>>, tctx: Ref<'_, lean::TermContext>) -> bool {
    std::mem::replace(&mut rt.elab().ignore_tc_failures, tctx.ignore_t_c_failures())
}

/// `withAutoBoundImplicit`, the variables it bound so far. An empty scope with `autoImplicit` off still
/// affects unknown-identifier diagnostics. Return the native caller's context for restoration.
fn enter_auto_bound<C: Core>(rt: &mut Rt<H<C>>, tctx: Ref<'_, lean::TermContext>) -> R<Option<Vec<Expr>>> {
    let bound = match tctx.auto_bound_implicit_context().get() {
        None => None,
        Some(ctx) if !ctx.auto_implicit_enabled() => Some(Vec::new()),
        Some(ctx) => {
            let mut xs = Vec::new();
            state::pa_elems(ctx.bound_variables(), &mut xs);
            Some(xs.into_iter().map(|x| to_expr(&mut rt.host, x.erase())).collect::<R<Vec<_>>>()?)
        }
    };
    Ok(std::mem::replace(&mut rt.elab().auto_bound, bound))
}


/// The native elaborator's universe names are the caller's `Term.State.levelNames` (`tsref`) while `f` runs, and what
/// it changed of them goes back there.
fn with_term_levels<C: Core, T>(rt: &mut Rt<H<C>>, tsref: Ref<'_, StRef<lean::TermState>>, f: impl FnOnce(&mut Rt<H<C>>) -> T) -> T {
    let names = super::frame::decode_levels(rt, tsref.get_owned().borrow().level_names());
    let saved = std::mem::replace(&mut rt.elab().level_names, names.clone());
    let result = f(rt);
    if rt.elab().level_names != names {
        let current = rt.elab().level_names.clone();
        let levels = super::frame::encode_levels(rt, &current);
        tsref.modify(rt, |st| {
            let mut st = st.into_mut();
            st.set_level_names(levels);
            (st.into_obj(), ())
        }).expect("the term state holds the level names Lean code set");
    }
    rt.elab().level_names = saved;
    result
}

/// `Term.elabTerm stx expectedType? catchExPostpone implicitLambda` in the caller's `TermElabM` (`t`): the native term
/// elaborator.
fn elab_term_of<C: Core>(rt: &mut Rt<H<C>>, stx: Ref<'_, lean::Syntax>, expected: Ref<'_, Opt<lean::Expr>>, catch: bool, implicit: bool, t: TermRefs<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    let old = t.enter(rt)?;
    let stx = entered_try!(rt, old, super::syntax::of_lean(&mut rt.host, stx.erase()));
    let expected = match expected.get() {
        None => None,
        Some(x) => Some(entered_try!(rt, old, to_expr(&mut rt.host, x.erase()))),
    };
    // `Term.Context.mayPostpone` and `holesAsSyntheticOpaque`: the caller's, as Lean's `elabTerm` runs under them.
    let (may_postpone, holes_opaque) = (t.tctx.may_postpone(), t.tctx.holes_as_synthetic_opaque());
    let aux0 = entered_try!(rt, old, enter_aux_decls(rt, t.m.ctx));
    let auto = enter_auto_bound(rt, t.tctx);
    if auto.is_err() {
        std::rc::Rc::make_mut(&mut rt.elab().aux_rec_decls).truncate(aux0);
    }
    let outer_auto = entered_try!(rt, old, auto);
    let outer = std::mem::replace(&mut rt.elab().may_postpone, may_postpone);
    let outer_holes = std::mem::replace(&mut rt.elab().holes_as_synthetic_opaque, holes_opaque);
    let outer_sorry = std::mem::replace(&mut rt.elab().err_to_sorry, t.tctx.err_to_sorry());
    let outer_ignore = enter_ignore_tc_failures(rt, t.tctx);
    let trees0 = info_mark(rt);
    let errors0 = rt.elab().mvar_errors.mark();
    let realized0 = realization_marks(rt);
    let let_recs0 = rt.elab().let_recs_to_lift.len();
    let r = super::term_reader::with_caller(rt, t.tctx, t.m.cctx, |rt|
        with_error_recovery(rt, t.tctx, |rt| with_term_levels(rt, t.tsref, |rt|
            super::options::with_core(rt, t.m.cctx.raw(), t.m.csref.raw(), |e| e.elab_term(&stx, expected, catch, implicit))))).and_then(|r| r);
    std::rc::Rc::make_mut(&mut rt.elab().aux_rec_decls).truncate(aux0);
    let r = r.and_then(|r| commit_command_aux(rt, t.m.cctx.raw(), t.m.csref.raw()).map(|c| r.and_then(|x| c.map(|()| x))));
    rt.elab().may_postpone = outer;
    rt.elab().holes_as_synthetic_opaque = outer_holes;
    rt.elab().err_to_sorry = outer_sorry;
    rt.elab().ignore_tc_failures = outer_ignore;
    rt.elab().auto_bound = outer_auto;
    let r = entered_try!(rt, old, r);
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
    let let_recs = if rt.host.term_states.is_root(t.tsref.raw()) {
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
    leave(rt, old, &roots)?;
    hand_info_trees(rt, trees0, t.m)?;
    hand_realizations(rt, realized0, t.m.csref.raw());
    hand_mvar_errors(rt, &errors0, t.tsref)?;
    if !let_recs.is_empty() {
        let registered = hand_let_recs(rt, let_recs, t)?;
        if let lean::EstOutView::Error(e) = registered.borrow().view() {
            return Ok(Obj::<IoResult<lean::Expr>>::error(e.field0().to_owned()));
        }
    }
    match r {
        Ok(e) => Ok(Obj::<IoResult<lean::Expr>>::ok(lean_expr(&mut rt.host, e))),
        Err(e) => io_result(ex_error(rt, e)),
    }
}

/// `Leap.registerNativeLetRecs` on the `let rec` blocks `blocks` in the caller's term state (`t`): its `TermElabM`
/// result.
fn hand_let_recs<C: Core>(rt: &mut Rt<H<C>>, blocks: Vec<Vec<crate::elab::let_rec::LetRecToLift>>, t: TermRefs<'_>) -> R<Obj<IoResult<Any>>> {
    let stx = |rt: &mut Rt<H<C>>, s: &crate::syntax::Syntax| lean_syntax(&mut rt.host, s);
    let name = |rt: &mut Rt<H<C>>, n: crate::name::Name| super::syntax::lean_name_owned(&mut rt.host, n);
    let mut objs = Vec::with_capacity(blocks.len());
    for block in blocks {
        let mut recs = Vec::with_capacity(block.len());
        for l in block {
            let (fvar, mvar) = { let st = rt.elab().m.st(); (st.fvar(l.fvar), st.mvar(l.mvar)) };
            let lctx = state::lean_lctx(rt, l.lctx)?;
            let insts = state::lean_insts(rt, l.lctx)?;
            let attrs = Obj::array_of(l.attrs.iter().map(|s| stx(rt, s)).collect::<Vec<_>>().into_iter());
            let parent = if l.parent_name.is_anon() { Obj::none() } else { Obj::some(name(rt, l.parent_name)) };
            let doc = match &l.doc { None => Obj::none(), Some(d) => Obj::some(stx(rt, d)) };
            recs.push(Obj::<lean::LeapNativeLetRec>::new(
                stx(rt, &l.ref_), lean_expr(&mut rt.host, fvar), attrs, name(rt, l.short), name(rt, l.decl_name), parent,
                lctx, insts, lean_expr(&mut rt.host, l.ty), lean_expr(&mut rt.host, l.val), lean_expr(&mut rt.host, mvar),
                stx(rt, &l.termination.ref_), Obj::<Nat>::small(l.termination.extra_params), stx(rt, &l.binders), doc,
            ));
        }
        objs.push(Obj::array_of(recs.into_iter()));
    }
    let blocks = Obj::array_of(objs.into_iter());
    lean_rt::calls::register_native_let_recs(rt, blocks.borrow(), t.tctx, t.tsref, t.m.ctx, t.m.sref, t.m.cctx, t.m.csref, Erased)
}



/// A native term elaborator `call` on `expected` in the caller's `TermElabM` (`t`), in its term state, under its
/// `Term.Context.mayPostpone`.
fn term_callback_of<C: Core>(rt: &mut Rt<H<C>>, expected: Ref<'_, Opt<lean::Expr>>, t: TermRefs<'_>,
    call: impl FnOnce(&mut Rt<H<C>>, Option<Expr>) -> R<crate::meta::R<Expr>>,
) -> R<Obj<IoResult<lean::Expr>>> {
    with_term_state(rt, t.tsref.raw(), |rt| term_callback_body(rt, expected, t, call))
}

fn term_callback_body<C: Core>(rt: &mut Rt<H<C>>, expected: Ref<'_, Opt<lean::Expr>>, t: TermRefs<'_>,
    call: impl FnOnce(&mut Rt<H<C>>, Option<Expr>) -> R<crate::meta::R<Expr>>,
) -> R<Obj<IoResult<lean::Expr>>> {
    let old = t.enter(rt)?;
    let expected = match expected.get() {
        None => None,
        Some(x) => Some(entered_try!(rt, old, to_expr(&mut rt.host, x.erase()))),
    };
    let may_postpone = t.tctx.may_postpone();
    let aux0 = entered_try!(rt, old, enter_aux_decls(rt, t.m.ctx));
    let auto = enter_auto_bound(rt, t.tctx);
    if auto.is_err() {
        std::rc::Rc::make_mut(&mut rt.elab().aux_rec_decls).truncate(aux0);
    }
    let outer_auto = entered_try!(rt, old, auto);
    let outer = std::mem::replace(&mut rt.elab().may_postpone, may_postpone);
    let trees0 = info_mark(rt);
    let errors0 = rt.elab().mvar_errors.mark();
    let realized0 = realization_marks(rt);
    let r = super::term_reader::with_caller(rt, t.tctx, t.m.cctx, |rt| with_error_recovery(rt, t.tctx, |rt| with_term_levels(rt, t.tsref, |rt|
        super::options::with_core_rt(rt, t.m.cctx.raw(), t.m.csref.raw(), |rt| call(rt, expected))))).and_then(|r| r);
    std::rc::Rc::make_mut(&mut rt.elab().aux_rec_decls).truncate(aux0);
    let r = r.and_then(|r| commit_command_aux(rt, t.m.cctx.raw(), t.m.csref.raw()).map(|c| r.and_then(|x| c.map(|()| x))));
    rt.elab().may_postpone = outer;
    rt.elab().auto_bound = outer_auto;
    let r = entered_try!(rt, old, r);
    leave(rt, old, r.as_ref().ok().copied().as_slice())?;
    hand_info_trees(rt, trees0, t.m)?;
    hand_realizations(rt, realized0, t.m.csref.raw());
    hand_mvar_errors(rt, &errors0, t.tsref)?;
    match r {
        Ok(e) => Ok(Obj::<IoResult<lean::Expr>>::ok(lean_expr(&mut rt.host, e))),
        Err(e) => io_result(ex_error(rt, e)),
    }
}
fn postpone(b: u8) -> crate::elab::Postpone {
    match b {
        0 => crate::elab::Postpone::Yes,
        1 => crate::elab::Postpone::No,
        _ => crate::elab::Postpone::Partial,
    }
}
/// Run synthesis on the current term state's pending metavariables, including those registered in Lean, in the
/// caller's `TermElabM` (`t`).
fn synthesize_of<C: Core>(
    rt: &mut Rt<H<C>>, t: TermRefs<'_>, run: impl FnOnce(&mut Elab<C>) -> crate::meta::R<usize>,
) -> R<Obj<IoResult<Any>>> {
    let out = lean_rt::calls::take_pending(rt, t.tctx, t.tsref, t.m.ctx, t.m.sref, t.m.cctx, t.m.csref, Erased)?;
    let pending = match out.borrow().view() {
        lean::EstOutView::Error(e) => return Ok(Obj::<IoResult<Any>>::error(e.field0().to_owned())),
        lean::EstOutView::Ok(v) => v.field0().raw(),
    };
    let old = t.enter(rt)?;
    let outer_ignore = enter_ignore_tc_failures(rt, t.tctx);
    let r = super::register_pending(rt, pending);
    drop(out);
    let trees0 = info_mark(rt);
    let r = r.and_then(|()| super::term_reader::with_caller(rt, t.tctx, t.m.cctx, |rt| with_error_recovery(rt, t.tctx, |rt|
        super::options::with_core(rt, t.m.cctx.raw(), t.m.csref.raw(), run)))).and_then(|r| r);
    let r = r.and_then(|r| commit_command_aux(rt, t.m.cctx.raw(), t.m.csref.raw()).map(|k| r.and_then(|x| k.map(|()| x))));
    rt.elab().ignore_tc_failures = outer_ignore;
    let r = entered_try!(rt, old, r);
    leave(rt, old, &[])?;
    hand_info_trees(rt, trees0, t.m)?;
    match r {
        Ok(value) => Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(value))),
        Err(e) => io_result(ex_error(rt, e)),
    }
}

/// A `TermElabM` read of the term state's error registries: `f` in the caller's `TermElabM` (`t`), under its term
/// reader and Core context.
fn term_registry_of<C: Core, T>(
    rt: &mut Rt<H<C>>, t: TermRefs<'_>, f: impl FnOnce(&mut Rt<H<C>>) -> R<crate::meta::R<T>>,
) -> R<crate::meta::R<T>> {
    let old = t.enter(rt)?;
    let r = super::term_reader::with_caller(rt, t.tctx, t.m.cctx, |rt|
        super::options::with_core_rt(rt, t.m.cctx.raw(), t.m.csref.raw(), f)).and_then(|r| r);
    let r = entered_try!(rt, old, r);
    leave(rt, old, &[])?;
    Ok(r)
}

/// A registration of Lean code (`registerMVarErrorInfo`, `registerMVarArgName`, `registerLevelMVarErrorInfo`, each
/// variant of which passes the term state `ts_ref`) in that term state's registries.
fn register_in<C: Core>(rt: &mut Rt<H<C>>, ts_ref: Ref<'_>, make: impl FnOnce(&mut Rt<H<C>>) -> R<super::LeanRegistration>) -> R<Obj<IoResult<Any>>> {
    with_term_state(rt, ts_ref.raw(), |rt| {
        let registration = make(rt)?;
        rt.elab().push_lean_registration(registration);
        Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(0)))
    })
}

/// `Term.logUnassignedUsingErrorInfos pendingMVarIds extraMsg?` in the caller's `TermElabM` (`t`).
fn log_unassigned_using_error_infos_of<C: Core>(rt: &mut Rt<H<C>>, pending: Ref<'_, Array<lean::Name>>, extra: Ref<'_, Opt<lean::MessageData>>, t: TermRefs<'_>) -> R<Obj<IoResult<Any>>> {
    let r = term_registry_of(rt, t, |rt| {
        let pending = pending.iter().map(|n| super::registry::mvar_of(rt, n, false)).collect::<R<Vec<_>>>()?;
        let extra = match extra.get() {
            None => None,
            Some(m) => Some(super::registry::lean_message(rt, m.erase())?),
        };
        Ok(rt.elab().log_unassigned_using_error_infos(&pending, extra))
    })?;
    match r {
        Ok(logged) => Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(usize::from(logged)))),
        Err(e) => io_result(ex_error(rt, e)),
    }
}

/// `Term.logUnassignedLevelMVarsUsingErrorInfos pendingLevelMVarIds` in the caller's `TermElabM` (`t`).
fn log_unassigned_levels_of<C: Core>(rt: &mut Rt<H<C>>, pending: Ref<'_, Array<lean::Name>>, t: TermRefs<'_>) -> R<Obj<IoResult<Any>>> {
    let r = term_registry_of(rt, t, |rt| {
        let pending = pending.iter().map(|n| super::registry::mvar_of(rt, n, true)).collect::<R<Vec<_>>>()?;
        Ok(rt.elab().log_unassigned_levels(&pending))
    })?;
    match r {
        Ok(logged) => Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(usize::from(logged)))),
        Err(e) => io_result(ex_error(rt, e)),
    }
}

/// `mkLambdaFVars`/`mkForallFVars` of `xs` over `e` with the flags `o` in the caller's `MetaM` (`m`): the engine's
/// `mkBinding`.
fn binding_of<C: Core>(rt: &mut Rt<H<C>>, xs: Ref<'_, Array<lean::Expr>>, e: Obj<lean::Expr>, o: crate::meta::binding::BindingOpts, m: MetaRefs<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    use crate::meta::binding::Bound;
    if xs.is_empty() {
        return Ok(Obj::<IoResult<lean::Expr>>::ok(e));
    }
    let old = enter_independent(rt, m)?;
    let mut bound = Vec::with_capacity(xs.len());
    for x in xs.iter() {
        let x = entered_try!(rt, old, to_expr_here(rt, x));
        bound.push(match rt.elab().m.st_ref().get(x) {
            E::FVar(i) => Bound::FVar(i),
            E::MVar(m) => Bound::MVar(m),
            _ => return abort(rt, old, lean_rt::interp::Trap("mkBinding of a term that is neither a free variable nor a metavariable".into())),
        });
    }
    let body = entered_try!(rt, old, to_expr_here(rt, e.borrow()));
    // Lean's `mkFreshBinderName` for each bound metavariable without a user name, from the last to the first.
    let anonymous = bound.iter().filter(|x| matches!(x, Bound::MVar(m) if rt.elab().m.mdecl(*m).user_name == crate::name::Name::ANON)).count();
    let mut fresh = Vec::with_capacity(anonymous);
    for _ in 0..anonymous {
        let name = m.csref.take_with(rt, |rt, st| {
            let out = lean_rt::calls::fresh_binder_name(rt, m.cctx.to_owned(), st)?;
            Ok((out.borrow().snd().to_owned(), out.borrow().fst().to_owned()))
        });
        let name = entered_try!(rt, old, name);
        fresh.push(super::syntax::native_name_ref(&mut rt.host, name.borrow()));
    }
    let before = rt.elab().m.num_mvars();
    let r = rt.elab().m.mk_binding_vars(&bound, body, o, &fresh);
    let after = rt.elab().m.num_mvars();
    if after > before {
        // The engine's new metavariables take the names the Core state's generator gives next.
        let core = m.csref.get_owned();
        let ngen = core.borrow().ngen();
        let first = entered_try!(rt, old, ngen.idx().small().map_or_else(|| trap("name generator index out of range"), Ok));
        for i in before..after {
            let name = Obj::<lean::Name>::num(ngen.name_prefix().to_owned(), Obj::<Nat>::small(first + i - before));
            rt.host.hs.binding_mvar_name(i as u32, name.into_raw());
        }
        drop(core);
        entered_try!(rt, old, advance_ngen(rt, m.csref, (after - before) as u64));
    }
    leave(rt, old, r.as_ref().ok().copied().as_slice())?;
    match r {
        Ok(e) => Ok(Obj::<IoResult<lean::Expr>>::ok(lean_expr(&mut rt.host, e))),
        Err(e) => io_result(ex_error(rt, e)),
    }
}
fn binder_info(b: u8) -> crate::expr::BI {
    match b {
        0 => crate::expr::BI::Default,
        1 => crate::expr::BI::Implicit,
        2 => crate::expr::BI::StrictImplicit,
        _ => crate::expr::BI::Inst,
    }
}

/// `Match.getEquationsForImpl matchDeclName` in the caller's `MetaM` (`m`): the native elaborator's equations and
/// splitter of the matcher, realized on demand as Lean's, as Lean's `MatchEqns`.
fn get_match_equations_of<C: Core>(rt: &mut Rt<H<C>>, name: Ref<'_, lean::Name>, m: MetaRefs<'_>) -> R<Obj<IoResult<lean::MetaMatchMatchEqns>>> {
    let old = enter_independent(rt, m)?;
    let n = super::syntax::native_name_ref(&mut rt.host, name);
    // `match_eqns` is the `realizeConst` keyed on the splitter.
    let r = entered_try!(rt, old, super::reserved::realize(rt, m.cctx.raw(), m.csref.raw(), |e| e.match_eqns(n)));
    leave(rt, old, &[])?;
    let eqns = match r {
        Ok(x) => x,
        Err(e) => return io_result(ex_error(rt, e)),
    };
    // SAFETY: `records::matcher_info` gives an owned `MatcherInfo`.
    let info = unsafe { Obj::from_raw(super::records::matcher_info(rt, &eqns.splitter_info)?).cast() };
    let names = Obj::array_of(eqns.eqn_names.iter().map(|&x| super::syntax::lean_name_owned(&mut rt.host, x)).collect::<Vec<_>>().into_iter());
    let splitter = super::syntax::lean_name_owned(&mut rt.host, eqns.splitter);
    Ok(Obj::<IoResult<lean::MetaMatchMatchEqns>>::ok(lean_rt::calls::match_eqns_of(rt, names, splitter, info)?))
}

/// The head `mkAppM` (a constant's name) or `mkAppM'` (a term) applies.
enum AppHead<'a> {
    Const(Ref<'a, lean::Name>),
    Term(Ref<'a, lean::Expr>),
}

/// `mkAppM` and `mkAppM'` of `head` to `lean_xs` in the caller's `MetaM` (`m`): the engine's application builder
/// (`Elab::mk_app_m_built`), in the environment of Lean code's Core state. The application is Lean code's own objects
/// where unification left an argument (or `mkAppM'`'s head) as it was, as Lean's `mkAppN f args` keeps them.
fn mk_app_m_of<C: Core>(rt: &mut Rt<H<C>>, head: AppHead<'_>, lean_xs: Ref<'_, Array<lean::Expr>>, m: MetaRefs<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    let old = m.enter(rt)?;
    let mut xs: Vec<Expr> = Vec::with_capacity(lean_xs.len());
    for x in lean_xs.iter() {
        xs.push(entered_try!(rt, old, to_expr_here(rt, x)));
    }
    let native_head = match head {
        AppHead::Const(n) => Err(super::syntax::native_name_ref(&mut rt.host, n)),
        AppHead::Term(f) => Ok(entered_try!(rt, old, to_expr_here(rt, f))),
    };
    let env = m.csref.get_owned().borrow().env().raw();
    let fresh0 = rt.elab().app_builder_fresh;
    let r = super::overlay::with(rt, env, |rt| {
        let e = rt.elab();
        Ok(match native_head {
            Err(c) => e.mk_app_m_built(c, &xs),
            Ok(f) => e.mk_app_m_term_built(f, &xs),
        })
    });
    let r = entered_try!(rt, old, r);
    let drawn = rt.elab().app_builder_fresh - fresh0;
    entered_try!(rt, old, advance_ngen(rt, m.csref, drawn));
    let built = match engine_err(rt, r) {
        Ok(b) => b,
        Err(e) => {
            leave(rt, old, &[])?;
            return io_result(e);
        }
    };
    let app = rt.elab().m.st().apps(built.head, &built.args);
    leave(rt, old, &[app])?;
    let lean_head = match (head, native_head) {
        (AppHead::Term(f), Ok(x)) if x == built.head => f.to_owned(),
        _ => lean_expr(&mut rt.host, built.head),
    };
    let args = Obj::array_of(built.args.iter().zip(&built.from).map(|(&x, &from)| match from.and_then(|k| Some(k).zip(lean_xs.get(k))) {
        Some((k, o)) if xs[k] == x => o.to_owned(),
        _ => lean_expr(&mut rt.host, x),
    }));
    Ok(Obj::<IoResult<lean::Expr>>::ok(mk_app_n_of(rt, lean_head, args.borrow())?))
}



/// `setComputedFields computedFields` in the caller's `MetaM` (`m`): the native port (`Elab::lean_computed_fields`)
/// in the environment of Lean code's Core state, whose constants Lean code's environment has from then on, as Lean's
/// `addDecl`s put them there.
fn set_computed_fields_of<C: Core>(rt: &mut Rt<H<C>>, computed: Ref<'_, Array<Prod<lean::Name, Array<lean::Name>>>>, m: MetaRefs<'_>) -> R<Obj<IoResult<Any>>> {
    if !(rt.host.command && rt.host.realizing.is_empty()) {
        return io_result(meta_error(rt, "setComputedFields from Lean code outside a command elaborator"));
    }
    let old = enter_elaborator(rt, m)?;
    if let Err(e) = entered_try!(rt, old, commit_command_aux(rt, m.cctx.raw(), m.csref.raw())) {
        leave(rt, old, &[])?;
        return io_result(ex_error(rt, e));
    }
    let env = m.csref.get_owned().borrow().env().raw();
    let mut blocks = Vec::new();
    let mut inlines = rustc_hash::FxHashMap::default();
    for pair in computed.iter() {
        let ind = super::syntax::native_name_ref(&mut rt.host, pair.fst());
        let mut fields = Vec::with_capacity(pair.snd().len());
        for name in pair.snd().iter() {
            let field = super::syntax::native_name_ref(&mut rt.host, name);
            // The fields' definitions can already have attributes in this Lean command's environment.
            let caller_env = m.csref.get_owned().borrow().env().to_owned();
            let inline = entered_try!(rt, old, lean_rt::calls::get_inline_attribute(rt, caller_env, name.to_owned()));
            if let Some(kind) = inline.borrow().get() {
                inlines.insert(field, kind.obj_tag() as u8);
            }
            fields.push(field);
        }
        blocks.push((ind, fields));
    }
    let before = rt.elab().effects.consts.len();
    let r = entered_try!(rt, old, for_core_state(rt, m.csref.raw(), |rt| super::overlay::with(rt, env, |rt| Ok(rt.elab().lean_computed_fields(&blocks, &inlines)))).and_then(|r| r));
    let names: Vec<crate::name::Name> = rt.elab().effects.consts[before..].iter().map(|c| c.name).collect();
    super::env::added_constants(rt, &names, m.csref.raw());
    if let Err(e) = engine_err(rt, r) {
        leave(rt, old, &[])?;
        return io_result(e);
    }
    leave(rt, old, &[])?;
    Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(0)))
}

/// `mkAuxTheorem type value zetaDelta kind? cache` in the caller's `MetaM` (`m`): the elaborator's auxiliary lemma of
/// the closure of `value : type`, named, made private or public and taken from the module's cache as the native
/// tactics' are, applied to what it closes over.
fn mk_aux_theorem_of<C: Core>(rt: &mut Rt<H<C>>, ty: Ref<'_, lean::Expr>, value: Ref<'_, lean::Expr>, zeta: bool, kind: Ref<'_, Opt<lean::Name>>, cache: bool, m: MetaRefs<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    let old = enter_independent(rt, m)?;
    let ty = entered_try!(rt, old, to_expr_here(rt, ty));
    let value = entered_try!(rt, old, to_expr_here(rt, value));
    let kind = match kind.get() {
        None => "_proof".to_string(),
        Some(k) => {
            let n = super::syntax::native_name_ref(&mut rt.host, k);
            rt.elab().m.st_ref().names.display(n).to_string()
        }
    };
    entered_try!(rt, old, decl_ngen_from_core(&mut rt.host, m.csref.raw()));
    let env = m.csref.get_owned().borrow().env().raw();
    // Marked in the caller's environment, after what it went back from left (`for_core_state`).
    let (r, before) = entered_try!(rt, old, for_core_state(rt, m.csref.raw(), |rt| {
        let e = rt.elab();
        let before = e.aux_decls.len();
        let exporting = e.replace_exporting(super::env::exporting(env));
        let base = e.aux_name_base;
        let r = e.mk_aux_theorem_kind(ty, value, zeta, &kind, base, cache);
        e.set_exporting(exporting);
        (r, before)
    }));
    let names: Vec<crate::name::Name> = rt.elab().aux_decls[before..].iter().map(|d| d.name).collect();
    decl_ngen_to_core(rt, m.csref.raw())?;
    super::env::added_constants(rt, &names, m.csref.raw());
    let r = match engine_err(rt, r) {
        Ok(r) => r,
        Err(e) => {
            leave(rt, old, &[])?;
            return io_result(e);
        }
    };
    leave(rt, old, &[r])?;
    Ok(Obj::<IoResult<lean::Expr>>::ok(lean_expr(&mut rt.host, r)))
}

/// `Match.Extension.getMatcherInfo? env declName`: Lean's, and for a matcher the native elaborator made in a
/// declaration replay, whose extension states do not take the module's records (`log_record`), the native one: Lean
/// code sees it, as Lean's matcher creation adds it at once.
fn matcher_info_of<C: Core>(rt: &mut Rt<H<C>>, env: Obj<Any>, name: Obj<lean::Name>) -> R<Obj<Opt<lean::MatcherInfo>>> {
    let r: Obj<Opt<lean::MatcherInfo>> = rt.fallback_fn((env, name.clone()))?;
    if !r.borrow().is_scalar() || super::file_build() {
        return Ok(r);
    }
    let n = super::syntax::native_name_ref(&mut rt.host, name.borrow());
    let Some(mi) = rt.elab().m.info().matchers.get(&n).cloned() else { return Ok(r) };
    // SAFETY: `records::matcher_info` gives an owned `MatcherInfo`.
    Ok(Obj::some(unsafe { Obj::from_raw(super::records::matcher_info(rt, &mi)?).cast() }))
}

lean_rt::prim! {
    /// Lean's match-equation query also sees equations realized by the native matcher compiler.
    fn is_match_eqn_theorem[C: Core](rt: H<C>) for lean_rt::overrides::MatchIsMatchEqnTheorem => (env, name) -> bool {
        let n = super::syntax::native_name_ref(&mut rt.host, name.borrow());
        if rt.elab().is_match_eqn_theorem(n) {
            return Ok(true);
        }
        rt.fallback_fn((env, name))
    }
}

lean_rt::prim! {
    /// Memoize `getReducibilityStatusCore (env) (declName)` in the caller's environment.
    fn reducibility_status[C: Core](rt: H<C>) for lean_rt::overrides::GetReducibilityStatusCore => (env, name) -> u8 {
        rt.host.reducibility.at(env.borrow().raw());
        if let Some(&value) = rt.host.reducibility.values.get(&lean_rt::name::NameKey(name.borrow().raw())) {
            return Ok(value as u8);
        }
        let value: u8 = rt.fallback_fn((env, name.clone()))?;
        rt.host.reducibility.values.insert(lean_rt::name::NameKey(name.into_raw()), value as u64);
        Ok(value)
    }
}

/// Lean's default transparency hierarchy, without rebuilding its monadic branches for each query.
/// `canUnfoldDefault cfg info` in the caller's `CoreM`: whether `cfg`'s transparency unfolds the constant.
fn can_unfold_default_of<C: Core>(rt: &mut Rt<H<C>>, cfg: Ref<'_, lean::MetaConfig>, info: Ref<'_, lean::ConstantInfo>, csref: Ref<'_, lean_rt::view::StRef<lean::CoreState>>) -> R<Obj<IoResult<Any>>> {
    let unfolds = |b: bool| Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(b as usize)));
    let mode = cfg.transparency();
    if mode == 0 { return unfolds(true); }
    if mode == 4 { return unfolds(false); }
    // `ConstantInfo`'s value's `ConstantVal`'s name.
    let name = info.erase().field(0).field(0).field(0).downcast::<lean::Name>().map_err(Trap)?;
    let env = csref.get_owned().borrow().env().to_owned();
    let status = lean_rt::calls::get_reducibility_status_core(rt, env, name.to_owned())?;
    unfolds(match mode {
        1 => status != 2,
        2 => status == 0,
        3 => status == 0 || status == 4,
        5 => status == 0 || status == 4 || status == 3,
        _ => return trap("transparency mode"),
    })
}

/// Projection metadata is immutable for a supplied environment, including negative queries.
fn projection_info_of<C: Core>(rt: &mut Rt<H<C>>, env: Obj<Any>, name: Obj<lean::Name>) -> R<Obj<Opt<Any>>> {
    rt.host.reducibility.at(env.borrow().raw());
    if let Some(value) = rt.host.reducibility.projections.get(&lean_rt::name::NameKey(name.borrow().raw())) {
        return Ok(value.clone());
    }
    let value: Obj<Opt<Any>> = rt.fallback_fn((env.clone(), name.clone()))?;
    rt.host.reducibility.at(env.borrow().raw());
    rt.host.reducibility.projections.insert(lean_rt::name::NameKey(name.into_raw()), value.clone());
    Ok(value)
}

lean_rt::prim! {
    /// `Expr.abstract (e : @&) (xs : @&)`.
    pub(super) fn abstract_[C: Core](rt: H<C>) for lean_rt::overrides::ExprAbstract => (e, xs) -> Obj<lean::Expr> {
        abstract_go(rt, e, xs.as_slice())
    }
}

lean_rt::prim! {
    /// `Expr.abstractRange (e : @&) (n : @&) (xs : @&)`.
    pub(super) fn abstract_range[C: Core](rt: H<C>) for lean_rt::overrides::ExprAbstractRange => (e, n, xs) -> Obj<lean::Expr> {
        let xs = xs.as_slice();
        abstract_go(rt, e, &xs[..n.small().map_or(xs.len(), |k| k.min(xs.len()))])
    }
}

lean_rt::prim! {
    /// `Expr.data`.
    pub(super) fn e_data[C: Core](rt: H<C>) for lean_rt::overrides::ExprData => (e) -> u64 {
        handles::expr_data(rt, e.erase())
    }
}

lean_rt::prim! {
    /// `Expr.dbgToString (e : @&)`.
    pub(super) fn dbg_to_string[C: Core](rt: H<C>) for lean_rt::overrides::ExprDbgToString => (e) -> Obj<lean_rt::view::Str> {
        terms::debug::to_string(rt, e)
    }
}

lean_rt::prim! {
    /// `Expr.equal`.
    pub(super) fn equal[C: Core](rt: H<C>) for lean_rt::overrides::ExprEqual => (x, y) -> bool {
        terms::expr_eq(rt, x, y, true)
    }
}

lean_rt::prim! {
    /// `Expr.eqv`.
    pub(super) fn eqv[C: Core](rt: H<C>) for lean_rt::overrides::ExprEqv => (x, y) -> bool {
        terms::expr_eq(rt, x, y, false)
    }
}

lean_rt::prim! {
    /// `Expr.findExtImpl? (p : @&) (e : @&)`.
    pub(super) fn find_ext[C: Core](rt: H<C>) for lean_rt::overrides::ExprFindExtImpl => (p, e) -> Obj<Opt<lean::Expr>> {
        find_of(rt, p, e, true)
    }
}

lean_rt::prim! {
    /// `Expr.findImpl? (p : @&) (e : @&)`.
    pub(super) fn find[C: Core](rt: H<C>) for lean_rt::overrides::ExprFindImpl => (p, e) -> Obj<Opt<lean::Expr>> {
        find_of(rt, p, e, false)
    }
}

lean_rt::prim! {
    /// `Expr.hasLooseBVar`.
    pub(super) fn has_loose_bvar[C: Core](rt: H<C>) for lean_rt::overrides::ExprHasLooseBVar => (e, i) -> bool {
        has_loose_bvar_of(rt, e, i)
    }
}

lean_rt::prim! {
    /// `Expr.instantiate (e : @&) (subst : @&)`.
    pub(super) fn instantiate[C: Core](rt: H<C>) for lean_rt::overrides::ExprInstantiate => (e, subst) -> Obj<lean::Expr> {
        inst_go(rt, e, subst.as_slice(), false)
    }
}

lean_rt::prim! {
    /// `Expr.instantiate1 (e : @&) (subst : @&)`.
    pub(super) fn instantiate1[C: Core](rt: H<C>) for lean_rt::overrides::ExprInstantiate1 => (e, subst) -> Obj<lean::Expr> {
        inst_go(rt, e, &[subst], false)
    }
}

lean_rt::prim! {
    /// `Expr.instantiateRange (e : @&) (beginIdx endIdx : @&) (subst : @&)`.
    pub(super) fn instantiate_range[C: Core](rt: H<C>) for lean_rt::overrides::ExprInstantiateRange => (e, begin, end, subst) -> Obj<lean::Expr> {
        inst_range(rt, e, begin, end, subst, false)
    }
}

lean_rt::prim! {
    /// `Expr.instantiateRev (e : @&) (subst : @&)`.
    pub(super) fn instantiate_rev[C: Core](rt: H<C>) for lean_rt::overrides::ExprInstantiateRev => (e, subst) -> Obj<lean::Expr> {
        inst_go(rt, e, subst.as_slice(), true)
    }
}

lean_rt::prim! {
    /// `Expr.instantiateRevRange (e : @&) (beginIdx endIdx : @&) (subst : @&)`.
    pub(super) fn instantiate_rev_range[C: Core](rt: H<C>) for lean_rt::overrides::ExprInstantiateRevRange => (e, begin, end, subst) -> Obj<lean::Expr> {
        inst_range(rt, e, begin, end, subst, true)
    }
}

lean_rt::prim! {
    /// `Expr.liftLooseBVars (e : @&) (s d : @&)`.
    pub(super) fn lift_loose[C: Core](rt: H<C>) for lean_rt::overrides::ExprLiftLooseBVars => (e, s, d) -> Obj<lean::Expr> {
        lift_loose_of(rt, e, s, d)
    }
}

lean_rt::prim! {
    /// `Expr.lowerLooseBVars (e : @&) (s d : @&)`.
    pub(super) fn lower_loose[C: Core](rt: H<C>) for lean_rt::overrides::ExprLowerLooseBVars => (e, s, d) -> Obj<lean::Expr> {
        lower_loose_of(rt, e, s, d)
    }
}

lean_rt::prim! {
    /// `Expr.lt`.
    pub(super) fn expr_lt[C: Core](rt: H<C>) for lean_rt::overrides::ExprLt => (x, y) -> bool {
        terms::lt(rt, x, y, false)
    }
}

lean_rt::prim! {
    /// `Expr.mkAppData (fData) (aData)`.
    pub(super) fn mk_app_data[C: Core](rt: H<C>) for lean_rt::overrides::ExprMkAppData => (f, x) -> u64 {
        Ok(lean_rt::prog::expr_app_data(f, x))
    }
}

lean_rt::prim! {
    /// `Expr.mkData (h) (looseBVarRange) (approxDepth) (hasFVar hasExprMVar hasLevelMVar hasLevelParam)`.
    pub(super) fn mk_data[C: Core](rt: H<C>) for lean_rt::overrides::ExprMkData => (h, range, depth, fvar, mvar, lmvar, param) -> u64 {
        let Some(range) = range.borrow().small().filter(|&r| r <= MAX_BVAR_RANGE as usize) else {
            return trap("too many bound variables");
        };
        let depth = (depth as u64).min(255);
        Ok((h as u32 as u64) + (depth << 32) + ((fvar as u64) << 40) + ((mvar as u64) << 41) + ((lmvar as u64) << 42) + ((param as u64) << 43) + ((range as u64) << 44))
    }
}

lean_rt::prim! {
    /// `Expr.quickLt`.
    pub(super) fn expr_quick_lt[C: Core](rt: H<C>) for lean_rt::overrides::ExprQuickLt => (x, y) -> bool {
        terms::lt(rt, x, y, true)
    }
}

lean_rt::prim! {
    /// `Expr.replaceImpl (f? : @&) (e : @&)`.
    pub(super) fn replace[C: Core](rt: H<C>) for lean_rt::overrides::ExprReplaceImpl => (p, e) -> Obj<lean::Expr> {
        replace_of(rt, p, e)
    }
}

lean_rt::prim! {
    /// `Level.beq`.
    pub(super) fn level_beq[C: Core](rt: H<C>) for lean_rt::overrides::LevelBeq => (x, y) -> bool {
        terms::level_eq(rt, x, y)
    }
}

lean_rt::prim! {
    /// `Level.mkData (h) (depth) (hasMVar hasParam)`.
    pub(super) fn level_mk_data[C: Core](rt: H<C>) for lean_rt::overrides::LevelMkData => (h, depth, mvar, param) -> u64 {
        let Some(depth) = depth.borrow().small().filter(|&d| d < 1 << 24) else {
            return trap("universe level depth is too big");
        };
        Ok((h as u32 as u64) + ((mvar as u64) << 32) + ((param as u64) << 33) + ((depth as u64) << 40))
    }
}

lean_rt::prim! {
    /// `inferType (e)` in `MetaM`.
    pub(super) fn infer_type[C: Core](rt: H<C>) for lean_rt::overrides::MetaInferType => (e, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        if !MetaRefs::of(&ctx, &sref, &cctx, &csref).native(rt) {
            return rt.fallback_fn((e, ctx, sref, cctx, csref, w));
        }
        infer_type_of(rt, e.borrow(), MetaRefs::of(&ctx, &sref, &cctx, &csref))
    }
}

lean_rt::prim! {
    /// `isExprDefEqAux (t s)` in `MetaM`.
    pub(super) fn is_def_eq[C: Core](rt: H<C>) for lean_rt::overrides::MetaIsExprDefEqAux => (t, s, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        if !MetaRefs::of(&ctx, &sref, &cctx, &csref).native(rt) {
            return rt.fallback_fn((t, s, ctx, sref, cctx, csref, w));
        }
        is_def_eq_of(rt, t.borrow(), s.borrow(), MetaRefs::of(&ctx, &sref, &cctx, &csref))
    }
}

lean_rt::prim! {
    /// `isLevelDefEqAux (u v)` in `MetaM`.
    pub(super) fn is_level_def_eq[C: Core](rt: H<C>) for lean_rt::overrides::MetaIsLevelDefEqAux => (u, v, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        if !MetaRefs::of(&ctx, &sref, &cctx, &csref).native(rt) {
            return rt.fallback_fn((u, v, ctx, sref, cctx, csref, w));
        }
        is_level_def_eq_of(rt, u.borrow(), v.borrow(), MetaRefs::of(&ctx, &sref, &cctx, &csref))
    }
}

lean_rt::prim! {
    /// `synthPending (mvarId)` in `MetaM`.
    pub(super) fn synth_pending[C: Core](rt: H<C>) for lean_rt::overrides::MetaSynthPending => (mvar, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        if !MetaRefs::of(&ctx, &sref, &cctx, &csref).native(rt) {
            return rt.fallback_fn((mvar, ctx, sref, cctx, csref, w));
        }
        synth_pending_of(rt, mvar.borrow(), MetaRefs::of(&ctx, &sref, &cctx, &csref))
    }
}

lean_rt::prim! {
    /// `whnf (e)` in `MetaM`.
    pub(super) fn whnf[C: Core](rt: H<C>) for lean_rt::overrides::MetaWhnf => (e, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        if !MetaRefs::of(&ctx, &sref, &cctx, &csref).native(rt) {
            return rt.fallback_fn((e, ctx, sref, cctx, csref, w));
        }
        whnf_of(rt, e.borrow(), MetaRefs::of(&ctx, &sref, &cctx, &csref))
    }
}

lean_rt::prim! {
    /// `instantiateExprMVarsImp (mctx) (e)`.
    pub(super) fn instantiate_mvars[C: Core](rt: H<C>) for lean_rt::overrides::InstantiateExprMVarsImp => (mctx, e) -> Obj<Prod<lean::MetavarContext, lean::Expr>> {
        instantiate_mvars_of(rt, mctx.borrow(), e.borrow())
    }
}

lean_rt::prim! {
    /// `instantiateLevelMVarsImp (mctx) (l)`.
    pub(super) fn instantiate_lmvars[C: Core](rt: H<C>) for lean_rt::overrides::InstantiateLevelMVarsImp => (mctx, l) -> Obj<Prod<lean::MetavarContext, lean::Level>> {
        instantiate_lmvars_of(rt, mctx.borrow(), l.borrow())
    }
}

lean_rt::prim! {
    /// `Leap.termStateRoot (r : @&)`.
    fn term_state_root[C: Core](rt: H<C>) for lean_rt::overrides::LeapTermStateRoot => (r, _w) -> Obj<Any> {
        term_state_root_of(rt, r)
    }
}

lean_rt::prim! {
    /// `Match.Extension.getMatcherInfo? (env) (declName)`.
    fn matcher_info[C: Core](rt: H<C>) for lean_rt::overrides::MatchGetMatcherInfo => (env, name) -> Obj<Opt<lean::MatcherInfo>> {
        matcher_info_of(rt, env, name)
    }
}

lean_rt::prim! {
    /// `Environment.getProjectionFnInfo? (env) (projName)`.
    fn projection_info[C: Core](rt: H<C>) for lean_rt::overrides::EnvironmentGetProjectionFnInfo => (env, name) -> Obj<Opt<Any>> {
        projection_info_of(rt, env, name)
    }
}

lean_rt::prim! {
    /// `Core.checkSystem (moduleName)` in `CoreM`.
    fn check_system_prim[C: Core](rt: H<C>) for lean_rt::overrides::CoreCheckSystem => (module, cctx, csref, _w) -> Obj<IoResult<Any>> {
        check_system_of(rt, module.borrow(), cctx, csref)
    }
}

lean_rt::prim! {
    /// `whnfD (e)` in `MetaM`.
    fn whnf_d[C: Core](rt: H<C>) for lean_rt::overrides::MetaWhnfD => (e, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((e, ctx, sref, cctx, csref, w)); }
        whnf_fixed_of::<C, 1>(rt, e.borrow(), m)
    }
}

lean_rt::prim! {
    /// `whnfR (e)` in `MetaM`.
    fn whnf_r[C: Core](rt: H<C>) for lean_rt::overrides::MetaWhnfR => (e, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((e, ctx, sref, cctx, csref, w)); }
        whnf_fixed_of::<C, 2>(rt, e.borrow(), m)
    }
}

lean_rt::prim! {
    /// `whnfI (e)` in `MetaM`.
    fn whnf_i[C: Core](rt: H<C>) for lean_rt::overrides::MetaWhnfI => (e, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((e, ctx, sref, cctx, csref, w)); }
        whnf_fixed_of::<C, 3>(rt, e.borrow(), m)
    }
}

lean_rt::prim! {
    /// `getUnfoldableConst? (constName)` in `MetaM`.
    fn get_unfoldable_const[C: Core](rt: H<C>) for lean_rt::overrides::MetaGetUnfoldableConst => (name, ctx, sref, cctx, csref, w) -> Obj<IoResult<Opt<lean::ConstantInfo>>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((name, ctx, sref, cctx, csref, w)); }
        get_unfoldable(rt, name.borrow(), m, false)
    }
}

lean_rt::prim! {
    /// `getUnfoldableConstNoEx? (constName)` in `MetaM`.
    fn get_unfoldable_const_no_ex[C: Core](rt: H<C>) for lean_rt::overrides::MetaGetUnfoldableConstNoEx => (name, ctx, sref, cctx, csref, w) -> Obj<IoResult<Opt<lean::ConstantInfo>>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((name, ctx, sref, cctx, csref, w)); }
        get_unfoldable(rt, name.borrow(), m, true)
    }
}

lean_rt::prim! {
    /// `whnfCore (e)` in `MetaM`.
    fn whnf_core[C: Core](rt: H<C>) for lean_rt::overrides::MetaWhnfCore => (e, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((e, ctx, sref, cctx, csref, w)); }
        whnf_core_of(rt, e.borrow(), m)
    }
}

lean_rt::prim! {
    /// `whnfCore.go (e)` in `MetaM`.
    fn whnf_core_go[C: Core](rt: H<C>) for lean_rt::overrides::MetaWhnfCoreGo => (e, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((e, ctx, sref, cctx, csref, w)); }
        whnf_core_of(rt, e.borrow(), m)
    }
}

lean_rt::prim! {
    /// `whnfEasyCases (e) (k)` in `MetaM`.
    fn whnf_easy_cases[C: Core](rt: H<C>) for lean_rt::overrides::MetaWhnfEasyCases => (e, k, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((e, k, ctx, sref, cctx, csref, w)); }
        whnf_easy_cases_of(rt, e, k, m)
    }
}

lean_rt::prim! {
    /// `Match.getEquationsForImpl (matchDeclName)` in `MetaM`.
    fn get_match_equations[C: Core](rt: H<C>) for lean_rt::overrides::MatchGetEquationsForImpl => (name, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::MetaMatchMatchEqns>> {
        if !MetaRefs::of(&ctx, &sref, &cctx, &csref).native(rt) {
            return rt.fallback_fn((name, ctx, sref, cctx, csref, w));
        }
        get_match_equations_of(rt, name.borrow(), MetaRefs::of(&ctx, &sref, &cctx, &csref))
    }
}

lean_rt::prim! {
    /// `canUnfoldDefault (cfg : @&) (info : @&)` in `CoreM`.
    fn can_unfold_default[C: Core](rt: H<C>) for lean_rt::overrides::MetaCanUnfoldDefault => (cfg, info, cctx, csref, w) -> Obj<IoResult<Any>> {
        if !elaborates_in(rt, csref) { return rt.fallback_fn((cfg, info, cctx, csref, w)); }
        can_unfold_default_of(rt, cfg, info, csref)
    }
}

lean_rt::prim! {
    /// `Leap.initHeartbeats : BaseIO Nat`: the heartbeat count the running command's budget starts from.
    fn init_heartbeats[C: Core](rt: H<C>) for lean_rt::overrides::LeapInitHeartbeats => (_w) -> Obj<Nat> {
        Ok(Obj::<Nat>::of_u64(rt.elab().m.hb_core_init()))
    }
}

lean_rt::prim! {
    /// `Leap.keptFrameOptions (opts traces : @&)`.
    fn frame_options[C: Core](rt: H<C>) for lean_rt::overrides::LeapKeptFrameOptions => (opts, traces) -> Obj<Any> {
        frame_options_of(rt, opts, traces)
    }
}

lean_rt::prim! {
    /// `Leap.keptKeyedConfig (key)`.
    fn keyed_config[C: Core](rt: H<C>) for lean_rt::overrides::LeapKeptKeyedConfig => (key) -> Obj<lean::MetaConfigWithKey> {
        keyed_config_of(rt, key)
    }
}

lean_rt::prim! {
    /// `Leap.auxDeclNGen : BaseIO DeclNameGenerator`: the native elaborator's.
    fn aux_decl_ngen[C: Core](rt: H<C>) for lean_rt::overrides::LeapAuxDeclNGen => (_w) -> Obj<lean::DeclNameGenerator> {
        Ok(decl_ngen(&mut rt.host))
    }
}

lean_rt::prim! {
    /// `Leap.setAuxDeclNGen (g) : BaseIO Unit`: `g` becomes the native elaborator's generator.
    fn set_aux_decl_ngen[C: Core](rt: H<C>) for lean_rt::overrides::LeapSetAuxDeclNGen => (g, _w) -> Obj<Any> {
        set_decl_ngen(&mut rt.host, g.borrow())?;
        Ok(Obj::scalar(0))
    }
}

lean_rt::prim! {
    /// `inferConstType (c) (us)` in `MetaM`.
    fn infer_const_type[C: Core](rt: H<C>) for lean_rt::overrides::MetaInferConstType => (name, us, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((name, us, ctx, sref, cctx, csref, w)); }
        infer_const_type_of(rt, name.borrow(), us.borrow(), m)
    }
}

lean_rt::prim! {
    /// `synthInstance? (type) (maxResultSize?)` and `synthInstanceCore?` in `MetaM`.
    fn synth_instance[C: Core](rt: H<C>) for lean_rt::overrides::MetaSynthInstance => (ty, max, ctx, sref, cctx, csref, w) -> Obj<IoResult<Opt<lean::Expr>>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((ty, max, ctx, sref, cctx, csref, w)); }
        synth_instance_of(rt, ty.borrow(), m)
    }
}

lean_rt::prim! {
    /// `synthInstanceCore? (type) (maxResultSize?)` in `MetaM`.
    fn synth_instance_core[C: Core](rt: H<C>) for lean_rt::overrides::MetaSynthInstanceCore => (ty, max, ctx, sref, cctx, csref, w) -> Obj<IoResult<Opt<lean::Expr>>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((ty, max, ctx, sref, cctx, csref, w)); }
        synth_instance_of(rt, ty.borrow(), m)
    }
}

lean_rt::prim! {
    /// `mkAppN (f) (args : @&)`.
    fn mk_app_n[C: Core](rt: H<C>) for lean_rt::overrides::MkAppN => (f, args) -> Obj<lean::Expr> {
        mk_app_n_of(rt, f, args)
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



lean_rt::prim! {
    /// `Tactic.evalTactic (stx)` in `TacticM`.
    fn eval_tactic[C: Core](rt: H<C>) for lean_rt::overrides::TacticEvalTactic => (stx, tac, goals, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        let t = TermRefs { tctx, tsref, m: MetaRefs { ctx, sref, cctx, csref } };
        if !t.m.native(rt) { return rt.fallback_fn((stx, tac, goals, tctx, tsref, ctx, sref, cctx, csref, w)); }
        with_term_state(rt, tsref.raw(), |rt| eval_tactic_of(rt, stx.borrow(), tac, goals, t))
    }
}

lean_rt::prim! {
    /// `Term.elabTerm (stx) (expectedType?) (catchExPostpone implicitLambda)` in `TermElabM`.
    fn elab_term[C: Core](rt: H<C>) for lean_rt::overrides::TermElabTerm => (stx, expected, catch, implicit, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let t = TermRefs { tctx, tsref, m: MetaRefs { ctx, sref, cctx, csref } };
        if !t.m.native(rt) { return rt.fallback_fn((stx, expected, catch, implicit, tctx, tsref, ctx, sref, cctx, csref, w)); }
        with_term_state(rt, tsref.raw(), |rt| elab_term_of(rt, stx.borrow(), expected.borrow(), catch, implicit, t))
    }
}

lean_rt::prim! {
    /// Lean's builtin `do` elaborator (`Term.elabDo (stx) (expectedType?)` in `TermElabM`, as Lean code calls it when its own
    /// `do` elaborator declines or delegates): the native one, which stands in for it, under the caller's
    /// `Term.Context.mayPostpone`.
    fn elab_do[C: Core](rt: H<C>) for lean_rt::overrides::TermElabDo => (stx, expected, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let t = TermRefs { tctx, tsref, m: MetaRefs { ctx, sref, cctx, csref } };
        if !t.m.native(rt) { return rt.fallback_fn((stx, expected, tctx, tsref, ctx, sref, cctx, csref, w)); }
        let syntax = super::syntax::of_lean(&mut rt.host, stx.borrow().erase())?;
        term_callback_of(rt, expected.borrow(), t, |rt, expected| Ok(rt.elab().elab_do(&syntax, expected)))
    }
}
lean_rt::prim! {
    /// `Leap.runFixedTerm (id) : Term.FixedTermElab`: the native fixed term elaborator `id` on `(expectedType?)` in
    /// `TermElabM`.
    fn run_fixed_term[C: Core](rt: H<C>) for lean_rt::overrides::LeapRunFixedTerm => (id, expected, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let t = TermRefs { tctx, tsref, m: MetaRefs { ctx, sref, cctx, csref } };
        let Some(id) = id.borrow().small() else { return trap("index out of range") };
        term_callback_of(rt, expected.borrow(), t, |rt, expected| Ok(rt.elab().run_native_fixed(id, expected)))
    }
}

lean_rt::prim! {
    /// `Leap.runNativeDoAction (id) (reader) (arg?)` in `TermElabM`: the native `do` action `id`.
    fn run_native_do_action[C: Core](rt: H<C>) for lean_rt::overrides::LeapRunNativeDoAction => (id, reader, arg, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let t = TermRefs { tctx, tsref, m: MetaRefs { ctx, sref, cctx, csref } };
        let Some(id) = id.borrow().small() else { return trap("index out of range") };
        term_callback_of(rt, arg.borrow(), t, |rt, arg| super::do_handlers::run_native_action(rt, id, reader, arg))
    }
}

lean_rt::prim! {
    /// `Command.elabCommand (stx)` in `CommandElabM`.
    fn elab_command[C: Core](rt: H<C>) for lean_rt::overrides::CommandElabCommand => (stx, cctx, csref, w) -> Obj<IoResult<Any>> {
        if !elaborates_command_in(rt, csref) { return rt.fallback_fn((stx, cctx, csref, w)); }
        elab_command_of(rt, stx.borrow(), cctx, csref, CommandEntry::Command)
    }
}

lean_rt::prim! {
    /// `Command.elabDeclaration (stx)` in `CommandElabM`.
    fn elab_declaration[C: Core](rt: H<C>) for lean_rt::overrides::CommandElabDeclaration => (stx, cctx, csref, w) -> Obj<IoResult<Any>> {
        if !elaborates_command_in(rt, csref) { return rt.fallback_fn((stx, cctx, csref, w)); }
        elab_command_of(rt, stx.borrow(), cctx, csref, CommandEntry::Declaration)
    }
}

lean_rt::prim! {
    /// `Term.synthesizeSyntheticMVars (postpone) (ignoreStuckTC)` in `TermElabM`.
    fn synthesize[C: Core](rt: H<C>) for lean_rt::overrides::TermSynthesizeSyntheticMVars => (mode, ignore, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        let t = TermRefs { tctx, tsref, m: MetaRefs { ctx, sref, cctx, csref } };
        if !t.m.native(rt) { return rt.fallback_fn((mode, ignore, tctx, tsref, ctx, sref, cctx, csref, w)); }
        with_term_state(rt, tsref.raw(), |rt| synthesize_of(rt, t, |e| e.synthesize_stuck_tc(postpone(mode), ignore).map(|()| 0)))
    }
}

lean_rt::prim! {
    /// `Term.synthesizeSyntheticMVarsNoPostponing (ignoreStuckTC)` in `TermElabM`.
    fn synthesize_no_postponing[C: Core](rt: H<C>) for lean_rt::overrides::TermSynthesizeSyntheticMVarsNoPostponing => (ignore, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        let t = TermRefs { tctx, tsref, m: MetaRefs { ctx, sref, cctx, csref } };
        if !t.m.native(rt) { return rt.fallback_fn((ignore, tctx, tsref, ctx, sref, cctx, csref, w)); }
        with_term_state(rt, tsref.raw(), |rt| synthesize_of(rt, t, |e| e.synthesize_stuck_tc(crate::elab::Postpone::No, ignore).map(|()| 0)))
    }
}

lean_rt::prim! {
    /// `Term.synthesizeUsingDefault` uses the same pending list as `synthesizeSyntheticMVars`.
    fn synthesize_using_default[C: Core](rt: H<C>) for lean_rt::overrides::TermSynthesizeUsingDefault => (tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        let t = TermRefs { tctx, tsref, m: MetaRefs { ctx, sref, cctx, csref } };
        if !t.m.native(rt) { return rt.fallback_fn((tctx, tsref, ctx, sref, cctx, csref, w)); }
        with_term_state(rt, tsref.raw(), |rt| synthesize_of(rt, t, |e| e.synthesize_using_default_pub().map(usize::from)))
    }
}

lean_rt::prim! {
    /// `Term.registerMVarErrorInfo (info)` in `TermElabM`.
    fn register_mvar_error_info[C: Core](rt: H<C>) for lean_rt::overrides::TermRegisterMVarErrorInfo => (info, _tctx, tsref, _ctx, _sref, _cctx, _csref, _w) -> Obj<IoResult<Any>> {
        register_in(rt, tsref.erase(), |rt| super::LeanRegistration::mvar_error(rt, info.borrow()))
    }
}

lean_rt::prim! {
    /// `Term.registerMVarErrorInfo._redArg (info) (tsref : @&)`.
    fn register_mvar_error_info_red[C: Core](rt: H<C>) for lean_rt::overrides::TermRegisterMVarErrorInfoRedArg => (info, tsref, _w) -> Obj<IoResult<Any>> {
        register_in(rt, tsref.erase(), |rt| super::LeanRegistration::mvar_error(rt, info.borrow()))
    }
}

lean_rt::prim! {
    /// `Term.registerMVarArgName (mvarId) (argName)` in `TermElabM`.
    fn register_mvar_arg_name[C: Core](rt: H<C>) for lean_rt::overrides::TermRegisterMVarArgName => (id, name, _tctx, tsref, _ctx, _sref, _cctx, _csref, _w) -> Obj<IoResult<Any>> {
        register_in(rt, tsref.erase(), |rt| super::LeanRegistration::arg_name(rt, id.borrow(), name.borrow()))
    }
}

lean_rt::prim! {
    /// `Term.registerMVarArgName._redArg (mvarId) (argName) (tsref : @&)`.
    fn register_mvar_arg_name_red[C: Core](rt: H<C>) for lean_rt::overrides::TermRegisterMVarArgNameRedArg => (id, name, tsref, _w) -> Obj<IoResult<Any>> {
        register_in(rt, tsref.erase(), |rt| super::LeanRegistration::arg_name(rt, id.borrow(), name.borrow()))
    }
}

lean_rt::prim! {
    /// `Term.registerLevelMVarErrorInfo (info)` in `TermElabM`.
    fn register_level_mvar_error_info[C: Core](rt: H<C>) for lean_rt::overrides::TermRegisterLevelMVarErrorInfo => (info, _tctx, tsref, _ctx, _sref, _cctx, _csref, _w) -> Obj<IoResult<Any>> {
        register_in(rt, tsref.erase(), |rt| super::LeanRegistration::level(rt, info.borrow()))
    }
}

lean_rt::prim! {
    /// `Term.registerLevelMVarErrorInfo._redArg (info) (tsref : @&)`.
    fn register_level_mvar_error_info_red[C: Core](rt: H<C>) for lean_rt::overrides::TermRegisterLevelMVarErrorInfoRedArg => (info, tsref, _w) -> Obj<IoResult<Any>> {
        register_in(rt, tsref.erase(), |rt| super::LeanRegistration::level(rt, info.borrow()))
    }
}

lean_rt::prim! {
    /// `Term.logUnassignedUsingErrorInfos (pendingMVarIds : @&) (extraMsg?)` in `TermElabM`.
    fn log_unassigned_using_error_infos[C: Core](rt: H<C>) for lean_rt::overrides::TermLogUnassignedUsingErrorInfos => (pending, extra, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        let t = TermRefs { tctx, tsref, m: MetaRefs { ctx, sref, cctx, csref } };
        if !t.m.native(rt) { return rt.fallback_fn((pending, extra, tctx, tsref, ctx, sref, cctx, csref, w)); }
        with_term_state(rt, tsref.raw(), |rt| log_unassigned_using_error_infos_of(rt, pending, extra.borrow(), t))
    }
}

lean_rt::prim! {
    /// `Term.logUnassignedLevelMVarsUsingErrorInfos (pendingLevelMVarIds : @&)` in `TermElabM`.
    fn log_unassigned_levels[C: Core](rt: H<C>) for lean_rt::overrides::TermLogUnassignedLevelMVarsUsingErrorInfos => (pending, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        let t = TermRefs { tctx, tsref, m: MetaRefs { ctx, sref, cctx, csref } };
        if !t.m.native(rt) { return rt.fallback_fn((pending, tctx, tsref, ctx, sref, cctx, csref, w)); }
        with_term_state(rt, tsref.raw(), |rt| log_unassigned_levels_of(rt, pending, t))
    }
}

lean_rt::prim! {
    /// `mkLambdaFVars (xs : @&) (e) (usedOnly usedLetOnly etaReduce generalizeNondepLet) (binderInfoForMVars)` in `MetaM`.
    fn mk_lambda_fvars[C: Core](rt: H<C>) for lean_rt::overrides::MetaMkLambdaFVars => (xs, e, used, used_let, eta, nondep, bi, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((xs, e, used, used_let, eta, nondep, bi, ctx, sref, cctx, csref, w)); }
        let o = crate::meta::binding::BindingOpts {
            lambda: true, used_only: used, used_let_only: used_let, eta_reduce: eta, generalize_nondep: nondep, mvar_bi: binder_info(bi),
        };
        binding_of(rt, xs, e, o, m)
    }
}

lean_rt::prim! {
    /// `mkForallFVars (xs : @&) (e) (usedOnly usedLetOnly generalizeNondepLet) (binderInfoForMVars)` in `MetaM`.
    fn mk_forall_fvars[C: Core](rt: H<C>) for lean_rt::overrides::MetaMkForallFVars => (xs, e, used, used_let, nondep, bi, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((xs, e, used, used_let, nondep, bi, ctx, sref, cctx, csref, w)); }
        let o = crate::meta::binding::BindingOpts {
            lambda: false, used_only: used, used_let_only: used_let, eta_reduce: false, generalize_nondep: nondep, mvar_bi: binder_info(bi),
        };
        binding_of(rt, xs, e, o, m)
    }
}

lean_rt::prim! {
    /// `mkAuxTheorem (type) (value) (zetaDelta) (kind?) (cache)` in `MetaM`.
    fn mk_aux_theorem[C: Core](rt: H<C>) for lean_rt::overrides::MetaMkAuxTheorem => (ty, value, zeta, kind, cache, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((ty, value, zeta, kind, cache, ctx, sref, cctx, csref, w)); }
        mk_aux_theorem_of(rt, ty.borrow(), value.borrow(), zeta, kind.borrow(), cache, m)
    }
}

lean_rt::prim! {
    /// `mkAppM (constName) (xs)` in `MetaM`.
    fn mk_app_m[C: Core](rt: H<C>) for lean_rt::overrides::MetaMkAppM => (name, xs, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((name, xs, ctx, sref, cctx, csref, w)); }
        mk_app_m_of(rt, AppHead::Const(name.borrow()), xs.borrow(), m)
    }
}

lean_rt::prim! {
    /// `mkAppM' (f) (xs)` in `MetaM`.
    fn mk_app_m_term[C: Core](rt: H<C>) for lean_rt::overrides::MetaMkAppMTerm => (f, xs, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((f, xs, ctx, sref, cctx, csref, w)); }
        mk_app_m_of(rt, AppHead::Term(f.borrow()), xs.borrow(), m)
    }
}

lean_rt::prim! {
    /// `ComputedFields.setComputedFields (computedFields)` in `MetaM`.
    fn set_computed_fields[C: Core](rt: H<C>) for lean_rt::overrides::ComputedFieldsSetComputedFields => (fields, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((fields, ctx, sref, cctx, csref, w)); }
        set_computed_fields_of(rt, fields.borrow(), m)
    }
}

lean_rt::prim! {
    /// `FVarId.getType (fvarId)` in `MetaM`.
    fn fvar_get_type[C: Core](rt: H<C>) for lean_rt::overrides::FVarIdGetType => (id, ctx, _sref, cctx, csref, _w) -> Obj<IoResult<lean::Expr>> {
        fvar_type_of(rt, id.borrow(), ctx, cctx, csref)
    }
}

lean_rt::prim! {
    /// `FVarId.getType._redArg (fvarId)`, with the Meta and Core contexts and the Core state reference.
    fn fvar_get_type_red[C: Core](rt: H<C>) for lean_rt::overrides::FVarIdGetTypeRedArg => (id, ctx, cctx, csref, _w) -> Obj<IoResult<lean::Expr>> {
        fvar_type_of(rt, id.borrow(), ctx, cctx, lent_cell(csref.raw()))
    }
}

lean_rt::prim! {
    /// `withSynthesizeImp (k) (postpone)` in `TermElabM`.
    fn with_synthesize[C: Core](rt: H<C>) for lean_rt::overrides::TermWithSynthesizeImp => (ty, k, postpone, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        with_synthesis_scope(rt, tsref.raw(), |rt| rt.fallback_fn((ty, k, postpone, tctx, tsref, ctx, sref, cctx, csref, w)))
    }
}

lean_rt::prim! {
    /// `withSynthesizeImp._redArg (k) (postpone)` in `TermElabM`.
    fn with_synthesize_red[C: Core](rt: H<C>) for lean_rt::overrides::TermWithSynthesizeImpRedArg => (k, postpone, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        with_synthesis_scope(rt, tsref.raw(), |rt| rt.fallback_fn((k, postpone, tctx, tsref, ctx, sref, cctx, csref, w)))
    }
}

lean_rt::prim! {
    /// `withSynthesizeLightImp (k)` in `TermElabM`.
    fn with_synthesize_light[C: Core](rt: H<C>) for lean_rt::overrides::TermWithSynthesizeLightImp => (ty, k, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        with_synthesis_scope(rt, tsref.raw(), |rt| rt.fallback_fn((ty, k, tctx, tsref, ctx, sref, cctx, csref, w)))
    }
}

lean_rt::prim! {
    /// `withSynthesizeLightImp._redArg (k)` in `TermElabM`.
    fn with_synthesize_light_red[C: Core](rt: H<C>) for lean_rt::overrides::TermWithSynthesizeLightImpRedArg => (k, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        with_synthesis_scope(rt, tsref.raw(), |rt| rt.fallback_fn((k, tctx, tsref, ctx, sref, cctx, csref, w)))
    }
}

lean_rt::prim! {
    /// `Term.saveState` in `TermElabM`.
    fn save_state[C: Core](rt: H<C>) for lean_rt::overrides::TermSaveState => (tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::TermSavedState>> {
        let r = rt.fallback_fn((tctx, tsref, ctx, sref, cctx, csref, w))?;
        term_save_state_of(rt, tsref.raw(), r)
    }
}

lean_rt::prim! {
    /// `Term.saveState._redArg (tsref) (sref) (csref)`.
    fn save_state_red[C: Core](rt: H<C>) for lean_rt::overrides::TermSaveStateRedArg => (tsref, sref, csref, w) -> Obj<IoResult<lean::TermSavedState>> {
        let r = rt.fallback_fn((tsref, sref, csref, w))?;
        term_save_state_of(rt, tsref.raw(), r)
    }
}

lean_rt::prim! {
    /// `Term.SavedState.restore (s) (restoreInfo)` in `TermElabM`.
    fn saved_state_restore[C: Core](rt: H<C>) for lean_rt::overrides::TermSavedStateRestore => (s, restore_info, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        let saved = s.clone();
        term_saved_state_restore_of(rt, saved.borrow(), tsref.raw(), |rt| rt.fallback_fn((s, restore_info, tctx, tsref, ctx, sref, cctx, csref, w)))
    }
}

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_specialized("Lean.MessageData.formatAux", super::messages::format_message::<C>);
    rt.over_sig::<lean_rt::overrides::LeapTermStateRoot>(term_state_root::<C>);
    rt.over_sig::<lean_rt::overrides::MatchGetMatcherInfo>(matcher_info::<C>);
    if super::file_build() { rt.over_sig::<lean_rt::overrides::EnvironmentGetProjectionFnInfo>(projection_info::<C>); }
    rt.over_sig::<lean_rt::overrides::CoreCheckSystem>(check_system_prim::<C>);
    rt.over_sig::<lean_rt::overrides::FVarIdGetType>(fvar_get_type::<C>);
    rt.over_sig::<lean_rt::overrides::FVarIdGetTypeRedArg>(fvar_get_type_red::<C>);
    rt.over_sig::<lean_rt::overrides::TermWithSynthesizeImp>(with_synthesize::<C>);
    rt.over_sig::<lean_rt::overrides::TermWithSynthesizeImpRedArg>(with_synthesize_red::<C>);
    rt.over_sig::<lean_rt::overrides::TermWithSynthesizeLightImp>(with_synthesize_light::<C>);
    rt.over_sig::<lean_rt::overrides::TermWithSynthesizeLightImpRedArg>(with_synthesize_light_red::<C>);
    rt.over_sig::<lean_rt::overrides::TermSaveState>(save_state::<C>);
    rt.over_sig::<lean_rt::overrides::TermSaveStateRedArg>(save_state_red::<C>);
    rt.over_sig::<lean_rt::overrides::TermSavedStateRestore>(saved_state_restore::<C>);
    terms::register(rt);
    let ps: &[(&str, Typed<H<C>>)] = &[
        ("Leap.currentMessages", super::messages::current_prim::<C>()),
        ("Leap.commitMessages", super::messages::commit_prim::<C>()),
        ("Leap.currentSnapshotTasks", super::messages::current_snapshot_tasks_prim::<C>()),
        ("Leap.commitSnapshotTasks", super::messages::commit_snapshot_tasks_prim::<C>()),
        ("Leap.renderCapturedMessage", super::messages::render_captured_prim::<C>()),
    ];
    rt.over_sig::<lean_rt::overrides::MetaWhnfCore>(whnf_core::<C>);
    rt.over_sig::<lean_rt::overrides::MetaCanUnfoldDefault>(can_unfold_default::<C>);
    rt.over_sig::<lean_rt::overrides::MetaSynthInstance>(synth_instance::<C>);
    rt.over_sig::<lean_rt::overrides::MetaSynthInstanceCore>(synth_instance_core::<C>);
    rt.over_sig::<lean_rt::overrides::MetaInferConstType>(infer_const_type::<C>);
    rt.over_sig::<lean_rt::overrides::MetaGetUnfoldableConst>(get_unfoldable_const::<C>);
    rt.over_sig::<lean_rt::overrides::MetaGetUnfoldableConstNoEx>(get_unfoldable_const_no_ex::<C>);
    rt.over_sig::<lean_rt::overrides::MetaWhnfCoreGo>(whnf_core_go::<C>);
    rt.over_sig::<lean_rt::overrides::MatchIsMatchEqnTheorem>(is_match_eqn_theorem::<C>);
    rt.over_sig::<lean_rt::overrides::GetReducibilityStatusCore>(reducibility_status::<C>);
    rt.over_sig::<lean_rt::overrides::LeapInitHeartbeats>(init_heartbeats::<C>);
    rt.over_sig::<lean_rt::overrides::LeapSuppressElabErrors>(suppress_elab_errors::<C>);
    rt.over_sig::<lean_rt::overrides::MkAppN>(mk_app_n::<C>);
    rt.over_sig::<lean_rt::overrides::MetaMkAppM>(mk_app_m::<C>);
    rt.over_sig::<lean_rt::overrides::MetaMkAppMTerm>(mk_app_m_term::<C>);
    rt.over_sig::<lean_rt::overrides::TermRegisterMVarErrorInfo>(register_mvar_error_info::<C>);
    rt.over_sig::<lean_rt::overrides::TermRegisterMVarErrorInfoRedArg>(register_mvar_error_info_red::<C>);
    rt.over_sig::<lean_rt::overrides::TermRegisterMVarArgName>(register_mvar_arg_name::<C>);
    rt.over_sig::<lean_rt::overrides::TermRegisterMVarArgNameRedArg>(register_mvar_arg_name_red::<C>);
    rt.over_sig::<lean_rt::overrides::TermRegisterLevelMVarErrorInfo>(register_level_mvar_error_info::<C>);
    rt.over_sig::<lean_rt::overrides::TermRegisterLevelMVarErrorInfoRedArg>(register_level_mvar_error_info_red::<C>);
    rt.over_sig::<lean_rt::overrides::MetaWhnfD>(whnf_d::<C>);
    rt.over_sig::<lean_rt::overrides::MetaWhnfR>(whnf_r::<C>);
    rt.over_sig::<lean_rt::overrides::MetaWhnfI>(whnf_i::<C>);
    rt.over_sig::<lean_rt::overrides::MetaWhnfEasyCases>(whnf_easy_cases::<C>);
    rt.over_sig::<lean_rt::overrides::MetaMkLambdaFVars>(mk_lambda_fvars::<C>);
    rt.over_sig::<lean_rt::overrides::MetaMkForallFVars>(mk_forall_fvars::<C>);
    rt.over_sig::<lean_rt::overrides::MetaMkAuxTheorem>(mk_aux_theorem::<C>);
    rt.over_sig::<lean_rt::overrides::TacticEvalTactic>(eval_tactic::<C>);
    rt.over_sig::<lean_rt::overrides::TermElabTerm>(elab_term::<C>);
    rt.over_sig::<lean_rt::overrides::TermElabDo>(elab_do::<C>);
    rt.over_sig::<lean_rt::overrides::LeapRunFixedTerm>(run_fixed_term::<C>);
    rt.over_sig::<lean_rt::overrides::LeapRunNativeDoAction>(run_native_do_action::<C>);
    rt.over_sig::<lean_rt::overrides::TermSynthesizeSyntheticMVars>(synthesize::<C>);
    rt.over_sig::<lean_rt::overrides::TermSynthesizeSyntheticMVarsNoPostponing>(synthesize_no_postponing::<C>);
    rt.over_sig::<lean_rt::overrides::TermSynthesizeUsingDefault>(synthesize_using_default::<C>);
    rt.over_sig::<lean_rt::overrides::TermLogUnassignedUsingErrorInfos>(log_unassigned_using_error_infos::<C>);
    rt.over_sig::<lean_rt::overrides::TermLogUnassignedLevelMVarsUsingErrorInfos>(log_unassigned_levels::<C>);
    rt.over_sig::<lean_rt::overrides::MatchGetEquationsForImpl>(get_match_equations::<C>);
    rt.over_sig::<lean_rt::overrides::LeapKeptFrameOptions>(frame_options::<C>);
    rt.over_sig::<lean_rt::overrides::LeapKeptKeyedConfig>(keyed_config::<C>);
    rt.over_sig::<lean_rt::overrides::LeapAuxDeclNGen>(aux_decl_ngen::<C>);
    rt.over_sig::<lean_rt::overrides::LeapSetAuxDeclNGen>(set_aux_decl_ngen::<C>);
    rt.over_sig::<lean_rt::overrides::ComputedFieldsSetComputedFields>(set_computed_fields::<C>);
    rt.over_sig::<lean_rt::overrides::CommandElabCommand>(elab_command::<C>);
    rt.over_sig::<lean_rt::overrides::CommandElabDeclaration>(elab_declaration::<C>);
    for &(n, f) in ps {
        rt.over_typed(n, f);
    }
}

#[cfg(test)]
mod expression_tests {
    use super::*;
    use super::handles::tags;
    use super::super::owned;
    use lean_rt::interp::Own;
    use lean_rt::typed::arg;

    /// `FVarId.getType` on the words `[fvarId, ctx, sref, cctx, csref, world]` (borrowed).
    fn fvar_type_words<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
        // SAFETY: the query's arguments, borrowed for the call.
        let (id, ctx) = unsafe { (Ref::from_raw(a[0] as O).cast(), Ref::from_raw(a[1] as O).cast()) };
        fvar_type_of(rt, id, ctx, unsafe { Ref::from_raw(a[3] as O).cast() }, lent_cell(a[4] as O)).map(|o| o.into_raw() as u64)
    }

    /// `getProjectionFnInfo?` on the words `[env, projName]` (borrowed).
    fn projection_info_words<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
        // SAFETY: the query's arguments, borrowed for the call.
        let (env, name) = unsafe { (Ref::from_raw(a[0] as O), Ref::from_raw(a[1] as O).cast::<lean::Name>()) };
        projection_info_of(rt, env.to_owned(), name.to_owned()).map(|o| o.into_raw() as u64)
    }

    /// `liftLooseBVars` (`lowerLooseBVars` when `lower`) on the words `[e, s, d]`.
    fn shift<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], lower: bool) -> R<u64> {
        let (e, s, d) = unsafe { (Ref::from_raw(a[0] as O).cast(), Ref::from_raw(a[1] as O).cast(), Ref::from_raw(a[2] as O).cast()) };
        if lower { lower_loose_of(rt, e, s, d) } else { lift_loose_of(rt, e, s, d) }.map(|o| o.into_raw() as u64)
    }
    /// `findImpl?` (`findExtImpl?` when `ext`) on the words `[p, e]`.
    fn search<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], ext: bool) -> R<u64> {
        let (p, e) = unsafe { (Ref::from_raw(a[0] as O), Ref::from_raw(a[1] as O).cast()) };
        find_of(rt, p, e, ext).map(|o| o.into_raw() as u64)
    }
    fn find_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { search(rt, a, false) }
    fn find_ext_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { search(rt, a, true) }
    fn lift_loose_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { shift(rt, a, false) }
    fn lower_loose_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { shift(rt, a, true) }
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
                fn fixed<const MODE: u8>(rt: &mut Rt<H<Native>>, a: &[u64]) -> R<u64> {
                    // SAFETY: `whnf`'s arguments, borrowed for the call.
                    let (e, m) = unsafe { (Ref::from_raw(a[0] as O).cast(), MetaRefs::of_words(&a[1..5])) };
                    whnf_fixed_of::<Native, MODE>(rt, e, m).map(|o| o.into_raw() as u64)
                }
                for (name, handler) in [("Lean.Meta.whnfD", fixed::<1> as Prim<H<Native>>),
                    ("Lean.Meta.whnfR", fixed::<2>), ("Lean.Meta.whnfI", fixed::<3>)] {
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
            // `instantiateRange` (`instantiateRevRange` when `rev`) of term `e` by `values[begin..end]`.
            let inst_range_of = |rt: &mut Rt<H<Native>>, e: O, begin: usize, end: usize, rev: bool| {
                let (begin, end) = (Obj::<Nat>::small(begin), Obj::<Nat>::small(end));
                let (e, subst) = unsafe { (Ref::from_raw(e).cast(), Ref::from_raw(values).cast()) };
                inst_range(rt, e, begin.borrow(), end.borrow(), subst, rev)
            };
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
                        for rev in [false, true] {
                            let result = inst_range_of(rt, term, begin, end, rev).unwrap();
                            if begin == end || term == expr(&mut rt.host, closed).into_raw() { assert_eq!(result.borrow().raw(), term); }
                        }
                    }
                }
            }
            let name = lean_rt::images::mk_name("closedObject");
            let closed_object = rt.call_borrowing(rt.host.hs.expr_ctor[4], &[name as u64, bx(0) as u64]).unwrap() as O;
            dec(name);
            let before = rt.elab().m.st.ex.local_len();
            assert!(!has_loose_bvar_of(rt, unsafe { Ref::from_raw(closed_object).cast() }, Obj::<Nat>::small(0).borrow()).unwrap());
            for handler in [lift_loose_in::<Native> as Prim<H<Native>>, lower_loose_in::<Native>] {
                let result = handler(rt, &[closed_object as u64, bx(0) as u64, bx(1) as u64]).unwrap() as O;
                assert_eq!(result, closed_object);
                dec(result);
            }
            assert_eq!(rt.elab().m.st.ex.local_len(), before);
            dec(closed_object);
            let typed: Vec<Ref<lean::Expr>> = locals.iter().map(|&l| unsafe { Ref::from_raw(l).cast() }).collect();
            let closed_local = inst_go(rt, typed[0], &typed[1..], false).unwrap().into_raw();
            assert_eq!(closed_local, locals[0]);
            dec(closed_local);
            let closed = expr(&mut rt.host, closed).into_raw();
            assert!(inst_range_of(rt, closed, 2, 1, false).is_err());
            assert!(inst_range_of(rt, closed, 0, 4, true).is_err());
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
                    assert!(!has_loose_bvar_of(rt, unsafe { Ref::from_raw(value as O).cast() }, unsafe { Ref::from_raw(index as O).cast() }).unwrap());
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
                for (f, input, handler) in [(get_type, id, fvar_type_words::<Native> as Prim<H<Native>>)] {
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
            let f = rt.find_str("Lean.Core.checkSystem").expect("Lean.Core.checkSystem");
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
                        // SAFETY: `checkSystem`'s arguments, borrowed for the call.
                        let actual = unsafe { check_system_of(rt, Ref::from_raw(module).cast(), Ref::from_raw(ctx).cast(), Ref::from_raw(bx(0)).cast()) }.unwrap().into_raw();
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
                    let actual = unsafe { can_unfold_default_of(rt, Ref::from_raw(cfg).cast(), Ref::from_raw(info).cast(), Ref::from_raw(state).cast()) }.unwrap().into_raw();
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
                rt.fns[f as usize].kind = lean_rt::interp::Kind::Prim(projection_info_words, Own::Borrow);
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
            let f: lean_rt::typed::Fun<(Obj<lean::Expr>, Ref<'_, Array<lean::Expr>>), Obj<lean::Expr>> = rt.typed_fn(rt.find(lean_rt::images::mk_name("Lean.mkAppN")).unwrap());
            let head = lean_expr(&mut rt.host, prop);
            for n in 0..=3 {
                let args = Obj::array_of(std::iter::repeat_n(head.clone(), n));
                let mut expected_head = head.clone();
                for _ in 0..3 {
                    let expected = rt.call_fn_ir(f, (expected_head.clone(), args.borrow())).unwrap();
                    let actual = mk_app_n_of(rt, expected_head, args.borrow()).unwrap();
                    assert!(terms::eq(rt, expected.borrow(), actual.borrow(), true).unwrap());
                    assert_eq!(handles::expr_data(rt, expected.borrow().erase()).unwrap(), handles::expr_data(rt, actual.borrow().erase()).unwrap());
                    expected_head = expected;
                }
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
