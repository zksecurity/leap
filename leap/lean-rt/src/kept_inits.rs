//! Recording and warm-replaying startup `[init]` initializers through a two-segment kept image
//! ([`crate::region::compact_kept`] / [`crate::region::map_kept`]).
//!
//! Cold start runs every initializer once in exact source order while watching non-`Pure` primitives
//! (by swapping `Entry::Prim` and `Kind::Prim*` only for the duration of `run_inits`, leaving zero
//! overhead afterwards). An initializer that only observes process state (`Observe`, or produces an
//! `External` such as a fresh mutex) and touches no pre-existing cell or unforced thunk is kept live
//! in `tainted_consts` for this process, omitted from the kept image, and recorded in `deferred` so
//! warm starts run it fresh. Any initializer that performs an external action (`Act` or `Foreign`) or
//! both depends on process state and touches an older cell fails closed: recording aborts and cold
//! start completes identically to plain `run_inits`.
//!
//! Warm start maps the kept image, installs its constants, and runs `deferred` under the same watch.
//! If any deferred initializer attempts an `Act`/`Foreign` call or touches any older shared cell or
//! unforced shared thunk, the watch traps *before* executing the operation and returns
//! [`KeptInstallError::WarmFallback`] so the caller can fall back cleanly.
#![forbid(unsafe_code)]

use super::{Entry, Host, InitializedValue, Kind, Own, Prim, R, Rt, trap};
use crate::containers::ByteArray;
use crate::externs::InitEffect;
use crate::obj::{Any, Obj, ObjKind, Ref};
use crate::region::KeptRegion;
use crate::view::Array;
use rustc_hash::{FxHashMap, FxHashSet};

/// Recording/absorption mode active on [`Rt`].
pub(crate) enum AbsorbMode<H: Host> {
    Off,
    /// Preparing learned code or computing pure constants in [`Rt::absorb`].
    Learned,
    /// Cold-start single-pass recording of startup initializers in [`Rt::run_inits_recording`].
    InitRecord(Box<InitRecordState<H>>),
    /// Warm-start execution of deferred initializers in [`Rt::install_kept_initialized`].
    InitWarmDeferred(Box<InitWarmState<H>>),
}

impl<H: Host> AbsorbMode<H> {
    #[inline]
    pub(crate) fn is_learned(&self) -> bool {
        matches!(self, Self::Learned)
    }

    #[inline]
    pub(crate) fn is_init_watch(&self) -> bool {
        matches!(self, Self::InitRecord(_) | Self::InitWarmDeferred(_))
    }
}

impl<H: Host> Rt<H> {
    /// Record an impure host action from a conditionally-pure host override when its host-backed branch is taken
    /// during kept-initializer recording or warm deferred replay. Outside init watch this is a single tag check.
    #[inline]
    pub fn note_init_act(&mut self, what: &str) -> R<()> {
        match &mut self.absorbing {
            AbsorbMode::InitRecord(st) => {
                st.cur_acted = true;
                if st.cur_act_name.is_none() {
                    st.cur_act_name = Some(what.to_string());
                }
                Ok(())
            }
            AbsorbMode::InitWarmDeferred(st) => {
                if st.fallback.is_none() {
                    st.fallback = Some(format!("deferred initializer invoked host action {what}"));
                }
                trap(String::new())
            }
            _ => Ok(()),
        }
    }
}

struct WatchedSlot<H: Host> {
    orig_entry: Entry<H>,
    orig_kind: Kind<H>,
    orig_prim: Prim<H>,
    orig_own: Own,
}

pub(crate) struct InitRecordState<H: Host> {
    watched: FxHashMap<u32, WatchedSlot<H>>,
    /// Live values of tainted `[init]` and lazy constants (kept live for this process, omitted from the kept image).
    pub(crate) tainted_consts: FxHashMap<u32, Entry<H>>,
    /// Deferred `[init]` declaration IDs in exact source order.
    deferred: Vec<u32>,
    /// Non-`[init]` lazy constants computed while the current top-level initializer ran.
    pub(crate) cur_forced_lazy: Vec<u32>,
    /// Top-level initializer currently executing (`None` between initializers).
    pub(crate) cur_init: Option<u32>,
    cur_observed: bool,
    cur_acted: bool,
    cur_touched_older_cell: bool,
    pub(crate) cur_read_tainted: bool,
    /// Set when any initializer acts, nests another `[init]`, or combines observation/taint with older-cell access.
    pub(crate) aborted: bool,
    pub(crate) abort_reason: Option<String>,
    cur_act_name: Option<String>,
}

pub(crate) struct InitWarmState<H: Host> {
    watched: FxHashMap<u32, WatchedSlot<H>>,
    fallback: Option<String>,
}

/// Output of a successful [`Rt::run_inits_recording`] pass.
pub struct KeptInitImage {
    pub bytes: Vec<u8>,
    pub kept_obj_consts: usize,
    pub kept_scalar_consts: usize,
    pub deferred: Vec<u32>,
}

/// Outcome of [`Rt::run_inits_recording`].
pub struct KeptInitResult {
    pub failed: Vec<String>,
    pub image: Option<KeptInitImage>,
    pub abort_reason: Option<String>,
}

/// Why [`Rt::install_kept_initialized`] could not complete from a kept image.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KeptInstallError {
    /// Kept image contents did not match this runtime's import/init order (corrupt or stale image).
    Mismatch(String),
    /// A deferred initializer attempted an action or touched an older shared cell/thunk before executing it.
    WarmFallback(String),
}

impl std::fmt::Display for KeptInstallError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Mismatch(msg) => write!(f, "kept image mismatch: {msg}"),
            Self::WarmFallback(msg) => write!(f, "kept initializer warm fallback: {msg}"),
        }
    }
}

/// Watched wrapper for `InitEffect::Observe` primitives.
fn watched_observe<H: Host>(rt: &mut Rt<H>, args: &[u64]) -> R<u64> {
    let f = rt.current();
    let orig_prim = match &mut rt.absorbing {
        AbsorbMode::InitRecord(rec) => {
            rec.cur_observed = true;
            rec.watched[&f].orig_prim
        }
        AbsorbMode::InitWarmDeferred(warm) => warm.watched[&f].orig_prim,
        _ => unreachable!("watched_observe invoked outside init watch"),
    };
    orig_prim(rt, args)
}

/// Watched wrapper for `InitEffect::Act` primitives (and unmarked host overrides).
fn watched_act<H: Host>(rt: &mut Rt<H>, args: &[u64]) -> R<u64> {
    let f = rt.current();
    let (orig_prim, orig_own, warm_trap) = match &mut rt.absorbing {
        AbsorbMode::InitRecord(rec) => {
            rec.cur_acted = true;
            let slot = &rec.watched[&f];
            (slot.orig_prim, slot.orig_own, false)
        }
        AbsorbMode::InitWarmDeferred(warm) => {
            let slot = &warm.watched[&f];
            (slot.orig_prim, slot.orig_own, true)
        }
        _ => unreachable!("watched_act invoked outside init watch"),
    };
    if !warm_trap {
        let name = rt.name_of(f);
        if let AbsorbMode::InitRecord(rec) = &mut rt.absorbing && rec.cur_act_name.is_none() {
            rec.cur_act_name = Some(name);
        }
        return orig_prim(rt, args);
    }
    let name = rt.name_of(f);
    if orig_own != Own::Borrow {
        rt.release_owned(f, args);
    }
    if let AbsorbMode::InitWarmDeferred(warm) = &mut rt.absorbing {
        warm.fallback = Some(format!("deferred initializer called {name}"));
    }
    trap(format!("deferred initializer called {name}"))
}

impl<H: Host> Rt<H> {
    /// Record an `Observe` event (defense-in-depth for `differs_between_processes`).
    pub(crate) fn on_differs_between_processes(&mut self) -> R<()> {
        match &mut self.absorbing {
            AbsorbMode::Learned => trap("a constant computed ahead uses what differs between processes"),
            AbsorbMode::InitRecord(rec) => {
                rec.cur_observed = true;
                Ok(())
            }
            AbsorbMode::Off | AbsorbMode::InitWarmDeferred(_) => Ok(()),
        }
    }

    /// Record a standard-stream access (`std_stream`, including OOB `Array.get!`/`String.get!` prints).
    pub(crate) fn on_std_stream(&mut self) -> R<()> {
        match &mut self.absorbing {
            AbsorbMode::Learned => trap("a constant computed ahead uses a standard stream"),
            AbsorbMode::InitRecord(rec) => {
                rec.cur_acted = true;
                Ok(())
            }
            AbsorbMode::InitWarmDeferred(warm) => {
                warm.fallback = Some("deferred initializer used a standard stream".into());
                trap("deferred initializer used a standard stream")
            }
            AbsorbMode::Off => Ok(()),
        }
    }

    /// Record a `Kind::Foreign` call while init watch is active.
    pub(crate) fn on_foreign_call(&mut self, f: u32, args: &[u64]) -> R<()> {
        match &mut self.absorbing {
            AbsorbMode::InitRecord(rec) => {
                rec.cur_acted = true;
                Ok(())
            }
            AbsorbMode::InitWarmDeferred(_) => {
                let name = self.name_of(f);
                self.release_owned(f, args);
                if let AbsorbMode::InitWarmDeferred(warm) = &mut self.absorbing {
                    warm.fallback = Some(format!("deferred initializer called foreign {name}"));
                }
                trap(format!("deferred initializer called foreign {name}"))
            }
            AbsorbMode::Off | AbsorbMode::Learned => Ok(()),
        }
    }

    /// Watch hook called by `watched_ref_*` and `watched_thunk_get` before touching `cell`.
    /// When `is_thunk` is true, only an *unforced* shared thunk counts as an older-cell touch.
    pub(crate) fn on_watched_cell(&mut self, cell: Ref<'_>, is_thunk: bool) -> R<()> {
        let older_cell = if is_thunk {
            cell.is_shared_cell() && cell.thunk_value_ref().is_none()
        } else {
            cell.is_shared_cell()
        };
        if !older_cell {
            return Ok(());
        }
        match &mut self.absorbing {
            AbsorbMode::InitRecord(rec) => {
                rec.cur_touched_older_cell = true;
                Ok(())
            }
            AbsorbMode::InitWarmDeferred(warm) => {
                let what = if is_thunk { "forced an unforced older thunk" } else { "touched an older reference cell" };
                warm.fallback = Some(format!("deferred initializer {what}"));
                trap(format!("deferred initializer {what}"))
            }
            AbsorbMode::Off | AbsorbMode::Learned => Ok(()),
        }
    }

    /// Build the temporary watched-primitive map and install wrappers on all non-`Pure` primitives.
    fn install_init_watch(&mut self) -> FxHashMap<u32, WatchedSlot<H>> {
        let candidates: Vec<u32> = match self.fns.mapped_primitive_candidates() {
            Some(ids) => ids,
            None => (0..self.fns.len() as u32).collect(),
        };
        let mut to_watch: Vec<(u32, Prim<H>, Own, Prim<H>)> = Vec::new();
        {
            let reg = self.registry();
            for f in candidates {
                let fun = &self.fns[f as usize];
                let Some((orig_prim, orig_own)) = fun.kind.as_prim() else { continue };
                let effect = reg.init_effect(fun.name());
                let wrapper: Option<Prim<H>> = match effect {
                    InitEffect::Pure => None,
                    InitEffect::Observe => Some(watched_observe::<H>),
                    InitEffect::Act => Some(watched_act::<H>),
                    InitEffect::Cell => match fun.name().to_string().as_str() {
                        "ST.Prim.Ref.get" => Some(crate::prims::sys::watched_ref_get::<H>().imp),
                        "ST.Prim.Ref.put" => Some(crate::prims::sys::watched_ref_put::<H>().imp),
                        "ST.Prim.Ref.swap" => Some(crate::prims::sys::watched_ref_swap::<H>().imp),
                        "ST.Prim.Ref.take" => Some(crate::prims::sys::watched_ref_take::<H>().imp),
                        "Thunk.get" => Some(crate::prims::sys::watched_thunk_get::<H>().imp),
                        // OOB-printing accessors (`Array.get!Internal`, `String.get!`, etc.) only have an
                        // effect if they hit `io::eprintln` -> `std_stream` -> `on_std_stream()`.
                        _ => None,
                    },
                };
                if let Some(w) = wrapper {
                    to_watch.push((f, orig_prim, orig_own, w));
                }
            }
        }
        let mut watched = FxHashMap::default();
        watched.reserve(to_watch.len());
        for (f, orig_prim, orig_own, wrapper) in to_watch {
            let orig_entry = self.entry.get_copy(f as usize);
            let orig_kind = std::mem::replace(&mut self.fns[f as usize].kind, Kind::prim(wrapper, orig_own));
            if let Entry::Prim(_, owned) = orig_entry {
                self.entry[f as usize] = Entry::Prim(wrapper, owned);
            }
            watched.insert(f, WatchedSlot { orig_entry, orig_kind, orig_prim, orig_own });
        }
        watched
    }

    fn restore_init_watch(&mut self, watched: FxHashMap<u32, WatchedSlot<H>>) {
        for (f, slot) in watched {
            self.fns[f as usize].kind = slot.orig_kind;
            self.entry[f as usize] = slot.orig_entry;
        }
    }

    /// Collect all `Ref`/`Thunk` cells already reachable from `self.entry` before `run_inits` begins.
    fn collect_pre_init_cells(&self, imported: usize) -> FxHashSet<usize> {
        let mut cells = FxHashSet::default();
        let mut seen = FxHashSet::default();
        let mut todo = Vec::new();
        for (id, entry) in self.entry.iter_non_slow(imported) {
            if let Some((_, Some(obj))) = self.initialized_value(id, entry) {
                todo.push(obj);
            }
        }
        while let Some(obj) = todo.pop() {
            let r = obj.borrow();
            if r.is_scalar() || !seen.insert(r.addr()) {
                continue;
            }
            match r.object_kind() {
                ObjKind::Ref => {
                    cells.insert(r.addr());
                    todo.push(r.read_ref_cell(false));
                }
                ObjKind::Thunk => {
                    cells.insert(r.addr());
                    if let Some(v) = r.thunk_value_owned() {
                        todo.push(v);
                    }
                }
                ObjKind::Ctor(_) | ObjKind::Array | ObjKind::Closure => {
                    todo.extend(r.children().map(Ref::to_owned));
                }
                _ => {}
            }
        }
        cells
    }

    /// Returns `true` if `obj` reaches any value that [`crate::region::compact_kept`] would refuse
    /// (`External`, `Promise`, incomplete `Task`, unforced `Thunk`, or closure targeting a non-imported function).
    ///
    /// Pure immutable subgraphs (reaching no `Ref`/`Thunk`/`Task`) that pass are recorded in `clean_immutable`
    /// so shared persistent DAGs across thousands of startup initializers are walked at most once.
    fn value_has_uncompactable(obj: &Obj, imported: usize, clean_immutable: &mut FxHashSet<usize>) -> bool {
        enum Step {
            Visit(Obj),
            Finish { addr: usize, mut_before: usize },
        }
        let mut seen: FxHashSet<usize> = FxHashSet::default();
        let mut stack: Vec<Step> = vec![Step::Visit(obj.clone())];
        let mut mut_count: usize = 0;
        while let Some(step) = stack.pop() {
            match step {
                Step::Finish { addr, mut_before } => {
                    if mut_count == mut_before {
                        clean_immutable.insert(addr);
                    }
                }
                Step::Visit(cur) => {
                    let r = cur.borrow();
                    if r.is_scalar() {
                        continue;
                    }
                    let addr = r.addr();
                    if clean_immutable.contains(&addr) || !seen.insert(addr) {
                        continue;
                    }
                    match r.object_kind() {
                        ObjKind::External | ObjKind::Promise => return true,
                        ObjKind::Thunk => {
                            mut_count += 1;
                            let Some(v) = r.thunk_value_owned() else { return true };
                            stack.push(Step::Visit(v));
                        }
                        ObjKind::Task => {
                            mut_count += 1;
                            let Some(v) = r.task_result() else { return true };
                            stack.push(Step::Visit(v.to_owned()));
                        }
                        ObjKind::Ref => {
                            mut_count += 1;
                            stack.push(Step::Visit(r.read_ref_cell(false)));
                        }
                        ObjKind::Closure => {
                            let Some((f, _, _)) = r.closure_info() else { return true };
                            if (f as usize) >= imported {
                                return true;
                            }
                            let mut_before = mut_count;
                            stack.push(Step::Finish { addr, mut_before });
                            for child in r.children() {
                                if !child.is_scalar() && !clean_immutable.contains(&child.addr()) {
                                    stack.push(Step::Visit(child.to_owned()));
                                }
                            }
                        }
                        ObjKind::Ctor(_) | ObjKind::Array => {
                            let mut_before = mut_count;
                            stack.push(Step::Finish { addr, mut_before });
                            for child in r.children() {
                                if !child.is_scalar() && !clean_immutable.contains(&child.addr()) {
                                    stack.push(Step::Visit(child.to_owned()));
                                }
                            }
                        }
                        _ => {
                            clean_immutable.insert(addr);
                        }
                    }
                }
            }
        }
        false
    }

    /// Exhaustive parity check over every field of [`Rt`] before saving a kept-initializer image.
    /// Destructures `self` so any new mutable runtime state forces an explicit decision here.
    fn is_clean_for_kept(
        &self,
        fns_len_before: usize,
        by_name_len_before: usize,
        uninit_before: usize,
        ir_dups_before: usize,
        extern_links_before: usize,
    ) -> bool {
        let Self {
            fns,
            signature_errors,
            calls: _,
            linked: _,
            by_name,
            inherited_by_name,
            imported_names: _,
            registered_suffixes: _,
            prims: _,
            overrides: _,
            specialized: _,
            reduced_original: _,
            exported_original: _,
            export_symbols: _,
            inits: _,
            ir_dup_collisions,
            extern_links,
            uninitialized,
            stack: _,
            entry: _,
            host,
            externs_reached: _,
            trace,
            check_ownership: _,
            trace_frames: _,
            profile,
            meter,
            categories,
            inline_bodies: _,
            primitive_builtins: _,
            frames,
            import_thunks,
            trapped_frames,
            initializing,
            init_order,
            initialized_startup: _,
            init_origins,
            io,
            tasks,
            background_tasks,
            native: _,
            fallback_native: _,
            prepared: _,
            taken,
            shared_init_roots,
            changed_cells,
            learning,
            pure_constants,
            absorbing,
            directory_key: _,
            slots_cache: _,
            file_name_ptr,
            file_name_observed,
            shared_refs,
            kept_region,
        } = self;
        fns.len() == fns_len_before
            && signature_errors.is_empty()
            && by_name.len() == by_name_len_before
            && inherited_by_name.is_empty()
            && ir_dup_collisions.len() == ir_dups_before
            && extern_links.len() == extern_links_before
            && uninitialized.len() == uninit_before
            && !*trace
            && profile.is_none()
            && meter.is_none()
            && categories.is_none()
            && frames.is_empty()
            && !*import_thunks
            && trapped_frames.is_empty()
            && *initializing == 0
            && init_order.is_empty()
            && init_origins.is_empty()
            && io.is_clean_for_kept()
            && !tasks.has_pending()
            && background_tasks.is_empty()
            && taken.is_empty()
            && shared_init_roots.is_empty()
            && changed_cells.is_empty()
            && learning.is_none()
            && pure_constants.is_empty()
            && matches!(absorbing, AbsorbMode::Off)
            && *file_name_ptr == 0
            && !*file_name_observed
            && shared_refs.is_none()
            && kept_region.is_none()
            && host.is_clean_for_kept()
    }

    /// Run startup initializers once in source order while recording a two-segment kept image at `base`.
    /// Cold runtime state is always identical to [`Rt::run_inits`], even when recording fails closed.
    pub fn run_inits_recording(&mut self, base: usize) -> KeptInitResult {
        self.initialize_shared(|rt| rt.run_inits_recording_inner(base))
    }

    fn run_inits_recording_inner(&mut self, base: usize) -> KeptInitResult {
        let imported = self.fns.imported_len();
        let fns_len_before = self.fns.len();
        let by_name_len_before = self.by_name.len();
        let uninit_before = self.uninitialized.len();
        let ir_dups_before = self.ir_dup_collisions.len();
        let extern_links_before = self.extern_links.len();
        let pre_init_cells = self.collect_pre_init_cells(imported);
        let order = std::mem::take(&mut self.init_order);
        let watched = self.install_init_watch();
        self.absorbing = AbsorbMode::InitRecord(Box::new(InitRecordState {
            watched,
            tainted_consts: FxHashMap::default(),
            deferred: Vec::new(),
            cur_forced_lazy: Vec::new(),
            cur_init: None,
            cur_observed: false,
            cur_acted: false,
            cur_touched_older_cell: false,
            cur_read_tainted: false,
            aborted: false,
            abort_reason: None,
            cur_act_name: None,
        }));

        let mut failed = Vec::new();
        let mut clean_immutable: FxHashSet<usize> = FxHashSet::default();
        let mut idx = 0usize;
        while idx < order.len() {
            let f = order[idx];
            idx += 1;
            let is_value_init = self.inits.contains_key(&f);
            let addr_before = crate::obj::addr_uses();
            if let AbsorbMode::InitRecord(rec) = &mut self.absorbing {
                rec.cur_init = Some(f);
                rec.cur_observed = false;
                rec.cur_acted = false;
                rec.cur_touched_older_cell = false;
                rec.cur_read_tainted = false;
                rec.cur_act_name = None;
                rec.cur_forced_lazy.clear();
            }
            let res = self.initialize_shared(|rt| rt.run_init(f));
            let addr_changed = crate::obj::addr_uses() != addr_before;
            match res {
                Ok(Ok(())) => {
                    self.initialized_startup.push(f);
                }
                Ok(Err(e)) => {
                    failed.push(format!("{}: {}", self.name_of(f), Self::io_error_text(e.borrow())));
                    if let AbsorbMode::InitRecord(rec) = &mut self.absorbing {
                        rec.aborted = true;
                        rec.abort_reason.get_or_insert_with(|| "initializer returned IO.Error".into());
                    }
                }
                Err(super::Trap(t)) => {
                    self.trapped_frames.clear();
                    failed.push(format!("{}: {t}", self.name_of(f)));
                    if let AbsorbMode::InitRecord(rec) = &mut self.absorbing {
                        rec.aborted = true;
                        rec.abort_reason.get_or_insert_with(|| format!("initializer trapped: {t}"));
                    }
                }
            }

            let uncompactable_val = if is_value_init && matches!(&self.absorbing, AbsorbMode::InitRecord(r) if !r.aborted) {
                let ent = self.entry.get_copy(f as usize);
                self.initialized_value(f as usize, ent)
                    .and_then(|(_, root)| root)
                    .is_some_and(|obj| Self::value_has_uncompactable(&obj, imported, &mut clean_immutable))
            } else {
                false
            };

            let init_name = if matches!(&self.absorbing, AbsorbMode::InitRecord(r) if r.aborted || addr_changed || r.cur_acted || ((r.cur_observed || r.cur_read_tainted || uncompactable_val) && (r.cur_touched_older_cell || !is_value_init))) {
                Some(self.name_of(f))
            } else {
                None
            };

            let mut abort_now = false;
            let mut taint_ids: Vec<u32> = Vec::new();
            if let AbsorbMode::InitRecord(rec) = &mut self.absorbing {
                rec.cur_init = None;
                if rec.aborted || addr_changed || rec.cur_acted {
                    rec.aborted = true;
                    abort_now = true;
                    let init_n = init_name.as_deref().unwrap_or("?");
                    rec.abort_reason.get_or_insert_with(|| {
                        if addr_changed {
                            format!("{init_n} inspected raw object address")
                        } else if let Some(act) = rec.cur_act_name.as_deref() {
                            format!("{init_n} called {act}")
                        } else {
                            format!("{init_n} performed an effect")
                        }
                    });
                } else if rec.cur_observed || rec.cur_read_tainted || uncompactable_val {
                    if rec.cur_touched_older_cell || !is_value_init {
                        rec.aborted = true;
                        abort_now = true;
                        let init_n = init_name.as_deref().unwrap_or("?");
                        rec.abort_reason.get_or_insert_with(|| {
                            if rec.cur_touched_older_cell {
                                format!("{init_n} observed/depended on process state and touched an older cell")
                            } else {
                                format!("IO Unit initializer {init_n} observed/depended on process state")
                            }
                        });
                    } else {
                        rec.deferred.push(f);
                        taint_ids.push(f);
                        taint_ids.extend(rec.cur_forced_lazy.drain(..));
                    }
                } else {
                    rec.cur_forced_lazy.clear();
                }
            }

            if !taint_ids.is_empty() {
                let mut moved = Vec::with_capacity(taint_ids.len());
                for id in taint_ids {
                    let prev = std::mem::replace(&mut self.entry[id as usize], Entry::Slow);
                    if matches!(prev, Entry::Const(_) | Entry::ConstShared(_)) {
                        self.relink_native_for(id);
                        moved.push((id, prev));
                    }
                }
                if let AbsorbMode::InitRecord(rec) = &mut self.absorbing {
                    for (id, prev) in moved {
                        rec.tainted_consts.insert(id, prev);
                    }
                }
            }

            if abort_now {
                let reason = if let AbsorbMode::InitRecord(rec) = std::mem::replace(&mut self.absorbing, AbsorbMode::Off) {
                    self.restore_init_watch(rec.watched);
                    for (id, ent) in rec.tainted_consts {
                        self.entry[id as usize] = ent;
                        self.relink_native_for(id);
                    }
                    rec.abort_reason
                } else {
                    None
                };
                // Finish remaining initializers on the normal unwatched path.
                for &rem in &order[idx..] {
                    match self.run_init(rem) {
                        Ok(Ok(())) => self.initialized_startup.push(rem),
                        Ok(Err(e)) => failed.push(format!("{}: {}", self.name_of(rem), Self::io_error_text(e.borrow()))),
                        Err(super::Trap(t)) => {
                            self.trapped_frames.clear();
                            failed.push(format!("{}: {t}", self.name_of(rem)));
                        }
                    }
                }
                return KeptInitResult { failed, image: None, abort_reason: reason };
            }
        }

        let AbsorbMode::InitRecord(rec) = std::mem::replace(&mut self.absorbing, AbsorbMode::Off) else {
            unreachable!("init record mode lost");
        };
        self.restore_init_watch(rec.watched);

        let mut abort_reason = rec.abort_reason;
        let image = if !rec.aborted && failed.is_empty() {
            if !self.is_clean_for_kept(fns_len_before, by_name_len_before, uninit_before, ir_dups_before, extern_links_before) {
                abort_reason = Some("runtime side state was mutated during initialization".into());
                None
            } else {
                match self.encode_kept_image(base, imported, &rec.deferred, &order, &pre_init_cells) {
                    Ok(img) => Some(img),
                    Err(e) => {
                        abort_reason = Some(format!("compact_kept rejected graph: {e}"));
                        None
                    }
                }
            }
        } else {
            None
        };

        // Always restore tainted constants into `self.entry` so this cold process matches normal `run_inits`.
        for (id, ent) in rec.tainted_consts {
            self.entry[id as usize] = ent;
            self.relink_native_for(id);
        }
        KeptInitResult { failed, image, abort_reason }
    }

    fn encode_kept_image(
        &self,
        base: usize,
        imported: usize,
        deferred: &[u32],
        startup_order: &[u32],
        pre_init_cells: &FxHashSet<usize>,
    ) -> Result<KeptInitImage, String> {
        let mut obj_ids: Vec<u32> = Vec::new();
        let mut obj_vals: Vec<Obj> = Vec::new();
        let mut scalar_consts: Vec<(u32, u64)> = Vec::new();
        for (id, entry) in self.entry.iter_non_slow(imported) {
            let Some((val, root)) = self.initialized_value(id, entry) else { continue };
            match root {
                Some(obj) => {
                    obj_ids.push(id as u32);
                    obj_vals.push(obj);
                }
                None => {
                    let word = match val {
                        InitializedValue::Persistent(w) | InitializedValue::Shared(w) => w,
                    };
                    scalar_consts.push((id as u32, word));
                }
            }
        }
        let mut externs: Vec<u32> = self.externs_reached.iter().copied().filter(|&id| (id as usize) < imported).collect();
        externs.sort_unstable();

        let mut meta = Vec::with_capacity(
            20 + obj_ids.len() * 4 + scalar_consts.len() * 12 + deferred.len() * 4 + startup_order.len() * 4 + externs.len() * 4,
        );
        let push_u32 = |buf: &mut Vec<u8>, v: u32| buf.extend_from_slice(&v.to_le_bytes());
        let push_u64 = |buf: &mut Vec<u8>, v: u64| buf.extend_from_slice(&v.to_le_bytes());
        push_u32(&mut meta, obj_ids.len() as u32);
        for &id in &obj_ids { push_u32(&mut meta, id); }
        push_u32(&mut meta, scalar_consts.len() as u32);
        for &(id, word) in &scalar_consts {
            push_u32(&mut meta, id);
            push_u64(&mut meta, word);
        }
        push_u32(&mut meta, deferred.len() as u32);
        for &id in deferred { push_u32(&mut meta, id); }
        push_u32(&mut meta, startup_order.len() as u32);
        for &id in startup_order { push_u32(&mut meta, id); }
        push_u32(&mut meta, externs.len() as u32);
        for &id in &externs { push_u32(&mut meta, id); }

        let values_arr = Obj::array_of(obj_vals.into_iter()).erase();
        let meta_arr = Obj::<ByteArray>::of_slice(&meta).erase();
        let root = Obj::ctor(0, [values_arr, meta_arr], 0);
        let bytes = crate::region::compact_kept(
            root.borrow(),
            base,
            Vec::new(),
            &mut |f| f < imported,
            &mut |addr| pre_init_cells.contains(&addr),
        ).map_err(|e| format!("{e:?}"))?;

        Ok(KeptInitImage {
            bytes,
            kept_obj_consts: obj_ids.len(),
            kept_scalar_consts: scalar_consts.len(),
            deferred: deferred.to_vec(),
        })
    }

    /// Install constants from a mapped [`KeptRegion`] and execute its deferred initializers under the
    /// warm-start watch. Consumes `self.init_order` on success.
    ///
    /// On [`KeptInstallError::WarmFallback`], the watch trapped *before* executing the offending operation;
    /// the caller should discard this runtime (which drops and unmaps its `KeptRegion`) and rebuild cold.
    pub fn install_kept_initialized(&mut self, region: KeptRegion) -> Result<usize, KeptInstallError> {
        self.initialize_shared(|rt| rt.install_kept_initialized_inner(region))
    }

    fn install_kept_initialized_inner(&mut self, region: KeptRegion) -> Result<usize, KeptInstallError> {
        let imported = self.fns.imported_len();
        let root = region.root.root();
        if root.is_scalar() || root.obj_tag() != 0 || root.num_objs() != 2 {
            return Err(KeptInstallError::Mismatch("kept root is not a 2-field ctor".into()));
        }
        let values = root.field(0).downcast::<Array<Any>>()
            .map_err(|e| KeptInstallError::Mismatch(format!("kept values array: {e}")))?;
        let meta_obj = root.field(1).downcast::<ByteArray>()
            .map_err(|e| KeptInstallError::Mismatch(format!("kept meta bytes: {e}")))?;
        let meta = meta_obj.as_slice();
        let mut cursor = 0usize;
        let read_u32 = |cur: &mut usize| -> Result<u32, KeptInstallError> {
            let end = cur.checked_add(4).ok_or_else(|| KeptInstallError::Mismatch("meta overflow".into()))?;
            let bytes = meta.get(*cur..end).ok_or_else(|| KeptInstallError::Mismatch("truncated meta".into()))?;
            *cur = end;
            Ok(u32::from_le_bytes(bytes.try_into().unwrap()))
        };
        let read_u64 = |cur: &mut usize| -> Result<u64, KeptInstallError> {
            let end = cur.checked_add(8).ok_or_else(|| KeptInstallError::Mismatch("meta overflow".into()))?;
            let bytes = meta.get(*cur..end).ok_or_else(|| KeptInstallError::Mismatch("truncated meta".into()))?;
            *cur = end;
            Ok(u64::from_le_bytes(bytes.try_into().unwrap()))
        };

        let n_objs = read_u32(&mut cursor)? as usize;
        if values.len() != n_objs {
            return Err(KeptInstallError::Mismatch(format!("values len {} != {n_objs}", values.len())));
        }
        let mut obj_entries: Vec<(u32, u64)> = Vec::with_capacity(n_objs);
        for i in 0..n_objs {
            let id = read_u32(&mut cursor)?;
            if (id as usize) >= imported {
                return Err(KeptInstallError::Mismatch(format!("object constant id {id} >= {imported}")));
            }
            let addr = values.get(i).ok_or_else(|| KeptInstallError::Mismatch("values index out of bounds".into()))?.addr() as u64;
            obj_entries.push((id, addr));
        }

        let n_scalars = read_u32(&mut cursor)? as usize;
        let mut scalar_entries: Vec<(u32, u64)> = Vec::with_capacity(n_scalars);
        for _ in 0..n_scalars {
            let id = read_u32(&mut cursor)?;
            let word = read_u64(&mut cursor)?;
            if (id as usize) >= imported {
                return Err(KeptInstallError::Mismatch(format!("scalar constant id {id} >= {imported}")));
            }
            scalar_entries.push((id, word));
        }

        let n_deferred = read_u32(&mut cursor)? as usize;
        let mut deferred: Vec<u32> = Vec::with_capacity(n_deferred);
        for _ in 0..n_deferred {
            let id = read_u32(&mut cursor)?;
            if (id as usize) >= imported {
                return Err(KeptInstallError::Mismatch(format!("deferred id {id} >= {imported}")));
            }
            deferred.push(id);
        }

        let n_startup = read_u32(&mut cursor)? as usize;
        let mut startup_order: Vec<u32> = Vec::with_capacity(n_startup);
        for _ in 0..n_startup {
            startup_order.push(read_u32(&mut cursor)?);
        }

        let n_externs = read_u32(&mut cursor)? as usize;
        let mut externs: Vec<u32> = Vec::with_capacity(n_externs);
        for _ in 0..n_externs {
            let id = read_u32(&mut cursor)?;
            if (id as usize) >= imported {
                return Err(KeptInstallError::Mismatch(format!("extern id {id} >= {imported}")));
            }
            externs.push(id);
        }

        if cursor != meta.len() {
            return Err(KeptInstallError::Mismatch("trailing bytes in kept metadata".into()));
        }
        if startup_order != self.init_order {
            return Err(KeptInstallError::Mismatch(format!(
                "init order mismatch ({} kept vs {} expected)",
                startup_order.len(),
                self.init_order.len()
            )));
        }

        // Everything validated before mutating `self`.
        for (id, addr) in obj_entries {
            self.entry[id as usize] = Entry::Const(addr);
        }
        for (id, word) in scalar_entries {
            self.entry[id as usize] = Entry::Const(word);
        }
        self.externs_reached.extend(externs);
        self.kept_region = Some(region);

        let watched = self.install_init_watch();
        self.absorbing = AbsorbMode::InitWarmDeferred(Box::new(InitWarmState {
            watched,
            fallback: None,
        }));

        let mut run_err: Option<String> = None;
        for &f in &deferred {
            let res = self.initialize_shared(|rt| rt.run_init(f));
            match res {
                Ok(Ok(())) => {}
                Ok(Err(e)) => {
                    run_err = Some(format!("{}: {}", self.name_of(f), Self::io_error_text(e.borrow())));
                    break;
                }
                Err(super::Trap(t)) => {
                    self.trapped_frames.clear();
                    run_err = Some(format!("{}: {t}", self.name_of(f)));
                    break;
                }
            }
        }

        let AbsorbMode::InitWarmDeferred(warm) = std::mem::replace(&mut self.absorbing, AbsorbMode::Off) else {
            unreachable!("init warm mode lost");
        };
        self.restore_init_watch(warm.watched);

        if let Some(reason) = warm.fallback.or(run_err) {
            return Err(KeptInstallError::WarmFallback(reason));
        }

        self.init_order.clear();
        self.initialized_startup.extend(startup_order);
        Ok(deferred.len())
    }

    /// Deep structural parity check between two runtimes initialized over the same imports (e.g. a warm
    /// kept-initializer runtime vs. a cold `LEAP_NO_KEPT_INITS=1` reference). Verifies every initialized
    /// `Entry::Const`, every reachable `IO.Ref` cell, the host's clean state, and the tracked `Rt` tables
    /// (`fns`, `by_name`, `uninit`, `init_order`, `externs_reached`, `io`, `tasks`). Constants named in
    /// `non_deterministic_scalars` (e.g. `IO.stdGenRef`, which draws fresh random bytes on every start)
    /// are verified to have identical object/Ref shape without requiring equal scalar payloads.
    /// Returns `(checked_consts, checked_refs)`.
    #[cfg(any(test, feature = "test-support"))]
    pub fn structural_parity_against(
        &self,
        other: &Self,
        non_deterministic_scalars: &[&str],
    ) -> Result<(usize, usize), String> {
        let imported = self.fns.imported_len();
        if imported != other.fns.imported_len() {
            return Err(format!("imported_len differs: {} vs {}", imported, other.fns.imported_len()));
        }
        if self.fns.len() != other.fns.len() {
            return Err(format!("fns.len differs: {} vs {}", self.fns.len(), other.fns.len()));
        }
        if self.by_name.len() != other.by_name.len() {
            return Err(format!("by_name.len differs: {} vs {}", self.by_name.len(), other.by_name.len()));
        }
        if self.init_order.is_empty() != other.init_order.is_empty() {
            return Err(format!(
                "init_order.is_empty differs: {} vs {}",
                self.init_order.is_empty(),
                other.init_order.is_empty(),
            ));
        }
        if self.uninitialized.len() != other.uninitialized.len() {
            return Err(format!("uninitialized.len differs: {} vs {}", self.uninitialized.len(), other.uninitialized.len()));
        }
        let mut ext_a: Vec<u32> = self.externs_reached.iter().copied().filter(|&id| (id as usize) < imported).collect();
        let mut ext_b: Vec<u32> = other.externs_reached.iter().copied().filter(|&id| (id as usize) < imported).collect();
        ext_a.sort_unstable();
        ext_b.sort_unstable();
        if ext_a != ext_b {
            return Err(format!("externs_reached differs: {} vs {}", ext_a.len(), ext_b.len()));
        }
        if !self.io.is_clean_for_kept() || !other.io.is_clean_for_kept() {
            return Err("io state not clean after startup".into());
        }
        if !self.host.is_clean_for_kept() || !other.host.is_clean_for_kept() {
            return Err("host state not clean after startup".into());
        }
        if self.tasks.has_pending() || other.tasks.has_pending() {
            return Err("tasks pending after startup".into());
        }

        let mut seen: FxHashSet<(usize, usize)> = FxHashSet::default();
        let mut checked_consts = 0usize;
        let mut checked_refs = 0usize;
        for id in 0..imported {
            let a = self.initialized_value(id, self.entry[id]);
            let b = other.initialized_value(id, other.entry[id]);
            match (a, b) {
                (None, None) => {}
                (Some((va, oa)), Some((vb, ob))) => {
                    checked_consts += 1;
                    let cname = self.name_of(id as u32);
                    let ignore_scalars = non_deterministic_scalars.iter().any(|&n| n == cname);
                    match (oa, ob) {
                        (None, None) => {
                            let wa = match va { InitializedValue::Persistent(w) | InitializedValue::Shared(w) => w };
                            let wb = match vb { InitializedValue::Persistent(w) | InitializedValue::Shared(w) => w };
                            if !ignore_scalars && wa != wb {
                                return Err(format!("scalar const {cname} differs: {wa:#x} vs {wb:#x}"));
                            }
                        }
                        (Some(oa), Some(ob)) => {
                            compare_graph(oa.borrow(), ob.borrow(), &mut seen, &mut checked_refs, ignore_scalars)
                                .map_err(|e| format!("const {cname}: {e}"))?;
                        }
                        (Some(_), None) | (None, Some(_)) => {
                            return Err(format!("const {cname} scalar/obj mismatch"));
                        }
                    }
                }
                (Some(_), None) | (None, Some(_)) => {
                    return Err(format!("const {} initialized in only one runtime", self.name_of(id as u32)));
                }
            }
        }
        Ok((checked_consts, checked_refs))
    }
}

#[cfg(any(test, feature = "test-support"))]
fn compare_graph(
    a: Ref<'_>,
    b: Ref<'_>,
    seen: &mut FxHashSet<(usize, usize)>,
    checked_refs: &mut usize,
    ignore_scalars: bool,
) -> Result<(), String> {
    if a.is_scalar() || b.is_scalar() {
        if a.is_scalar() != b.is_scalar() {
            return Err(format!("scalar/obj mismatch: {:#x} vs {:#x}", a.addr(), b.addr()));
        }
        return if ignore_scalars || a.same(b) {
            Ok(())
        } else {
            Err(format!("scalar mismatch: {:#x} vs {:#x}", a.addr(), b.addr()))
        };
    }
    if a.addr() == b.addr() || !seen.insert((a.addr(), b.addr())) {
        return Ok(());
    }
    let (ka, kb) = (a.object_kind(), b.object_kind());
    if ka != kb {
        return Err(format!("kind mismatch: {ka:?} vs {kb:?}"));
    }
    match ka {
        ObjKind::Ctor(tag) => {
            if a.num_objs() != b.num_objs() {
                return Err(format!("ctor tag {tag} num_objs {} vs {}", a.num_objs(), b.num_objs()));
            }
            if a.scalars().len() != b.scalars().len() || (!ignore_scalars && a.scalars() != b.scalars()) {
                return Err(format!("ctor tag {tag} scalar bytes differ"));
            }
            for (ca, cb) in a.children().zip(b.children()) {
                compare_graph(ca, cb, seen, checked_refs, ignore_scalars)?;
            }
            Ok(())
        }
        ObjKind::Array => {
            if a.array_size() != b.array_size() {
                return Err(format!("array len {} vs {}", a.array_size(), b.array_size()));
            }
            for (ca, cb) in a.children().zip(b.children()) {
                compare_graph(ca, cb, seen, checked_refs, ignore_scalars)?;
            }
            Ok(())
        }
        ObjKind::ScalarArray => {
            let (ea, ba) = a.scalar_array();
            let (eb, bb) = b.scalar_array();
            if ea != eb || ba.len() != bb.len() || (!ignore_scalars && ba != bb) {
                return Err("scalar array bytes differ".into());
            }
            Ok(())
        }
        ObjKind::String => {
            if !ignore_scalars && a.bytes() != b.bytes() {
                return Err(format!("string mismatch: {:?} vs {:?}", a.str(), b.str()));
            }
            Ok(())
        }
        ObjKind::BigNum => {
            if !ignore_scalars && a.big_number() != b.big_number() {
                return Err("bignum mismatch".into());
            }
            Ok(())
        }
        ObjKind::Scalar | ObjKind::StructArray => Err(format!("unexpected {ka:?} in kept startup graph")),
        ObjKind::Closure => {
            let (ia, ib) = (a.closure_info(), b.closure_info());
            if ia != ib {
                return Err(format!("closure info mismatch: {ia:?} vs {ib:?}"));
            }
            for (ca, cb) in a.children().zip(b.children()) {
                compare_graph(ca, cb, seen, checked_refs, ignore_scalars)?;
            }
            Ok(())
        }
        ObjKind::Ref => {
            *checked_refs += 1;
            let va = a.read_ref_cell(false);
            let vb = b.read_ref_cell(false);
            compare_graph(va.borrow(), vb.borrow(), seen, checked_refs, ignore_scalars)
        }
        ObjKind::Thunk => {
            match (a.thunk_value_owned(), b.thunk_value_owned()) {
                (Some(va), Some(vb)) => compare_graph(va.borrow(), vb.borrow(), seen, checked_refs, ignore_scalars),
                (None, None) => Ok(()),
                _ => Err("thunk forced state mismatch".into()),
            }
        }
        ObjKind::Task => {
            match (a.task_result(), b.task_result()) {
                (Some(va), Some(vb)) => compare_graph(va, vb, seen, checked_refs, ignore_scalars),
                (None, None) => Ok(()),
                _ => Err("task completion state mismatch".into()),
            }
        }
        ObjKind::External | ObjKind::Promise => Err(format!("unexpected {ka:?} in kept startup graph")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::externs::InitEffect;
    use crate::interp::{Host, Kind, Own, R, Rt};
    use crate::ir::{Arg, Block, Code, CtorInfo, DeclHead, Expr, Instr, Lit, Param, Term, Ty};
    use crate::obj::{Obj, Ref};
    use crate::prims::sys::io_ok;
    use crate::prog::flatten;
    use crate::views::Name;
    use std::sync::atomic::{AtomicU64, Ordering};

    struct TestHost {
        obs_val: u64,
        act_calls: u64,
        warm_mode: u64,
    }
    impl Default for TestHost {
        fn default() -> Self {
            Self { obs_val: 100, act_calls: 0, warm_mode: 0 }
        }
    }
    impl Host for TestHost {
        fn can_hold_local_handles(&self) -> bool { false }
        fn is_clean_for_kept(&self) -> bool { true }
        fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> { unreachable!() }
        fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> { unreachable!() }
        fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { unreachable!() }
    }

    fn declare_prim(rt: &mut Rt<TestHost>, name: &str, params: Vec<Param>, ret: Ty) -> u32 {
        let id = rt.fun_id_of(Obj::<Name>::of_str(name).borrow());
        let n = rt.fns[id as usize].name();
        rt.fns[id as usize].head = Some(DeclHead::new(n, params, ret, Some(vec![name.into()])).into());
        id
    }

    fn declare_ir(rt: &mut Rt<TestHost>, name: &str, params: Vec<Param>, ret: Ty, body: Block, nvars: u32) -> u32 {
        let id = rt.fun_id_of(Obj::<Name>::of_str(name).borrow());
        let n = rt.fns[id as usize].name();
        let pvars: Vec<u32> = params.iter().map(|p| p.x).collect();
        rt.fns[id as usize].head = Some(DeclHead::new(n, params, ret, None).into());
        rt.fns[id as usize].kind = Kind::Ir;
        let code = Code { params: pvars, nvars, jps: vec![], body };
        let prog = Box::leak(Box::new(flatten(id, code, &|g| rt.builtin(g))));
        rt.fns[id as usize].code = Some(prog);
        id
    }

    fn declare_init(rt: &mut Rt<TestHost>, decl_name: &str, ret: Ty, init_fn: u32) -> u32 {
        let decl = rt.fun_id_of(Obj::<Name>::of_str(decl_name).borrow());
        let n = rt.fns[decl as usize].name();
        rt.fns[decl as usize].head = Some(DeclHead::new(n, vec![], ret, Some(vec![decl_name.into()])).into());
        rt.inits.insert(decl, init_fn);
        rt.init_order.push(decl);
        decl
    }

    fn p_obj(x: u32, borrow: bool) -> Param { Param { x, borrow, ty: Ty::Object } }
    fn p_erased(x: u32) -> Param { Param { x, borrow: false, ty: Ty::Erased } }

    fn obs_prim(rt: &mut Rt<TestHost>, _a: &[u64]) -> R<u64> {
        let v = rt.host.obs_val;
        Ok(io_ok(Obj::string(&format!("obs-{v}"))).into_raw() as u64)
    }

    fn act_prim(rt: &mut Rt<TestHost>, _a: &[u64]) -> R<u64> {
        rt.host.act_calls += 1;
        Ok(io_ok(Obj::scalar(0)).into_raw() as u64)
    }

    fn mode_obs_prim(rt: &mut Rt<TestHost>, _a: &[u64]) -> R<u64> {
        let m = rt.host.warm_mode;
        Ok(io_ok(Obj::scalar(m as usize)).into_raw() as u64)
    }

    fn mk_str_prim(_rt: &mut Rt<TestHost>, _a: &[u64]) -> R<u64> {
        Ok(Obj::string("pure-str").into_raw() as u64)
    }

    fn map_bytes(bytes: &[u8]) -> KeptRegion {
        static NEXT_ID: AtomicU64 = AtomicU64::new(0);
        let dir = std::env::temp_dir().join(format!(
            "leap-kept-init-test-{}-{}",
            std::process::id(),
            NEXT_ID.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("kept.bin");
        std::fs::write(&path, bytes).unwrap();
        let file = std::fs::File::open(&path).unwrap();
        let region = crate::region::map_kept(&file).unwrap().expect("map kept image");
        let _ = std::fs::remove_dir_all(&dir);
        region
    }

    fn build_standard_rt(obs_val: u64) -> (Rt<TestHost>, [u32; 6]) {
        let mut rt = Rt::new(TestHost { obs_val, act_calls: 0, warm_mode: 0 });
        let ref_mk = crate::prims::sys::ref_mk::<TestHost>();
        let ref_swap = crate::prims::sys::ref_swap::<TestHost>();
        let ref_get = crate::prims::sys::ref_get::<TestHost>();
        rt.prim_with_effect("ST.Prim.mkRef", ref_mk.imp, Own::Typed(ref_mk.sig), InitEffect::Pure);
        rt.prim_with_effect("ST.Prim.Ref.swap", ref_swap.imp, Own::Typed(ref_swap.sig), InitEffect::Cell);
        rt.prim_with_effect("ST.Prim.Ref.get", ref_get.imp, Own::Typed(ref_get.sig), InitEffect::Cell);
        rt.prim_with_effect("Test.pureStr", mk_str_prim, Own::Decl, InitEffect::Pure);
        rt.prim_with_effect("Test.obs", obs_prim, Own::Decl, InitEffect::Observe);

        let f_ref_mk = declare_prim(&mut rt, "ST.Prim.mkRef", vec![p_erased(0), p_erased(1), p_obj(2, false), p_erased(3)], Ty::Object);
        let f_ref_swap = declare_prim(&mut rt, "ST.Prim.Ref.swap", vec![p_erased(0), p_erased(1), p_obj(2, true), p_obj(3, false), p_erased(4)], Ty::Object);
        let _f_ref_get = declare_prim(&mut rt, "ST.Prim.Ref.get", vec![p_erased(0), p_erased(1), p_obj(2, true), p_erased(3)], Ty::Object);
        let f_pure_str = declare_prim(&mut rt, "Test.pureStr", vec![], Ty::Object);
        let f_obs = declare_prim(&mut rt, "Test.obs", vec![p_erased(0)], Ty::Object);

        let lazy_pure = declare_ir(&mut rt, "Test.lazyPure", vec![], Ty::Object, Block {
            instrs: vec![Instr::VDecl(0, Ty::Object, Expr::Fap(f_pure_str, vec![]))],
            term: Box::new(Term::Ret(Arg::Var(0))),
        }, 1);

        let init_cell = declare_ir(&mut rt, "Test.initCellConst", vec![p_erased(0)], Ty::Object, Block {
            instrs: vec![
                Instr::VDecl(1, Ty::Object, Expr::Fap(lazy_pure, vec![])),
                Instr::VDecl(2, Ty::Object, Expr::Fap(f_ref_mk, vec![Arg::Erased, Arg::Erased, Arg::Var(1), Arg::Var(0)])),
                Instr::VDecl(3, Ty::Object, Expr::Ctor(CtorInfo { cidx: 0, size: 1, usize: 0, ssize: 0 }, vec![Arg::Var(2)])),
            ],
            term: Box::new(Term::Ret(Arg::Var(3))),
        }, 4);
        let cell_const = declare_init(&mut rt, "Test.cellConst", Ty::Object, init_cell);

        let init_cell_mut = declare_ir(&mut rt, "Test.initCellMut", vec![p_erased(0)], Ty::Object, Block {
            instrs: vec![
                Instr::VDecl(1, Ty::Object, Expr::Fap(cell_const, vec![])),
                Instr::VDecl(2, Ty::Object, Expr::Fap(f_pure_str, vec![])),
                Instr::VDecl(3, Ty::Object, Expr::Fap(f_ref_swap, vec![Arg::Erased, Arg::Erased, Arg::Var(1), Arg::Var(2), Arg::Var(0)])),
                Instr::Dec(3, 1, true),
                Instr::VDecl(4, Ty::Object, Expr::Lit(Lit::number(0))),
                Instr::VDecl(5, Ty::Object, Expr::Ctor(CtorInfo { cidx: 0, size: 1, usize: 0, ssize: 0 }, vec![Arg::Var(4)])),
            ],
            term: Box::new(Term::Ret(Arg::Var(5))),
        }, 6);
        rt.init_order.push(init_cell_mut);

        let init_scalar = declare_ir(&mut rt, "Test.initScalar", vec![p_erased(0)], Ty::Object, Block {
            instrs: vec![
                Instr::VDecl(1, Ty::U64, Expr::Lit(Lit::number(42))),
                Instr::VDecl(2, Ty::Object, Expr::Box(Ty::U64, 1)),
                Instr::VDecl(3, Ty::Object, Expr::Ctor(CtorInfo { cidx: 0, size: 1, usize: 0, ssize: 0 }, vec![Arg::Var(2)])),
            ],
            term: Box::new(Term::Ret(Arg::Var(3))),
        }, 4);
        let scalar_const = declare_init(&mut rt, "Test.scalarConst", Ty::U64, init_scalar);

        let init_obs = declare_ir(&mut rt, "Test.initObs", vec![p_erased(0)], Ty::Object, Block {
            instrs: vec![Instr::VDecl(1, Ty::Object, Expr::Fap(f_obs, vec![Arg::Var(0)]))],
            term: Box::new(Term::Ret(Arg::Var(1))),
        }, 2);
        let obs_const = declare_init(&mut rt, "Test.obsConst", Ty::Object, init_obs);

        let lazy_from_obs = declare_ir(&mut rt, "Test.lazyFromObs", vec![], Ty::Object, Block {
            instrs: vec![Instr::VDecl(0, Ty::Object, Expr::Fap(obs_const, vec![]))],
            term: Box::new(Term::Ret(Arg::Var(0))),
        }, 1);

        let init_reader = declare_ir(&mut rt, "Test.initReader", vec![p_erased(0)], Ty::Object, Block {
            instrs: vec![
                Instr::VDecl(1, Ty::Object, Expr::Fap(lazy_from_obs, vec![])),
                Instr::VDecl(2, Ty::Object, Expr::Ctor(CtorInfo { cidx: 0, size: 1, usize: 0, ssize: 0 }, vec![Arg::Var(1)])),
            ],
            term: Box::new(Term::Ret(Arg::Var(2))),
        }, 3);
        let reader_const = declare_init(&mut rt, "Test.readerConst", Ty::Object, init_reader);

        rt.finish_imports();
        rt.by_name.clear();
        (rt, [cell_const, scalar_const, obs_const, reader_const, lazy_pure, lazy_from_obs])
    }

    #[test]
    fn kept_inits_record_taint_defer_and_replay_with_changed_observation() {
        let (mut cold, [_cell_c, scalar_c, obs_c, reader_c, _lazy_pure, lazy_from_obs]) = build_standard_rt(111);
        let beats_before = crate::obj::heartbeats();
        let rec = cold.run_inits_recording(0x5a72_0000_0000);
        assert_eq!(crate::obj::heartbeats(), beats_before, "recording must not leak heartbeats");
        assert!(rec.failed.is_empty(), "unexpected init failures: {:?}", rec.failed);
        let img = rec.image.unwrap_or_else(|| panic!("expected kept image, aborted: {:?}", rec.abort_reason));
        assert_eq!(img.deferred, vec![obs_c, reader_c], "obs and its reader must be deferred in source order");
        assert_eq!(img.kept_obj_consts, 2, "only cellConst and lazyPure should be kept in image (not obs/reader/lazyFromObs)");
        assert_eq!(img.kept_scalar_consts, 1, "scalarConst should be kept as scalar");
        assert!(cold.constant(lazy_from_obs).is_ok());

        // Cold runtime has all values including tainted ones.
        assert_eq!(cold.constant(scalar_c).unwrap(), 42);
        let cold_obs = cold.call_objs(obs_c, vec![]).unwrap();
        assert_eq!(cold_obs.borrow().str(), "obs-111");
        let cold_reader = cold.call_objs(reader_c, vec![]).unwrap();
        assert_eq!(cold_reader.borrow().str(), "obs-111");

        // Warm runtime with a DIFFERENT observed value (222) gets fresh deferred values while keeping pure/cell ones.
        let (mut warm, [w_cell, w_scalar, w_obs, w_reader, w_lazy_pure, w_lazy_obs]) = build_standard_rt(222);
        let region = map_bytes(&img.bytes);
        let beats_before = crate::obj::heartbeats();
        let n_deferred = warm.install_kept_initialized(region).expect("warm install");
        assert_eq!(crate::obj::heartbeats(), beats_before, "warm install must not leak heartbeats");
        assert_eq!(n_deferred, 2);
        assert_eq!(warm.initialized_startup, cold.initialized_startup);
        assert_eq!(warm.constant(w_scalar).unwrap(), 42);
        assert!(warm.has_value(w_lazy_pure), "pure lazy constant forced by kept init stays kept");
        assert_eq!(warm.call_objs(w_obs, vec![]).unwrap().borrow().str(), "obs-222");
        assert_eq!(warm.call_objs(w_reader, vec![]).unwrap().borrow().str(), "obs-222");
        assert_eq!(warm.call_objs(w_lazy_obs, vec![]).unwrap().borrow().str(), "obs-222");

        // Kept IO.Ref cell is writable on warm start (in mutable cells segment, not IMMUTABLE_RANGES).
        let cell_obj = warm.call_objs(w_cell, vec![]).unwrap();
        assert_eq!(cell_obj.borrow().read_ref_cell(false).borrow().str(), "pure-str");
        let old = cell_obj.borrow().swap_shared_ref(Obj::string("updated-warm"));
        assert_eq!(old.borrow().str(), "pure-str");
        assert_eq!(cell_obj.borrow().read_ref_cell(false).borrow().str(), "updated-warm");
        drop(cell_obj.borrow().swap_shared_ref(Obj::scalar(0)));
        drop((old, cell_obj));
    }

    #[test]
    fn kept_inits_fail_closed_on_act_and_on_observe_plus_older_cell() {
        // Case 1: Act primitive aborts recording and runs every initializer once.
        let mut rt = Rt::new(TestHost::default());
        rt.prim_with_effect("Test.act", act_prim, Own::Decl, InitEffect::Act);
        let f_act = declare_prim(&mut rt, "Test.act", vec![p_erased(0)], Ty::Object);
        let init_a = declare_ir(&mut rt, "Test.initAct", vec![p_erased(0)], Ty::Object, Block {
            instrs: vec![Instr::VDecl(1, Ty::Object, Expr::Fap(f_act, vec![Arg::Var(0)]))],
            term: Box::new(Term::Ret(Arg::Var(1))),
        }, 2);
        let _d = declare_init(&mut rt, "Test.actConst", Ty::Object, init_a);
        rt.finish_imports();
        rt.by_name.clear();
        let rec = rt.run_inits_recording(0x5a73_0000_0000);
        assert!(rec.failed.is_empty());
        assert!(rec.image.is_none(), "Act initializer must fail closed");
        assert_eq!(rt.host.act_calls, 1, "Act initializer must run exactly once on cold start");

        // Case 2: Observe + touching older IO.Ref cell fails closed (commutation violation).
        let mut rt = Rt::new(TestHost::default());
        let ref_mk = crate::prims::sys::ref_mk::<TestHost>();
        let ref_get = crate::prims::sys::ref_get::<TestHost>();
        rt.prim_with_effect("ST.Prim.mkRef", ref_mk.imp, Own::Typed(ref_mk.sig), InitEffect::Pure);
        rt.prim_with_effect("ST.Prim.Ref.get", ref_get.imp, Own::Typed(ref_get.sig), InitEffect::Cell);
        rt.prim_with_effect("Test.obs", obs_prim, Own::Decl, InitEffect::Observe);
        let f_mk = declare_prim(&mut rt, "ST.Prim.mkRef", vec![p_erased(0), p_erased(1), p_obj(2, false), p_erased(3)], Ty::Object);
        let f_get = declare_prim(&mut rt, "ST.Prim.Ref.get", vec![p_erased(0), p_erased(1), p_obj(2, true), p_erased(3)], Ty::Object);
        let f_obs = declare_prim(&mut rt, "Test.obs", vec![p_erased(0)], Ty::Object);

        let init_c = declare_ir(&mut rt, "Test.initC", vec![p_erased(0)], Ty::Object, Block {
            instrs: vec![
                Instr::VDecl(1, Ty::Object, Expr::Lit(Lit::number(7))),
                Instr::VDecl(2, Ty::Object, Expr::Fap(f_mk, vec![Arg::Erased, Arg::Erased, Arg::Var(1), Arg::Var(0)])),
                Instr::VDecl(3, Ty::Object, Expr::Ctor(CtorInfo { cidx: 0, size: 1, usize: 0, ssize: 0 }, vec![Arg::Var(2)])),
            ],
            term: Box::new(Term::Ret(Arg::Var(3))),
        }, 4);
        let cell_c = declare_init(&mut rt, "Test.cellC", Ty::Object, init_c);
        let init_bad = declare_ir(&mut rt, "Test.initObsCell", vec![p_erased(0)], Ty::Object, Block {
            instrs: vec![
                Instr::VDecl(1, Ty::Object, Expr::Fap(f_obs, vec![Arg::Var(0)])),
                Instr::Dec(1, 1, true),
                Instr::VDecl(2, Ty::Object, Expr::Fap(cell_c, vec![])),
                Instr::VDecl(3, Ty::Object, Expr::Fap(f_get, vec![Arg::Erased, Arg::Erased, Arg::Var(2), Arg::Var(0)])),
                Instr::VDecl(4, Ty::Object, Expr::Ctor(CtorInfo { cidx: 0, size: 1, usize: 0, ssize: 0 }, vec![Arg::Var(3)])),
            ],
            term: Box::new(Term::Ret(Arg::Var(4))),
        }, 6);
        let _bad = declare_init(&mut rt, "Test.badConst", Ty::Object, init_bad);
        rt.finish_imports();
        rt.by_name.clear();
        let rec = rt.run_inits_recording(0x5a74_0000_0000);
        assert!(rec.failed.is_empty());
        assert!(rec.image.is_none(), "Observe + older-cell read must fail closed");
    }

    #[test]
    fn warm_deferred_traps_before_mutating_older_cell_or_acting() {
        let make_rt = |warm_mode: u64| {
            let mut rt = Rt::new(TestHost { obs_val: 0, act_calls: 0, warm_mode });
            let ref_mk = crate::prims::sys::ref_mk::<TestHost>();
            let ref_swap = crate::prims::sys::ref_swap::<TestHost>();
            rt.prim_with_effect("ST.Prim.mkRef", ref_mk.imp, Own::Typed(ref_mk.sig), InitEffect::Pure);
            rt.prim_with_effect("ST.Prim.Ref.swap", ref_swap.imp, Own::Typed(ref_swap.sig), InitEffect::Cell);
            rt.prim_with_effect("Test.modeObs", mode_obs_prim, Own::Decl, InitEffect::Observe);
            rt.prim_with_effect("Test.act", act_prim, Own::Decl, InitEffect::Act);

            let f_mk = declare_prim(&mut rt, "ST.Prim.mkRef", vec![p_erased(0), p_erased(1), p_obj(2, false), p_erased(3)], Ty::Object);
            let f_swap = declare_prim(&mut rt, "ST.Prim.Ref.swap", vec![p_erased(0), p_erased(1), p_obj(2, true), p_obj(3, false), p_erased(4)], Ty::Object);
            let f_mode = declare_prim(&mut rt, "Test.modeObs", vec![p_erased(0)], Ty::Object);
            let f_act = declare_prim(&mut rt, "Test.act", vec![p_erased(0)], Ty::Object);

            let init_cell = declare_ir(&mut rt, "Test.initCell", vec![p_erased(0)], Ty::Object, Block {
                instrs: vec![
                    Instr::VDecl(1, Ty::Object, Expr::Lit(Lit::number(7))),
                    Instr::VDecl(2, Ty::Object, Expr::Fap(f_mk, vec![Arg::Erased, Arg::Erased, Arg::Var(1), Arg::Var(0)])),
                    Instr::VDecl(3, Ty::Object, Expr::Ctor(CtorInfo { cidx: 0, size: 1, usize: 0, ssize: 0 }, vec![Arg::Var(2)])),
                ],
                term: Box::new(Term::Ret(Arg::Var(3))),
            }, 4);
            let cell_c = declare_init(&mut rt, "Test.cell", Ty::Object, init_cell);

            let init_gated = declare_ir(&mut rt, "Test.initGated", vec![p_erased(0)], Ty::Object, Block {
                instrs: vec![
                    Instr::VDecl(1, Ty::Object, Expr::Fap(f_mode, vec![Arg::Var(0)])),
                    Instr::VDecl(2, Ty::Object, Expr::Proj(0, 1)),
                    Instr::Dec(1, 1, true),
                ],
                term: Box::new(Term::Case(Obj::<Name>::anonymous_impl(), 2, Ty::Object, vec![
                    (Some(0), None, Block {
                        instrs: vec![
                            Instr::VDecl(3, Ty::Object, Expr::Lit(Lit::number(0))),
                            Instr::VDecl(4, Ty::Object, Expr::Ctor(CtorInfo { cidx: 0, size: 1, usize: 0, ssize: 0 }, vec![Arg::Var(3)])),
                        ],
                        term: Box::new(Term::Ret(Arg::Var(4))),
                    }),
                    (Some(1), None, Block {
                        instrs: vec![
                            Instr::VDecl(5, Ty::Object, Expr::Fap(cell_c, vec![])),
                            Instr::VDecl(6, Ty::Object, Expr::Lit(Lit::number(99))),
                            Instr::VDecl(7, Ty::Object, Expr::Fap(f_swap, vec![Arg::Erased, Arg::Erased, Arg::Var(5), Arg::Var(6), Arg::Var(0)])),
                            Instr::Dec(7, 1, true),
                            Instr::VDecl(8, Ty::Object, Expr::Lit(Lit::number(1))),
                            Instr::VDecl(9, Ty::Object, Expr::Ctor(CtorInfo { cidx: 0, size: 1, usize: 0, ssize: 0 }, vec![Arg::Var(8)])),
                        ],
                        term: Box::new(Term::Ret(Arg::Var(9))),
                    }),
                    (None, None, Block {
                        instrs: vec![
                            Instr::VDecl(9, Ty::Object, Expr::Fap(f_act, vec![Arg::Var(0)])),
                        ],
                        term: Box::new(Term::Ret(Arg::Var(9))),
                    }),
                ])),
            }, 10);
            let _gated = declare_init(&mut rt, "Test.gated", Ty::Object, init_gated);
            rt.finish_imports();
            rt.by_name.clear();
            (rt, cell_c)
        };

        // Cold record in mode 0 succeeds and defers `Test.gated`.
        let (mut cold, _) = make_rt(0);
        let rec = cold.run_inits_recording(0x5a75_0000_0000);
        assert!(rec.failed.is_empty());
        let img = rec.image.unwrap_or_else(|| panic!("expected image, got {:?}", rec.abort_reason));
        assert_eq!(img.deferred.len(), 1);

        // Warm mode 1: tries to swap older cell -> WarmFallback BEFORE mutation!
        let (mut warm1, cell1) = make_rt(1);
        let err1 = warm1.install_kept_initialized(map_bytes(&img.bytes)).unwrap_err();
        assert!(matches!(err1, KeptInstallError::WarmFallback(_)), "expected WarmFallback, got {err1:?}");
        let cell_val = warm1.call_objs(cell1, vec![]).unwrap().borrow().read_ref_cell(false);
        assert_eq!(cell_val.borrow().unbox(), 7, "older cell must NOT be mutated before WarmFallback");
        drop(cell_val);
        drop(warm1);

        // Warm mode 2: tries to call Act prim -> WarmFallback BEFORE execution!
        let (mut warm2, _) = make_rt(2);
        let err2 = warm2.install_kept_initialized(map_bytes(&img.bytes)).unwrap_err();
        assert!(matches!(err2, KeptInstallError::WarmFallback(_)), "expected WarmFallback, got {err2:?}");
        assert_eq!(warm2.host.act_calls, 0, "Act primitive must NOT execute on WarmFallback");
        drop(warm2);
    }
}
