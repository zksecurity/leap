//! The native registrations a layer's environment contains, in application order. Selecting a saved Lean environment
//! changes the visible layers, and the engine replays their registrations from the enclosing overlay's base.
use super::Meta;
use crate::info::{DefaultInstanceView, InstanceScope, InstanceScopeAction, InstanceViewChange, Red, UnificationHintView};
use crate::name::Name;
use crate::record::{MODULE_LAYER, Record, RecordLayer, RecordLayerMask};
use smallvec::SmallVec;
use std::rc::Rc;
use std::sync::Arc;

/// The records and scoped views applied by an open overlay (`Core::enter_entries`), retained so
/// `select_record_layers` can replay an outer journal change underneath active overlays.
#[derive(Clone)]
pub(crate) struct OverlayPayload {
    pub(crate) simp: Rc<[Record]>,
    pub(crate) defeq_tags: Rc<[(bool, Name)]>,
    pub(crate) simp_erased: Rc<[(Name, Name, bool)]>,
    pub(crate) other: Rc<[Record]>,
    pub(crate) instances: Option<Arc<InstanceViewChange>>,
    pub(crate) default_instances: Option<Arc<DefaultInstanceView>>,
    pub(crate) hints: Option<Arc<UnificationHintView>>,
    pub(crate) reducibility: Rc<[(Name, Red)]>,
}

/// Pre-overlay state captured when entering a full overlay, restored on `Core::exit_entries`.
#[derive(Clone)]
pub(crate) struct FullOverlaySaved {
    pub(crate) entries: Rc<super::localinst::EntriesSnapshot>,
    pub(crate) hints: Option<Arc<super::unification_hint::Overlay>>,
    pub(crate) overlay_red_changes: SmallVec<[(Name, Red); 4]>,
    pub(crate) overlay_red_hash: u64,
}

/// An open full or promoted overlay on `Meta`'s overlay stack (`payload` is `Some` whenever an enclosing
/// `EntryJournal` existed on entry so outer-journal replay can re-apply the overlay cleanly).
#[derive(Clone)]
pub(crate) struct OpenOverlay {
    pub(crate) saved: FullOverlaySaved,
    pub(crate) payload: Option<OverlayPayload>,
}

/// The engine's entries before the first record a Lean environment layer took at overlay depth `depth`, and every
/// change to them at that depth since, with its layer.
pub struct EntryJournal {
    depth: usize,
    base: Rc<super::localinst::EntriesSnapshot>,
    takes: im::Vector<(RecordLayer, Take)>,
    hidden: RecordLayerMask,
    /// Outer `xcache` stashed when a non-module Lean layer first alters instances, classes, reducibility or unification
    /// hints, restored if `select_record_layers` or `exit_entries` hides every such layer (e.g. `withoutModifyingEnv`).
    base_xcache: Option<super::xcache::XCache>,
    base_xcache_dirty: bool,
}

impl Clone for EntryJournal {
    fn clone(&self) -> Self {
        Self {
            depth: self.depth,
            base: self.base.clone(),
            takes: self.takes.clone(),
            hidden: self.hidden.clone(),
            base_xcache: None,
            // The outer answers stay with the original: the copy must not take its layers' answers for them.
            base_xcache_dirty: self.base_xcache_dirty || self.base_xcache.is_some(),
        }
    }
}

fn take_affects_synth(t: &Take) -> bool {
    matches!(t, Take::Entry(r) if affects_synth(r)) || matches!(t, Take::DefaultInstanceView(_))
}

/// Whether instance answers can depend on record `r`.
pub(crate) fn affects_synth(r: &Record) -> bool {
    matches!(r,
        Record::Instance { .. }
        | Record::DefaultInstance { .. }
        | Record::Class { .. }
        | Record::Reducibility { .. }
        | Record::UnificationHint { .. }
    )
}

/// A change to the engine's entries: a record (`add_held_entry`), a local simp record down to the scope at a depth
/// (`Core::add_local_simp_entry`), a simp set's local erasure of declarations in their directions (`Core::erase_simp`), the end of the
/// local simp entries from a depth on (`Core::leave_local_simp_scope`).
#[derive(Clone)]
pub enum Take {
    Entry(Record),
    DefaultInstanceView(Arc<DefaultInstanceView>),
    LocalSimp(Record, usize),
    EraseSimp { set: crate::name::Name, origins: std::rc::Rc<[(crate::name::Name, bool)]>, depth: usize },
    LeaveSimpScope(usize),
}

impl Meta {
    /// Apply an overlay's records and scoped views (`Core::enter_entries` and multi-depth journal replay),
    /// returning `info.instance_record_count()` right before `instances` is entered.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn apply_overlay_parts(
        &mut self,
        simp: &Rc<[Record]>,
        defeq_tags: &Rc<[(bool, Name)]>,
        simp_erased: &[(Name, Name, bool)],
        other: &[Record],
        instances: Option<&Arc<InstanceViewChange>>,
        default_instances: Option<&Arc<DefaultInstanceView>>,
        hints: Option<&UnificationHintView>,
        reducibility: &[(Name, Red)],
    ) -> usize {
        self.apply_entered_records(simp, defeq_tags, simp_erased, other);
        let inst_count_before_view = self.info.instance_record_count();
        if let Some(instances) = instances {
            self.enter_instance_view_change(instances.clone());
        }
        if let Some(default_instances) = default_instances {
            self.info.set_default_instance_view(default_instances.clone());
            self.entries_changed();
        }
        if let Some(hints) = hints {
            self.enter_hint_overlay(hints);
        }
        let actual_red: SmallVec<[(Name, Red); 4]> = reducibility.iter()
            .copied()
            .filter(|&(name, status)| self.info.red.get(&name).copied() != Some(status))
            .collect();
        if !actual_red.is_empty() {
            for &(name, status) in &actual_red {
                self.info.red.insert(name, status);
                self.info.red.add_extra(None, name, status);
            }
            self.push_overlay_reducibility(&actual_red);
            self.reducibility_overlay_changed();
        }
        inst_count_before_view
    }

    pub(crate) fn apply_overlay_payload(&mut self, payload: &OverlayPayload) -> usize {
        self.apply_overlay_parts(
            &payload.simp,
            &payload.defeq_tags,
            &payload.simp_erased,
            &payload.other,
            payload.instances.as_ref(),
            payload.default_instances.as_ref(),
            payload.hints.as_deref(),
            &payload.reducibility,
        )
    }

    /// Take records in `layer` from now on: the layer before and whether it had taken a record, for
    /// `leave_record_layer`.
    pub fn enter_record_layer(&mut self, layer: RecordLayer) -> (RecordLayer, bool) {
        (std::mem::replace(&mut self.record_layer, layer), std::mem::replace(&mut self.layer_used, false))
    }

    /// Go back to the layer `enter_record_layer` left: whether the layer it entered took a record.
    pub fn leave_record_layer(&mut self, outer: (RecordLayer, bool)) -> bool {
        self.record_layer = outer.0;
        std::mem::replace(&mut self.layer_used, outer.1)
    }

    /// The layer the native scope's local entries are taken in (`crate::elab::local_entries`): the current one, which
    /// has taken an entry once a Lean layer.
    pub fn local_entry_layer(&mut self) -> RecordLayer {
        if self.record_layer != MODULE_LAYER {
            self.layer_used = true;
        }
        self.record_layer
    }

    /// Take record `r` of layer `layer` in force.
    pub(crate) fn take_entry(&mut self, layer: RecordLayer, r: &Record) {
        self.take(layer, Take::Entry(r.clone()));
    }

    /// Keep the entries as they are now, before the first change of a Lean layer at the overlay depth, to go back to: whether a change
    /// of layer `layer` is journaled. A change that isn't a `Take` calls this too, before it is made: going back drops it.
    pub(crate) fn open_journal(&mut self, layer: RecordLayer) -> bool {
        if layer == MODULE_LAYER && self.entry_journals.is_empty() { return false; }
        self.promote_simp_only();
        let depth = self.overlay_entries.len();
        if self.entry_journals.last().is_none_or(|j| j.depth != depth) {
            let base = Rc::new(self.save_entries());
            self.entry_journals.push(EntryJournal {
                depth, base, takes: im::Vector::new(), hidden: RecordLayerMask::default(),
                base_xcache: None, base_xcache_dirty: false,
            });
        }
        true
    }

    /// Make change `t` of layer `layer` to the entries, journaled at the overlay depth once a Lean layer has made one
    /// there (or at any enclosing depth, so replaying an outer journal preserves inner takes): whether it changed them.
    pub(crate) fn take(&mut self, layer: RecordLayer, t: Take) -> bool {
        self.take_in_view(layer, t, true)
    }

    /// `take`, in force if `visible`: a closed overlay's change may be of a layer the selected environment doesn't see.
    /// The open overlay notes each change here, whoever makes it, as it goes back to its caller's entries at its end.
    pub(crate) fn take_in_view(&mut self, layer: RecordLayer, t: Take, visible: bool) -> bool {
        self.promote_simp_only();
        if let Some(changes) = self.overlay_entries.last_mut() {
            changes.push((layer, t.clone()));
        }
        let journaled = self.open_journal(layer);
        if layer != MODULE_LAYER && layer == self.record_layer {
            self.layer_used = true;
        }
        if visible && take_affects_synth(&t) && journaled {
            if layer == MODULE_LAYER {
                let journal = self.entry_journals.last_mut().expect("the overlay depth's journal");
                journal.base_xcache = None;
                journal.base_xcache_dirty = true;
            } else {
                let stash = {
                    let journal = self.entry_journals.last().expect("the overlay depth's journal");
                    journal.base_xcache.is_none() && !journal.base_xcache_dirty
                };
                if stash {
                    let layered = self.layer_xcache(&t);
                    let prev = std::mem::replace(&mut self.xcache, layered);
                    self.entry_journals.last_mut().expect("the overlay depth's journal").base_xcache = Some(prev);
                }
            }
        }
        let changed = visible && self.apply_take(&t);
        if journaled {
            let journal = self.entry_journals.last_mut().expect("the overlay depth's journal");
            if !visible { journal.hidden.set(layer, false); }
            journal.takes.push_back((layer, t));
        }
        changed
    }

    fn apply_take(&mut self, t: &Take) -> bool {
        match t {
            Take::Entry(r) => {
                self.apply_entry(r);
                true
            }
            Take::DefaultInstanceView(view) => {
                self.info.set_default_instance_view(view.clone());
                self.entries_changed();
                true
            }
            &Take::LocalSimp(ref r, depth) => {
                let modules = self.modules.as_ref().expect("local simp outside a module");
                let module = modules.current.expect("local simp outside a module");
                self.environment_generation += 1;
                self.simp_entries.clear();
                self.info.apply_record(&mut self.st.names, r, module, Some(depth), true);
                true
            }
            Take::EraseSimp { set, origins, depth } => {
                let (set, depth, origins) = (*set, *depth, origins.to_vec());
                let module = self.modules.as_ref().and_then(|modules| modules.current).unwrap_or(crate::info::ALWAYS);
                self.environment_generation += 1;
                self.simp_entries.clear();
                self.info.erase_simp(set, depth, module, origins);
                true
            }
            &Take::LeaveSimpScope(depth) => {
                self.environment_generation += 1;
                self.info.leave_local_simp_scope(depth);
                true
            }
        }
    }

    /// The answers in force once a Lean layer's first change `t` to instances, reducibility or unification hints
    /// applies over the outer ones: a status change of a constant leaves in force the answers found before the constant
    /// existed, as Lean's declaration change log does (`checkDeclChangeLog`); other changes start the layer afresh.
    fn layer_xcache(&self, t: &Take) -> super::xcache::XCache {
        match t {
            Take::Entry(Record::Reducibility { name, .. }) => {
                let cut = self.earliest_const_index(*name);
                let mut kept = self.xcache.clone();
                kept.keep_older_than(cut);
                kept
            }
            Take::Entry(Record::UnificationHint { .. }) => {
                let mut kept = self.xcache.clone();
                kept.drop_consulted_hints();
                kept
            }
            Take::Entry(Record::Instance { .. }) => self.xcache.clone(),
            _ => self.xcache.environment(),
        }
    }

    /// End the innermost overlay's journal and return the view for its records that go to the parent.
    pub(crate) fn close_entry_journal(&mut self, depth: usize) -> (RecordLayerMask, Option<super::xcache::XCache>) {
        if self.entry_journals.last().is_some_and(|j| j.depth > depth) {
            let j = self.entry_journals.pop().expect("an overlay journal");
            return (j.hidden, j.base_xcache);
        }
        (RecordLayerMask::default(), None)
    }

    /// Whether `select_record_layers` would replay any entry journal from its base snapshot.
    pub fn would_select_record_layers(&self, visibility: &dyn Fn(RecordLayer) -> Option<bool>) -> bool {
        self.earliest_changed_record_layer_depth(visibility).is_some()
    }

    /// Overlay depth of the earliest `EntryJournal` whose layer visibility changes under `visibility`.
    pub fn earliest_changed_record_layer_depth(&self, visibility: &dyn Fn(RecordLayer) -> Option<bool>) -> Option<usize> {
        self.entry_journals.iter().find_map(|j| {
            j.takes.iter().any(|&(l, _)| {
                visibility(l).is_some_and(|selected| j.hidden.sees(l) != selected)
            }).then_some(j.depth)
        })
    }

    /// Whether overlay `overlay_idx + 1` overrides reducibility for `name`.
    fn overlay_overrides_red(&self, overlay_idx: usize, name: Name) -> bool {
        if overlay_idx == 0 && self.simp_only_overlay.is_some() {
            return self.overlay_red_changes.iter().any(|(rn, _)| *rn == name);
        }
        let open = &self.open_overlays[overlay_idx];
        if open.payload.as_ref().is_some_and(|p| p.reducibility.iter().any(|(rn, _)| *rn == name)) {
            return true;
        }
        let before = open.saved.overlay_red_changes.len();
        let after = if overlay_idx + 1 < self.open_overlays.len() {
            &self.open_overlays[overlay_idx + 1].saved.overlay_red_changes
        } else {
            &self.overlay_red_changes
        };
        after.get(before..).is_some_and(|s| s.iter().any(|(rn, _)| *rn == name))
    }

    /// If any active overlay above `from_depth` overrides reducibility for `name`, run the exchange
    /// against the saved snapshot at `from_depth` instead of clobbering the shadowing overlay's live value.
    pub fn exchange_outer_aux_if_shadowed(
        &mut self,
        from_depth: usize,
        name: Name,
        exchange_red: &mut dyn FnMut(&mut crate::info::Reducibility),
    ) -> bool {
        let depth = self.overlay_entries.len();
        if !(from_depth..depth).any(|i| self.overlay_overrides_red(i, name)) {
            return false;
        }
        if from_depth == 0 && self.simp_only_overlay.is_some() {
            if let Some((ref mut saved_red, ..)) = self.simp_only_overlay.as_mut().unwrap().red {
                exchange_red(saved_red);
                return true;
            }
            return false;
        }
        exchange_red(&mut Rc::make_mut(&mut self.open_overlays[from_depth].saved.entries).info_mut().red);
        true
    }

    /// Patch an auxiliary registration change at `from_depth` directly into saved pre-overlay snapshots and
    /// journal bases up to `stop_depth`, without replaying overlays below `stop_depth` (preserving any
    /// unjournaled `MODULE_LAYER` takes there). Stops early for `Red(name)` at the first shadowing overlay;
    /// returns whether the patch reached `stop_depth` unshadowed.
    pub fn patch_outer_aux(
        &mut self,
        from_depth: usize,
        stop_depth: usize,
        skip_from_depth: bool,
        red_name: Option<Name>,
        patch_info: &mut dyn FnMut(&mut crate::info::Info),
        patch_red: &mut dyn FnMut(&mut crate::info::Reducibility),
    ) -> bool {
        for d in from_depth..stop_depth {
            if d == 0 && self.simp_only_overlay.is_some() {
                if !skip_from_depth && red_name.is_some()
                    && let Some((ref mut saved_red, ..)) = self.simp_only_overlay.as_mut().unwrap().red
                {
                    patch_red(saved_red);
                }
                if red_name.is_some_and(|n| self.overlay_overrides_red(0, n)) {
                    return false;
                }
            } else {
                if !(d == from_depth && skip_from_depth) {
                    patch_info(Rc::make_mut(&mut self.open_overlays[d].saved.entries).info_mut());
                }
                if red_name.is_some_and(|n| self.overlay_overrides_red(d, n)) {
                    return false;
                }
            }
            if let Some(j) = self.entry_journals.iter_mut().find(|j| j.depth == d + 1) {
                patch_info(Rc::make_mut(&mut j.base).info_mut());
            }
        }
        true
    }

    /// Restore the native registrations of the layers the selected environment sees.
    pub fn select_record_layers(&mut self, visibility: &dyn Fn(RecordLayer) -> Option<bool>) -> bool {
        self.select_record_layers_at(visibility, &mut |_, _| {}).0
    }

    /// Restore the native registrations of the layers the selected environment sees, replaying from the earliest
    /// affected `EntryJournal` through every open overlay above it and calling `reconcile_aux(&mut self.info, d)` at
    /// each outer depth `d < depth` before snapshotting that overlay's saved pre-overlay entries.
    /// Returns `(replayed, replayed_outer)`.
    pub fn select_record_layers_at(
        &mut self,
        visibility: &dyn Fn(RecordLayer) -> Option<bool>,
        reconcile_aux: &mut dyn FnMut(&mut crate::info::Info, usize),
    ) -> (bool, bool) {
        let depth = self.overlay_entries.len();
        let changed = |j: &EntryJournal| j.takes.iter().any(|&(l, _)| {
            visibility(l).is_some_and(|selected| j.hidden.sees(l) != selected)
        });
        let Some(earliest_journal_idx) = self.entry_journals.iter().position(changed) else {
            return (false, false);
        };
        let start_depth = self.entry_journals[earliest_journal_idx].depth;
        if start_depth == depth {
            return (self.select_innermost_record_layers(visibility), false);
        }
        // Replay from `start_depth < depth` up through every open overlay `(start_depth + 1)..=depth`,
        // updating each overlay's saved pre-overlay snapshot and each inner journal's base snapshot.
        debug_assert!(self.simp_only_overlay.is_none(), "SimpOnly overlay only exists when entry_journals is empty");
        let any_synth_changed = self.entry_journals[earliest_journal_idx..].iter().any(|j| {
            j.takes.iter().any(|(layer, t)| {
                visibility(*layer).is_some_and(|selected| j.hidden.sees(*layer) != selected)
                    && take_affects_synth(t)
            })
        });
        let preserved_xcache = if !any_synth_changed {
            let env = self.xcache.environment();
            Some(std::mem::replace(&mut self.xcache, env))
        } else {
            for j in self.entry_journals.iter_mut() {
                if j.depth > start_depth {
                    j.base_xcache = None;
                    j.base_xcache_dirty = true;
                }
            }
            None
        };

        let final_scope = self.local.scope.clone();
        let final_red_scope = self.info.red.scope().clone();
        let hints_before = self.info.unification_hints.version();
        let saved_touched = self.overlay_touched.clone();

        // Capture each open overlay's pre-overlay scope/red_scope/count/payload before mutating `open_overlays`.
        let mut pre_scopes: Vec<InstanceScope> = Vec::with_capacity(depth - start_depth);
        let mut pre_red_scopes: Vec<crate::info::RedScope> = Vec::with_capacity(depth - start_depth);
        let mut old_pre_inst_counts: Vec<usize> = Vec::with_capacity(depth - start_depth);
        let mut payloads: Vec<OverlayPayload> = Vec::with_capacity(depth - start_depth);
        let start_saved = &self.open_overlays[start_depth].saved;
        let (start_hints, start_red_changes, start_red_hash) = (
            start_saved.hints.clone(),
            start_saved.overlay_red_changes.clone(),
            start_saved.overlay_red_hash,
        );
        for idx in start_depth..depth {
            let open = &self.open_overlays[idx];
            pre_scopes.push(open.saved.entries.scope().clone());
            pre_red_scopes.push(open.saved.entries.red_scope().clone());
            old_pre_inst_counts.push(open.saved.entries.instance_record_count());
            payloads.push(open.payload.clone().expect("overlay above an EntryJournal retains its payload"));
        }

        // 1. Restore depth `start_depth` from its journal and reapply its instance & reducibility scopes.
        self.overlay_red_changes = start_red_changes;
        self.overlay_red_hash = start_red_hash;
        self.restore_hint_overlay(start_hints);
        let (base, takes, hidden) = {
            let j = &mut self.entry_journals[earliest_journal_idx];
            for &(layer, _) in &j.takes {
                if let Some(selected) = visibility(layer) { j.hidden.set(layer, selected); }
            }
            (j.base.clone(), j.takes.clone(), j.hidden.clone())
        };
        self.restore_entries((*base).clone());
        for (layer, t) in &takes {
            if hidden.sees(*layer) { self.apply_take(t); }
        }
        self.set_instance_scope(&pre_scopes[0]);
        if self.info.red.set_scope(&pre_red_scopes[0]) {
            self.reducibility_view_changed();
        }
        reconcile_aux(&mut self.info, start_depth);

        // 2. Step through each open overlay `idx` (`start_depth..depth`), refreshing its saved pre-overlay snapshot,
        //    re-applying its overlay payload, replaying any journal at depth `idx + 1`, and reconciling scope & aux.
        for offset in 0..(depth - start_depth) {
            let idx = start_depth + offset;
            let next_depth = idx + 1;
            let updated_saved = self.save_entries();
            let hints = self.hint_overlay.clone();
            let rc = self.overlay_red_changes.clone();
            let rh = self.overlay_red_hash;
            let saved = &mut self.open_overlays[idx].saved;
            saved.entries = Rc::new(updated_saved);
            saved.hints = hints;
            saved.overlay_red_changes = rc;
            saved.overlay_red_hash = rh;

            let payload = &payloads[offset];
            let new_view_after = self.apply_overlay_payload(payload);

            if let Some(j_idx) = self.entry_journals.iter().position(|j| j.depth == next_depth) {
                let new_base = Rc::new(self.save_entries());
                let (takes, hidden) = {
                    let j = &mut self.entry_journals[j_idx];
                    j.base = new_base;
                    for &(layer, _) in &j.takes {
                        if let Some(selected) = visibility(layer) { j.hidden.set(layer, selected); }
                    }
                    (j.takes.clone(), j.hidden.clone())
                };
                for (layer, t) in &takes {
                    if hidden.sees(*layer) { self.apply_take(t); }
                }
            }

            let target_scope = if offset + 1 < pre_scopes.len() {
                &pre_scopes[offset + 1]
            } else {
                &final_scope
            };
            let target_red_scope = if offset + 1 < pre_red_scopes.len() {
                &pre_red_scopes[offset + 1]
            } else {
                &final_red_scope
            };
            self.reconcile_replayed_scope(
                &pre_scopes[offset],
                old_pre_inst_counts[offset],
                payload.instances.is_some(),
                new_view_after,
                target_scope,
            );
            if self.info.red.set_scope(target_red_scope) {
                self.reducibility_view_changed();
            }
            if next_depth < depth {
                reconcile_aux(&mut self.info, next_depth);
            }
        }

        self.overlay_touched = saved_touched;
        if self.info.unification_hints.version() != hints_before {
            self.unification_hints_changed();
        }
        if let Some(mut xc) = preserved_xcache {
            xc.red_version = self.info.red.version();
            self.xcache = xc;
        } else {
            self.xcache = self.xcache.environment();
            self.xcache.red_version = self.info.red.version();
            self.xcands.clear();
            self.synth.clear_scope_caches();
        }
        self.environment_generation += 1;
        (true, true)
    }

    fn select_innermost_record_layers(&mut self, visibility: &dyn Fn(RecordLayer) -> Option<bool>) -> bool {
        let depth = self.overlay_entries.len();
        let changed = |j: &EntryJournal| j.takes.iter().any(|&(l, _)| {
            visibility(l).is_some_and(|selected| j.hidden.sees(l) != selected)
        });
        let Some(journal) = self.entry_journals.last_mut().filter(|j| j.depth == depth && changed(j)) else {
            return false;
        };
        let prev_hidden = journal.hidden.clone();
        for &(layer, _) in &journal.takes {
            if let Some(selected) = visibility(layer) { journal.hidden.set(layer, selected); }
        }
        let (base, takes, hidden) = (journal.base.clone(), journal.takes.clone(), journal.hidden.clone());
        let synth_changed = takes.iter().any(|(layer, t)| {
            prev_hidden.sees(*layer) != hidden.sees(*layer) && take_affects_synth(t)
        });
        let visible_affects_synth = takes.iter().any(|(layer, t)| hidden.sees(*layer) && take_affects_synth(t));
        // Selecting the layers back after a selection without them (a read of an earlier environment) starts from the
        // outer answers again, as their first change did.
        let from_outer = synth_changed && visible_affects_synth && journal.base_xcache.is_none() && !journal.base_xcache_dirty
            && !takes.iter().any(|(layer, t)| prev_hidden.sees(*layer) && take_affects_synth(t));
        let restored_xcache = if !synth_changed {
            let env = self.xcache.environment();
            Some(std::mem::replace(&mut self.xcache, env))
        } else if !visible_affects_synth {
            journal.base_xcache.take()
        } else if from_outer {
            let mut layered: Option<super::xcache::XCache> = None;
            for (layer, t) in &takes {
                if !hidden.sees(*layer) || !take_affects_synth(t) { continue; }
                match (t, &mut layered) {
                    (Take::Entry(Record::Reducibility { name, .. }), Some(kept)) => {
                        let cut = self.earliest_const_index(*name);
                        kept.keep_older_than(cut);
                    }
                    (Take::Entry(Record::UnificationHint { .. }), Some(kept)) => {
                        kept.drop_consulted_hints();
                    }
                    (Take::Entry(Record::Instance { .. }), Some(_)) => {}
                    (_, None) => layered = Some(self.layer_xcache(t)),
                    _ => {
                        layered = Some(self.xcache.environment());
                        break;
                    }
                }
            }
            let layered = layered.expect("a visible change to instances");
            let outer = std::mem::replace(&mut self.xcache, layered);
            self.entry_journals.last_mut().expect("the overlay depth's journal").base_xcache = Some(outer);
            let env = self.xcache.environment();
            Some(std::mem::replace(&mut self.xcache, env))
        } else {
            None
        };
        let scope = self.local.scope.clone();
        let red_scope = self.info.red.scope().clone();
        let hints_before = self.info.unification_hints.version();
        self.restore_entries((*base).clone());
        for (layer, t) in &takes {
            if hidden.sees(*layer) { self.apply_take(t); }
        }
        self.set_instance_scope(&scope);
        if self.info.red.set_scope(&red_scope) {
            self.reducibility_view_changed();
        }
        if self.info.unification_hints.version() != hints_before {
            self.unification_hints_changed();
        }
        if let Some(mut xc) = restored_xcache {
            xc.red_version = self.info.red.version();
            self.xcache = xc;
        }
        self.environment_generation += 1;
        true
    }

    /// Reconcile `self.local.scope` after re-applying an overlay payload and its depth's journal: preserve the
    /// freshly positioned `View` event when `target_scope` extends `prev_scope`, adjusting any trailing scope events'
    /// `after` offsets by the change in instance-record count.
    fn reconcile_replayed_scope(
        &mut self,
        prev_scope: &InstanceScope,
        old_pre_inst_count: usize,
        has_view: bool,
        new_view_after: usize,
        target_scope: &InstanceScope,
    ) {
        let prev_len = prev_scope.len();
        let base_len = prev_len + usize::from(has_view);
        let extends_prev = target_scope.len() >= base_len
            && target_scope[..prev_len] == prev_scope[..]
            && (!has_view || matches!(target_scope[prev_len].action, InstanceScopeAction::View(_)));
        if extends_prev {
            if target_scope.len() == base_len {
                return;
            }
            let old_base_count = if has_view { target_scope[prev_len].after } else { old_pre_inst_count };
            let delta = new_view_after as isize - old_base_count as isize;
            let mut merged = self.local.scope.clone();
            let list = Arc::make_mut(&mut merged);
            for ev in &target_scope[base_len..] {
                let mut ev = ev.clone();
                ev.after = (ev.after as isize + delta).max(0) as usize;
                list.push(ev);
            }
            self.set_instance_scope(&merged);
        } else {
            self.set_instance_scope(target_scope);
        }
    }

    /// The answers set aside for the time no layer is visible.
    pub(super) fn set_aside_answers(&mut self) -> impl Iterator<Item = &mut super::xcache::XCache> {
        // Without any, the journals stay shared.
        let any = self.entry_journals.iter().any(|journal| journal.base_xcache.is_some());
        any.then(|| self.entry_journals.iter_mut().filter_map(|journal| journal.base_xcache.as_mut())).into_iter().flatten()
    }

    /// Drop what instance searches found since the constant at `index` was added, which leaves or stands for another now:
    /// the answers in force, those set aside for the time no layer is visible, and the declaration's own.
    pub(crate) fn forget_answers_since(&mut self, index: usize) {
        self.xcache.keep_older_than(index);
        for outer in self.set_aside_answers() { outer.keep_older_than(index); }
        self.synth.clear_answers();
        self.synth.clear_scope_caches();
        self.xcands.clear();
    }

    /// The records taken so far are the module's: no Lean environment layer drops them any more.
    pub fn settle_record_layers(&mut self) {
        if !self.entry_journals.is_empty() {
            self.entry_journals = Default::default();
        }
    }
}
