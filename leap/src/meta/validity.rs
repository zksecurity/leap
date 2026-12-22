//! When the results of earlier instance searches still hold. Every table of them carries the [`Stamp`] it was last
//! used under, and every use starts by comparing that with the state in force ([`Meta::held`]). A table never has to
//! be cleared, restamped or put back in time for its results to be right: one that does not hold is searched again.
//!
//! A search depends on its query, which its key has whole, and on
//! - the settings: the registered instances and classes, the unification hints, the instance scope. A setting is
//!   compared by a version or an allocation the data itself carries, so restoring the data restores it;
//! - the constants: their reducibility, which one a name has, whether it is seen. A change is noted with the first
//!   constant it is about, and what was found before that constant existed holds, as in Lean's
//!   `Environment.checkDeclChangeLog`. A new constant is no change.
use super::Meta;
use crate::info::{InstanceScope, InstanceScopeAction, InstanceScopeEvent, Registrations, UnificationHintScopes};
use crate::name::Name;
use std::sync::Arc;

/// The changes to the environment's constants, in the order they happened. Going back to an earlier environment is
/// one more change.
#[derive(Clone)]
pub(crate) struct ConstantChanges {
    /// The changes of different logs do not compare.
    log: u64,
    count: u64,
    /// The changes that have no later one about an earlier constant: when each happened and the first constant it is
    /// about, both increasing.
    first: Vec<(u64, u32)>,
}

impl Default for ConstantChanges {
    fn default() -> Self { Self { log: crate::info::fresh_version(), count: 0, first: Vec::new() } }
}

impl ConstantChanges {
    /// A change about the constant at `index`, and no earlier one.
    pub(crate) fn note(&mut self, index: usize) {
        self.count += 1;
        let index = index as u32;
        while self.first.last().is_some_and(|&(_, first)| first >= index) { self.first.pop(); }
        self.first.push((self.count, index));
    }

    pub(crate) fn position(&self) -> (u64, u64) { (self.log, self.count) }

    /// The first constant a change since `position` is about, `usize::MAX` for none.
    pub(crate) fn first_since(&self, (log, count): (u64, u64)) -> usize {
        if log != self.log { return 0; }
        self.first.get(self.first.partition_point(|&(at, _)| at <= count)).map_or(usize::MAX, |&(_, first)| first as usize)
    }

    /// The log of an environment entered for a while. The changes until `leave` are no changes to this one.
    pub(crate) fn enter(&mut self) -> Self { std::mem::take(self) }

    pub(crate) fn leave(&mut self, outer: Self) { *self = outer; }
}

/// The state a table of search results was last used under.
#[derive(Clone)]
pub(crate) struct Stamp {
    registrations: Registrations,
    hints: u64,
    hint_scope: UnificationHintScopes,
    hint_overlay: Option<Arc<super::unification_hint::Overlay>>,
    scope: InstanceScope,
    red: u64,
    changes: (u64, u64),
    /// How many constants there were.
    constants: usize,
}

/// What a declaration's own tables also depend on: which constants are hidden, and the auxiliary declarations that were
/// replaced or taken back. A new one is no change.
type Hidden = (u64, u64);

/// The stamp of a table that lives in one declaration.
#[derive(Clone)]
pub(crate) struct LocalStamp(Stamp, Hidden);

/// How much of the instance scope a table's keys leave to its stamp.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum ScopeOf {
    /// What changes Lean's instance extension: the keys have local instances and erasures.
    Extension,
    All,
}

impl Stamp {
    /// The state after the changes up to `position` of another log.
    pub(super) fn in_log(self, position: (u64, u64)) -> Self { Self { changes: position, ..self } }
}

impl Meta {
    pub(super) fn stamp(&self) -> Stamp {
        Stamp {
            registrations: self.info.registrations, hints: self.info.unification_hints.version(),
            hint_scope: self.unification_hint_scope.clone(), hint_overlay: self.hint_overlay.clone(),
            scope: self.local.scope.clone(), red: self.info.red.version(),
            changes: self.env.changes.position(), constants: self.env.len(),
        }
    }

    /// Which of the results found under `stamp` hold now: those found while there were at most this many constants,
    /// `usize::MAX` for all of them and `None` for none.
    pub(super) fn held(&self, stamp: &Stamp, scope: ScopeOf) -> Option<usize> {
        let same_overlay = match (&stamp.hint_overlay, &self.hint_overlay) {
            (None, None) => true,
            (Some(old), Some(new)) => Arc::ptr_eq(old, new),
            _ => false,
        };
        if stamp.registrations != self.info.registrations || stamp.hints != self.info.unification_hints.version()
            || !same_overlay || !self.same_hint_scope(&stamp.hint_scope, &self.unification_hint_scope)
        {
            return None;
        }
        // Opening a namespace without scoped instances changes nothing.
        let counts = |event: &&InstanceScopeEvent| match &event.action {
            InstanceScopeAction::Open(namespace) => self.has_scoped_instances(namespace),
            InstanceScopeAction::View(_) => true,
            InstanceScopeAction::Local(..) | InstanceScopeAction::Erase(_) => scope == ScopeOf::All,
        };
        if !Arc::ptr_eq(&stamp.scope, &self.local.scope)
            && !stamp.scope.iter().filter(counts).eq(self.local.scope.iter().filter(counts))
        {
            return None;
        }
        self.constants_held(stamp)
    }

    /// `held`, for what depends on the constants alone.
    fn constants_held(&self, stamp: &Stamp) -> Option<usize> {
        let mut constants = self.env.changes.first_since(stamp.changes);
        let mut red = self.info.red.version();
        while red != stamp.red {
            let &(before, first) = self.red_changes.get(&red)?;
            constants = constants.min(first as usize);
            red = before;
        }
        Some(constants)
    }

    /// Whether everything in a table with `stamp` holds.
    pub(super) fn all_held(&self, stamp: &Stamp, scope: ScopeOf) -> bool {
        self.held(stamp, scope).is_some_and(|constants| stamp.constants <= constants)
    }

    fn hidden_state(&self) -> Hidden { (self.hidden_changes, self.aux.replaced()) }

    /// The scope's local instances are about to be resolved in the state in force.
    pub(super) fn start_local_instances(&mut self) {
        self.local.clear_keys();
        self.local.resolved = Some(LocalStamp(self.stamp(), self.hidden_state()));
    }

    /// A local instance's keys and order come from its constant. The scope's are resolved again when what they come
    /// from has changed, so that the instances in force depend on the state alone.
    pub(super) fn settle_local_instances(&mut self) {
        let hidden = self.hidden_changes;
        // Auxiliary declarations are no instances.
        let held = self.local.resolved.as_ref().is_some_and(|LocalStamp(stamp, (at, _))| {
            *at == hidden && stamp.registrations == self.info.registrations && self.constants_held(stamp).is_some_and(|constants| stamp.constants <= constants)
        });
        if held { return; }
        if self.local.scope.iter().any(|event| matches!(event.action, InstanceScopeAction::Local(..))) {
            self.rebuild_instance_view_inner(true);
        } else {
            self.start_local_instances();
        }
    }

    /// Every use of the declaration's own answers starts here.
    pub(super) fn settle_declaration_answers(&mut self) {
        self.settle_local_instances();
        let hidden = self.hidden_state();
        if !self.synth.stamp.as_ref().is_some_and(|LocalStamp(stamp, at)| *at == hidden && self.all_held(stamp, ScopeOf::All)) {
            self.synth.clear_answers();
        }
        self.synth.stamp = Some(LocalStamp(self.stamp(), hidden));
    }

    /// Every use of the candidate lists of classes and goals starts here.
    pub(super) fn settle_scope_candidates(&mut self) {
        let hidden = self.hidden_state();
        if !self.synth.scopes_stamp.as_ref().is_some_and(|LocalStamp(stamp, at)| *at == hidden && self.all_held(stamp, ScopeOf::All)) {
            self.synth.clear_scope_caches();
        }
        self.synth.scopes_stamp = Some(LocalStamp(self.stamp(), hidden));
    }

    /// Every use of the candidates kept across declarations starts here.
    pub(super) fn settle_candidates(&mut self) {
        if !self.xcands.stamp.as_ref().is_some_and(|stamp| self.all_held(stamp, ScopeOf::Extension)) {
            self.xcands.clear();
        }
        self.xcands.stamp = Some(self.stamp());
    }

    /// The reducibility statuses of `changed` made the version in force from `before`.
    pub(crate) fn note_reducibility_changes(&mut self, before: u64, changed: &[Name]) {
        let version = self.info.red.version();
        if version == before { return; }
        let first = changed.iter().map(|&name| self.env.index_of(name).unwrap_or(self.env.len())).min().unwrap_or(0);
        self.red_changes.insert(version, (before, first as u32));
    }

    /// Which of `names` are hidden, or which constants a branch sees under them, changes.
    pub(crate) fn note_hidden_changes(&mut self, names: impl Iterator<Item = Name>) {
        self.hidden_changes += 1;
        if let Some(first) = names.filter_map(|name| self.env.index_of(name)).min() { self.env.changes.note(first); }
    }

    /// Counts every change a search could observe, and is never set back.
    fn mutations(&self) -> (u64, (u64, u64), u64, Hidden) {
        (self.environment_generation, self.env.changes.position(), self.info.red.version(), self.hidden_state())
    }

    /// Run a search that keeps what it finds only while nothing it depends on has changed since it started.
    pub(super) fn with_search<T>(&mut self, search: impl FnOnce(&mut Self) -> T) -> T {
        let outer = self.search_started.replace(self.mutations());
        let result = search(self);
        self.search_started = outer;
        result
    }

    pub(super) fn may_keep_answer(&self) -> bool {
        self.search_started.as_ref().is_none_or(|started| *started == self.mutations())
    }
}

pub(super) type SearchStart = Option<(u64, (u64, u64), u64, Hidden)>;
