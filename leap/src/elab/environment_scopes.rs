//! The scopes open in the module's environment, which the parser and Lean's scoped extensions see. A command opens and
//! closes them with its own scopes (`pushScope`, `popScope`). A command that Lean code runs on a command state of its
//! own (`liftCommandElabM`'s) opens and closes them in the environment of the code that runs it, whose command has no
//! scope for them. Each change is in the layer of the environments that contain it.
use super::local_entries::LocalEntries;
use crate::record::RecordLayer;

#[derive(Clone, Copy, Default)]
struct Open {
    all: usize,
    /// Those that no scope of the command corresponds to, negative when such commands closed more than they opened.
    lifted: isize,
}

#[derive(Clone, Copy)]
struct Change {
    /// The scope it opens (`OuterScope::opening`), none for a change that closes one.
    opens: Option<u64>,
    lifted: bool,
}

impl Open {
    fn after(self, change: &Change) -> Open {
        let lifted = if change.lifted { 1 } else { 0 };
        if change.opens.is_some() {
            Open { all: self.all + 1, lifted: self.lifted + lifted }
        } else if self.all > 0 {
            Open { all: self.all - 1, lifted: self.lifted - lifted }
        } else {
            // `popScope` leaves an extension its last state.
            self
        }
    }
}

#[derive(Clone, Default)]
pub struct EnvironmentScopes {
    /// The scopes open as the command started.
    start: Open,
    /// Which those are, outermost first.
    start_openings: std::sync::Arc<Vec<u64>>,
    changes: LocalEntries<Change>,
    /// Whether the commands that Lean code runs now are on a command state of its own.
    pub(super) on_own_state: bool,
}

impl EnvironmentScopes {
    pub(super) fn push(&mut self, opening: u64, layer: RecordLayer) {
        self.changes.push(Change { opens: Some(opening), lifted: self.on_own_state }, layer);
    }

    pub(super) fn pop(&mut self, layer: RecordLayer) {
        self.changes.push(Change { opens: None, lifted: self.on_own_state }, layer);
    }

    fn open(&self) -> Open {
        self.changes.iter().fold(self.start, Open::after)
    }

    /// How many scopes are open, and how many are when the command has `len`.
    pub(super) fn now_and_for(&self, len: usize) -> (usize, usize) {
        let open = self.open();
        (open.all, len.saturating_add_signed(open.lifted))
    }

    /// The scopes open in an environment that sees the layers for which `sees` holds (none: as the selected one does),
    /// outermost first, and every scope that some environment of the command opened or started with.
    pub(super) fn openings(&self, sees: &dyn Fn(RecordLayer) -> Option<bool>) -> Openings {
        let mut open = self.start_openings.to_vec();
        let mut known: rustc_hash::FxHashSet<u64> = open.iter().copied().collect();
        for (change, layer, visible) in self.changes.all() {
            known.extend(change.opens);
            if !sees(layer).unwrap_or(visible) { continue; }
            match change.opens {
                Some(opening) => open.push(opening),
                None => { open.pop(); }
            }
        }
        Openings { open, known }
    }

    /// The position of the next change, for `since` and `truncate`.
    pub(super) fn mark(&self) -> usize {
        self.changes.mark()
    }

    pub(super) fn since(&self, mark: usize) -> ScopeChanges {
        ScopeChanges(self.changes.since(mark))
    }

    pub(super) fn extend(&mut self, changes: &ScopeChanges) {
        self.changes.append(&changes.0);
    }

    /// Discard the changes from `mark` on, whose environment is dropped.
    pub(super) fn truncate(&mut self, mark: usize) {
        self.changes.truncate(mark);
    }

    pub(super) fn select_layers(&mut self, visibility: &dyn Fn(RecordLayer) -> Option<bool>) {
        self.changes.select_layers(visibility);
    }

    /// The command ended: its changes are the module's.
    pub(super) fn settle(&mut self) {
        self.start_openings = std::sync::Arc::new(self.openings(&|_| None).open);
        self.start = self.open();
        self.changes = LocalEntries::default();
    }
}

/// The scopes open in an environment ([`EnvironmentScopes::openings`]).
pub(super) struct Openings {
    open: Vec<u64>,
    known: rustc_hash::FxHashSet<u64>,
}

impl Openings {
    /// How many of the scopes `stack` (outermost first) are the environment's innermost ones, none if one of them is not
    /// open there. A scope that Lean code opened itself is in no environment's record until the command ends: it doesn't
    /// tell.
    pub(super) fn agreement(&self, stack: impl Iterator<Item = u64>) -> Option<usize> {
        let stack: Vec<u64> = stack.filter(|opening| self.known.contains(opening)).collect();
        self.open.ends_with(&stack).then_some(stack.len())
    }
}

/// Changes that an overloaded alternative made (`EnvironmentScopes::since`).
#[derive(Clone)]
pub(super) struct ScopeChanges(LocalEntries<Change>);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::record::MODULE_LAYER;

    #[test]
    fn scopes_go_with_the_environment_that_opened_them() {
        let mut s = EnvironmentScopes::default();
        s.push(1, MODULE_LAYER);
        s.settle();
        s.on_own_state = true;
        s.push(2, 3);
        assert_eq!(s.now_and_for(1), (2, 2));
        s.select_layers(&|l| (l == 3).then_some(false));
        assert_eq!(s.now_and_for(1), (1, 1));
        s.select_layers(&|l| (l == 3).then_some(true));
        assert_eq!(s.now_and_for(1), (2, 2));
        let mark = s.mark();
        s.push(3, 4);
        s.truncate(mark);
        assert_eq!(s.now_and_for(1), (2, 2));
        for _ in 0..4 { s.pop(MODULE_LAYER); }
        assert_eq!(s.now_and_for(1), (0, 0));
    }

    #[test]
    fn an_environment_tells_its_sections_from_others_at_their_depth() {
        let mut s = EnvironmentScopes::default();
        s.push(1, MODULE_LAYER);
        s.settle();
        // Layer 2 closes section 1 and layer 3 opens section 5 in its place.
        s.pop(2);
        s.push(5, 3);
        let agreement = |s: &EnvironmentScopes, sees: &dyn Fn(RecordLayer) -> Option<bool>, stack: &[u64]| s.openings(sees).agreement(stack.iter().copied());
        assert_eq!([agreement(&s, &|_| None, &[1]), agreement(&s, &|_| None, &[5]), agreement(&s, &|_| None, &[])], [None, Some(1), Some(0)]);
        let before = |l: RecordLayer| (l >= 2).then_some(false);
        assert_eq!([agreement(&s, &before, &[1]), agreement(&s, &before, &[5]), agreement(&s, &before, &[])], [Some(1), None, Some(0)]);
        // A scope that no environment has a record of doesn't tell.
        assert_eq!(agreement(&s, &before, &[1, 9]), Some(1));
    }
}
