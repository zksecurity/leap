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
    opens: bool,
    lifted: bool,
}

impl Open {
    fn after(self, change: &Change) -> Open {
        let lifted = if change.lifted { 1 } else { 0 };
        if change.opens {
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
    changes: LocalEntries<Change>,
    /// Whether the commands that Lean code runs now are on a command state of its own.
    pub(super) on_own_state: bool,
}

impl EnvironmentScopes {
    pub(super) fn push(&mut self, layer: RecordLayer) {
        self.changes.push(Change { opens: true, lifted: self.on_own_state }, layer);
    }

    pub(super) fn pop(&mut self, layer: RecordLayer) {
        self.changes.push(Change { opens: false, lifted: self.on_own_state }, layer);
    }

    fn open(&self) -> Open {
        self.changes.iter().fold(self.start, Open::after)
    }

    /// How many scopes are open, and how many are when the command has `len`.
    pub(super) fn now_and_for(&self, len: usize) -> (usize, usize) {
        let open = self.open();
        (open.all, len.saturating_add_signed(open.lifted))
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
        self.start = self.open();
        self.changes = LocalEntries::default();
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
        s.push(MODULE_LAYER);
        s.settle();
        s.on_own_state = true;
        s.push(3);
        assert_eq!(s.now_and_for(1), (2, 2));
        s.select_layers(&|l| (l == 3).then_some(false));
        assert_eq!(s.now_and_for(1), (1, 1));
        s.select_layers(&|l| (l == 3).then_some(true));
        assert_eq!(s.now_and_for(1), (2, 2));
        let mark = s.mark();
        s.push(4);
        s.truncate(mark);
        assert_eq!(s.now_and_for(1), (2, 2));
        for _ in 0..4 { s.pop(MODULE_LAYER); }
        assert_eq!(s.now_and_for(1), (0, 0));
    }
}
