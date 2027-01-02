//! The universe names of an elaboration (`Term.State.levelNames`), and the ways to change them: a name declared, which
//! stays until the scope it is declared in ends, a scope with a list of its own (`withLevelNames`), and what Lean code made
//! of the list (`setLevelNames`), which can drop and replace names too.
//!
//! A list is a value. Whoever has to come back to the names of a point keeps the list of that point, which costs a pointer,
//! and never its length: the names after it need not begin with those before. A list can't be made outside this module, only
//! taken from an elaboration, so none is put together by hand.
use super::Elab;
use crate::core::Core;
use crate::name::Name;
use std::sync::Arc;

/// The universe names in force, oldest first (Lean's list has the newest first). Clones share the list until one changes.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct LevelNames(Arc<Vec<Name>>);

impl std::ops::Deref for LevelNames {
    type Target = [Name];
    fn deref(&self) -> &[Name] { &self.0 }
}

impl LevelNames {
    pub(super) fn declare(&mut self, name: Name) { Arc::make_mut(&mut self.0).push(name); }

    /// The list as Lean code left it, `names`.
    pub(super) fn set_by_lean(&mut self, names: Vec<Name>) {
        if *self.0 != names { self.0 = Arc::new(names); }
    }
}

/// The universe names of a declaration's header (`allUserLevelNames`), and those there were before its own `.{…}`, the
/// scope's and the section variables' (`scopeLevelNames`), which the header can drop.
#[derive(Clone, Debug, Default)]
pub(super) struct HeaderLevelNames { pub all: LevelNames, pub scope: LevelNames }

impl<C: Core> Elab<C> {
    /// `runTermElabM`'s universe names, the scope's: the term elaboration that starts has no others.
    pub(super) fn start_level_names(&mut self) { self.level_names = self.scope_level_names(); }

    fn scope_level_names(&self) -> LevelNames { LevelNames(Arc::new(self.command.scope.univs.clone())) }

    /// `withLevelNames names f`.
    pub(super) fn with_level_names<T>(&mut self, names: LevelNames, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = std::mem::replace(&mut self.level_names, names);
        let result = f(self);
        self.level_names = outer;
        result
    }

    /// The caller's names, `names`, which Lean code has, in place of the elaborator's own, returned.
    #[must_use]
    pub(super) fn enter_level_names_of_lean(&mut self, names: Vec<Name>) -> LevelNames { std::mem::replace(&mut self.level_names, LevelNames(Arc::new(names))) }

    /// `f` as a term elaboration of its own (`runTermElabM`), under the scope's universe names.
    pub(super) fn with_scope_level_names<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.with_level_names(self.scope_level_names(), f)
    }

    /// `f` as a term elaboration that starts inside another one's `MetaM` (`TermElabM.run'`): it knows no universe names, the
    /// scope's neither, and the names it declares are its own.
    pub(super) fn with_no_level_names<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T { self.with_level_names(LevelNames::default(), f) }

    /// The names of a header whose elaboration, in the scope of this call, began with the names `scope`.
    pub(super) fn header_level_names(&self, scope: &LevelNames) -> HeaderLevelNames {
        HeaderLevelNames { all: self.level_names.clone(), scope: scope.clone() }
    }
}
