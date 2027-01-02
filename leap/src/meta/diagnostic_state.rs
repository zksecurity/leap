//! A diagnostic bookmarks the native metavariable trail. When rollback discards the part
//! a live bookmark refers to, the bookmarks share the writes that undo removed.
use super::{Delayed, MKind, MVarDecl, Meta, Undo};
use crate::{expr::Expr, level::Level, name::Name};
use rustc_hash::FxHashMap;
use std::{cell::OnceCell, fmt, hash::{Hash, Hasher}, rc::{Rc, Weak}};

#[derive(Clone)]
pub(crate) struct Version(Rc<Bookmark>);

impl PartialEq for Version {
    fn eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Version {}

impl Hash for Version {
    fn hash<H: Hasher>(&self, state: &mut H) {
        Rc::as_ptr(&self.0).hash(state);
    }
}

impl fmt::Debug for Version {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Version").field(&self.0.trail).finish()
    }
}

struct Bookmark {
    trail: usize,
    branch: OnceCell<Branch>,
}

struct Branch {
    ancestor: Version,
    writes: Rc<[Change]>,
    start: usize,
}

#[derive(Default)]
pub(super) struct Versions(Vec<(usize, Weak<Bookmark>)>);

impl Versions {
    pub(super) fn capture(&mut self, trail: usize) -> Version {
        while let Some((position, bookmark)) = self.0.last() {
            if let Some(bookmark) = bookmark.upgrade() {
                if *position == trail { return Version(bookmark); }
                break;
            }
            self.0.pop();
        }
        let bookmark = Rc::new(Bookmark { trail, branch: OnceCell::new() });
        self.0.push((trail, Rc::downgrade(&bookmark)));
        Version(bookmark)
    }

    pub(super) fn rollback(&mut self, trail: usize) -> Option<Rollback> {
        let mut bookmarks = Vec::new();
        while self.0.last().is_some_and(|(position, _)| *position > trail) {
            if let Some(bookmark) = self.0.pop().unwrap().1.upgrade() {
                bookmarks.push(bookmark);
            }
        }
        bookmarks.reverse();
        (!bookmarks.is_empty()).then(|| Rollback { bookmarks, sealed: Vec::new(), writes: Vec::new() })
    }
}

pub(super) struct Rollback {
    bookmarks: Vec<Rc<Bookmark>>,
    sealed: Vec<(Rc<Bookmark>, usize)>,
    writes: Vec<Change>,
}

impl Rollback {
    pub(super) fn record(&mut self, m: &Meta, undo: &Undo) {
        if self.bookmarks.last().is_some_and(|b| b.trail == m.trail.len() + 1) {
            self.sealed.push((self.bookmarks.pop().unwrap(), self.writes.len()));
        }
        if !self.sealed.is_empty() && let Some(value) = Change::after(m, undo) {
            self.writes.push(value);
        }
    }

    pub(super) fn finish(self, versions: &mut Versions, trail: usize) {
        if self.sealed.is_empty() { return; }
        let ancestor = versions.capture(trail);
        let writes: Rc<[Change]> = self.writes.into();
        for (bookmark, start) in self.sealed {
            let branch = Branch { ancestor: ancestor.clone(), writes: writes.clone(), start };
            assert!(bookmark.branch.set(branch).is_ok(), "a live version is sealed once");
        }
    }
}

impl Meta {
    pub(super) fn tactic_owner(&self) -> usize {
        self.tactic_owners.last().map_or(0, |&(_, owner)| owner)
    }

    /// The initial declaration is owner zero. A nested declaration is named by the
    /// position of its first range, even if its parent has allocated nothing yet.
    pub(crate) fn enter_tactic_scope(&mut self) -> usize {
        let outer = self.tactic_owner();
        self.tactic_owners.push((self.mvars.len() as u32, self.tactic_owners.len() + 1));
        outer
    }

    pub(crate) fn leave_tactic_scope(&mut self, outer: usize) {
        self.tactic_owners.push((self.mvars.len() as u32, outer));
    }

    pub(super) fn tactic_start(&self, owner: usize) -> u32 {
        if owner == 0 { 0 } else { self.tactic_owners[owner - 1].0 }
    }

    pub(super) fn tactic_owns(&self, owner: usize, i: u32) -> bool {
        let end = self.tactic_owners.partition_point(|&(start, _)| start <= i);
        self.tactic_owners[..end].last().map_or(0, |&(_, id)| id) == owner
    }
}

impl Version {
    pub(super) fn trail_position(&self) -> usize {
        self.0.trail
    }

    pub(super) fn bindings(&self, m: &Meta) -> Bindings {
        let (branches, from) = self.path();
        let mut bindings = Bindings::default();
        for undo in m.trail[from..].iter().rev() {
            if let Some(value) = Change::before(undo) {
                bindings.apply(m, &value);
            }
        }
        for branch in branches.into_iter().rev() {
            for value in branch.writes[branch.start..].iter().rev() {
                bindings.apply(m, value);
            }
        }
        bindings
    }

    pub(super) fn indexed<'a>(&'a self, m: &Meta, history: &'a mut History) -> Indexed<'a> {
        let (branches, from) = self.path();
        for branch in &branches {
            history.branches.entry(branch.writes.as_ptr()).or_insert_with(|| {
                let mut index = Index::default();
                for (pos, write) in branch.writes.iter().enumerate().rev() {
                    index.add(write.place(), pos);
                }
                (branch.writes.clone(), index)
            });
        }
        history.sync(m);
        for pos in (from..history.floor).rev() {
            if let Some(place) = undo_place(&m.trail[pos]) {
                history.live.add(place, pos);
            }
        }
        history.floor = history.floor.min(from);
        Indexed { from, branches, history }
    }

    /// The variables written between this version and `other`, in order and once each: the only ones whose bindings can
    /// differ in the two.
    pub(super) fn written_between(&self, other: &Version, m: &Meta) -> Vec<Variable> {
        let mut out: Vec<Variable> = self.places_between(other, m).into_iter().map(|place| place.0).collect();
        out.sort_unstable();
        out.dedup();
        out
    }

    /// `written_between`, and those of them whose declarations were written.
    pub(super) fn changes_between(&self, other: &Version, m: &Meta) -> (Vec<Variable>, Vec<Variable>) {
        let places = self.places_between(other, m);
        let mut declarations: Vec<Variable> = places.iter().filter(|place| place.1 == Field::Declaration).map(|place| place.0).collect();
        let mut written: Vec<Variable> = places.into_iter().map(|place| place.0).collect();
        for variables in [&mut declarations, &mut written] {
            variables.sort_unstable();
            variables.dedup();
        }
        (written, declarations)
    }

    fn places_between(&self, other: &Version, m: &Meta) -> Vec<(Variable, Field)> {
        let (mut ours, our_end) = self.path();
        let (mut theirs, their_end) = other.path();
        let mut out = Vec::new();
        // Two versions sealed in one branch share the path from that branch on.
        let mut joined = false;
        while let (Some(a), Some(b)) = (ours.last(), theirs.last()) && Rc::ptr_eq(&a.writes, &b.writes) {
            joined = true;
            let (from, to) = (a.start.min(b.start), a.start.max(b.start));
            out.extend(a.writes[from..to].iter().map(|write| write.place()));
            (ours.pop(), theirs.pop());
            if from != to { break; }
        }
        if !joined {
            out.extend(m.trail[our_end.min(their_end)..our_end.max(their_end)].iter().filter_map(undo_place));
        }
        for branch in ours.iter().chain(&theirs) {
            out.extend(branch.writes[branch.start..].iter().map(|write| write.place()));
        }
        out
    }

    /// The branches from this version to the trail, and the trail position they start from.
    fn path(&self) -> (smallvec::SmallVec<[&Branch; 4]>, usize) {
        let mut cursor = self;
        let mut branches = smallvec::SmallVec::new();
        while let Some(branch) = cursor.0.branch.get() {
            branches.push(branch);
            cursor = &branch.ancestor;
        }
        (branches, cursor.0.trail)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Variable {
    Expr(u32),
    Level(u32),
}

/// What a write sets of its variable. A whole declaration includes the kind and the user name.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Field {
    Assignment,
    Delayed,
    Kind,
    UserName,
    Declaration,
}

fn undo_place(undo: &Undo) -> Option<(Variable, Field)> {
    Some(match *undo {
        Undo::Assign(i) | Undo::SetAssignment(i, _, _) | Undo::Reassign(i, _, _, _) => (Variable::Expr(i), Field::Assignment),
        Undo::Delayed(i, _) => (Variable::Expr(i), Field::Delayed),
        Undo::Kind(i, _) => (Variable::Expr(i), Field::Kind),
        Undo::UserName(i, _) => (Variable::Expr(i), Field::UserName),
        Undo::Redeclare(i, _) => (Variable::Expr(i), Field::Declaration),
        Undo::LAssign(i, _) | Undo::LReassign(i, _) => (Variable::Level(i), Field::Assignment),
        Undo::LRedeclare(i, _) => (Variable::Level(i), Field::Declaration),
        Undo::Zeta(..) => return None,
    })
}

/// The positions of the writes to each field of a variable, the last one first.
#[derive(Default)]
struct Index(FxHashMap<Variable, smallvec::SmallVec<[(Field, smallvec::SmallVec<[usize; 2]>); 1]>>);

impl Index {
    fn add(&mut self, (variable, field): (Variable, Field), pos: usize) {
        let fields = self.0.entry(variable).or_default();
        match fields.iter_mut().find(|f| f.0 == field) {
            Some((_, writes)) => writes.push(pos),
            None => fields.push((field, smallvec::smallvec![pos])),
        }
    }

    /// The first write at `from` or after it to each field of `variable`, the last one first: undone in this order, they
    /// leave what the variable was at `from`, however many writes came later.
    fn first_writes(&self, variable: Variable, from: usize) -> smallvec::SmallVec<[usize; 4]> {
        let mut out: smallvec::SmallVec<[usize; 4]> = self.0.get(&variable).into_iter().flatten()
            .filter_map(|(_, writes)| writes[..writes.partition_point(|&pos| pos >= from)].last().copied()).collect();
        out.sort_unstable_by(|a, b| b.cmp(a));
        out
    }
}

/// Only the writes reached by a reader's versions are indexed, once for all its projections. A projection
/// visits the writes of its reachable variables, without scanning unrelated undo entries at each node.
pub(crate) struct History {
    live: Index,
    revision: u64,
    undo_epoch: u64,
    root_state_id: u64,
    end: usize,
    floor: usize,
    branches: FxHashMap<*const Change, (Rc<[Change]>, Index)>,
}

impl Default for History {
    fn default() -> Self {
        Self {
            live: Index::default(),
            revision: u64::MAX,
            undo_epoch: u64::MAX,
            root_state_id: u64::MAX,
            end: 0,
            floor: 0,
            branches: FxHashMap::default(),
        }
    }
}

impl History {
    fn sync(&mut self, m: &Meta) {
        if self.revision != m.assignment_revision()
            || self.end != m.trail.len()
            || self.undo_epoch != m.undo_epoch
            || self.root_state_id != m.root_state_id()
        {
            self.revision = m.assignment_revision();
            self.undo_epoch = m.undo_epoch;
            self.root_state_id = m.root_state_id();
            self.end = m.trail.len();
            self.floor = self.end;
            self.live.0.clear();
        }
    }
}

pub(super) struct Indexed<'a> {
    from: usize,
    branches: smallvec::SmallVec<[&'a Branch; 4]>,
    history: &'a History,
}

impl Indexed<'_> {
    /// The changes that lead from the engine's state to the version's, at most one per field of `variable` and branch.
    pub(super) fn changes<'a>(&'a self, m: &'a Meta, variable: Variable) -> impl Iterator<Item = Change> + 'a {
        let live = self.history.live.first_writes(variable, self.from).into_iter().filter_map(|pos| Change::before(&m.trail[pos]));
        let branches = self.branches.iter().rev().flat_map(move |branch| {
            let (_, index) = &self.history.branches[&branch.writes.as_ptr()];
            index.first_writes(variable, branch.start).into_iter().map(|pos| branch.writes[pos].clone())
        });
        live.chain(branches)
    }

    pub(super) fn expr(&self, m: &Meta, id: u32) -> (MVarDecl, Option<Expr>, Option<Delayed>) {
        let mut decl = m.mdecl(id).clone();
        let mut assignment = m.assignment(id);
        let mut delayed = m.dassign.get(&id).cloned();
        for change in self.changes(m, Variable::Expr(id)) {
            match change {
                Change::Assignment(_, value) => assignment = value,
                Change::Delayed(_, value) => delayed = value,
                Change::Kind(_, kind) => decl.kind = kind,
                Change::UserName(_, name) => decl.user_name = name,
                Change::Decl(_, value) => decl = *value,
                _ => unreachable!("expression metavariable change"),
            }
        }
        (decl, assignment, delayed)
    }

    /// The direct assignment alone of a metavariable.
    pub(super) fn assignment(&self, m: &Meta, id: u32) -> Option<Expr> {
        self.changes(m, Variable::Expr(id)).filter_map(|change| match change {
            Change::Assignment(_, value) => Some(value),
            _ => None,
        }).last().unwrap_or_else(|| m.assignment(id))
    }

    pub(super) fn level(&self, m: &Meta, id: u32) -> (u32, Option<Level>) {
        let mut depth = m.lmvars[id as usize].depth;
        let mut assignment = m.lassignment(id);
        for change in self.changes(m, Variable::Level(id)) {
            match change {
                Change::LevelAssignment(_, value) => assignment = value,
                Change::LevelDepth(_, value) => depth = value,
                _ => unreachable!("universe metavariable change"),
            }
        }
        (depth, assignment)
    }
}

#[derive(Clone)]
pub(super) enum Change {
    Assignment(u32, Option<Expr>),
    LevelAssignment(u32, Option<Level>),
    Delayed(u32, Option<Delayed>),
    Kind(u32, MKind),
    UserName(u32, Name),
    Decl(u32, Box<MVarDecl>),
    LevelDepth(u32, u32),
}

impl Change {
    fn place(&self) -> (Variable, Field) {
        match *self {
            Self::Assignment(i, _) => (Variable::Expr(i), Field::Assignment),
            Self::Delayed(i, _) => (Variable::Expr(i), Field::Delayed),
            Self::Kind(i, _) => (Variable::Expr(i), Field::Kind),
            Self::UserName(i, _) => (Variable::Expr(i), Field::UserName),
            Self::Decl(i, _) => (Variable::Expr(i), Field::Declaration),
            Self::LevelAssignment(i, _) => (Variable::Level(i), Field::Assignment),
            Self::LevelDepth(i, _) => (Variable::Level(i), Field::Declaration),
        }
    }

    fn after(m: &Meta, undo: &Undo) -> Option<Self> {
        Some(match *undo {
            Undo::Assign(i) | Undo::SetAssignment(i, _, _) | Undo::Reassign(i, _, _, _) =>
                Self::Assignment(i, m.assignment(i)),
            Undo::LAssign(i, _) | Undo::LReassign(i, _) =>
                Self::LevelAssignment(i, m.lassignment(i)),
            Undo::Delayed(i, _) => Self::Delayed(i, m.dassign.get(&i).cloned()),
            Undo::Kind(i, _) => Self::Kind(i, m.mdecl(i).kind),
            Undo::UserName(i, _) => Self::UserName(i, m.mdecl(i).user_name),
            Undo::Redeclare(i, _) => Self::Decl(i, Box::new(m.mdecl(i).clone())),
            Undo::LRedeclare(i, _) => Self::LevelDepth(i, m.lmvars[i as usize].depth),
            Undo::Zeta(..) => return None,
        })
    }

    fn before(undo: &Undo) -> Option<Self> {
        Some(match undo {
            &Undo::Assign(i) => Self::Assignment(i, None),
            &Undo::SetAssignment(i, value, _) | &Undo::Reassign(i, value, _, _) =>
                Self::Assignment(i, Some(value)),
            &Undo::LAssign(i, value) => Self::LevelAssignment(i, value),
            &Undo::LReassign(i, value) => Self::LevelAssignment(i, Some(value)),
            Undo::Delayed(i, value) => Self::Delayed(*i, value.as_deref().cloned()),
            &Undo::Kind(i, value) => Self::Kind(i, value),
            &Undo::UserName(i, value) => Self::UserName(i, value),
            Undo::Redeclare(i, value) => Self::Decl(*i, value.clone()),
            &Undo::LRedeclare(i, value) => Self::LevelDepth(i, value),
            Undo::Zeta(..) => return None,
        })
    }
}

#[derive(Default)]
pub(super) struct Bindings {
    pub(super) decls: FxHashMap<u32, MVarDecl>,
    pub(super) assignments: FxHashMap<u32, Option<Expr>>,
    pub(super) delayed: FxHashMap<u32, Option<Delayed>>,
    pub(super) level_assignments: FxHashMap<u32, Option<Level>>,
    pub(super) level_depths: FxHashMap<u32, u32>,
}

impl Bindings {
    fn apply(&mut self, m: &Meta, change: &Change) {
        match *change {
            Change::Assignment(i, value) => { self.assignments.insert(i, value); }
            Change::LevelAssignment(i, value) => { self.level_assignments.insert(i, value); }
            Change::Delayed(i, ref value) => { self.delayed.insert(i, value.clone()); }
            Change::Kind(i, kind) => self.decls.entry(i).or_insert_with(|| m.mdecl(i).clone()).kind = kind,
            Change::UserName(i, name) => self.decls.entry(i).or_insert_with(|| m.mdecl(i).clone()).user_name = name,
            Change::Decl(i, ref decl) => { self.decls.insert(i, (**decl).clone()); }
            Change::LevelDepth(i, depth) => { self.level_depths.insert(i, depth); }
        }
    }
}
