//! Native declarations and assignments reachable from expressions in a local context.
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::level::{LNode, Level};
use crate::name::Name;
use im::ordmap::DiffItem;
use super::{Ctx, Delayed, MVarDecl, Meta, diagnostic_state::{Bindings, History as VersionHistory, Indexed, Variable, Version}};
pub(crate) use super::diagnostic_state::Variable as Reference;
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use std::{collections::{BTreeMap, BTreeSet}, rc::Rc};

/// What terms reach.
pub(crate) struct Reach {
    pub exprs: FxHashSet<u32>,
    pub levels: FxHashSet<u32>,
    /// The local contexts that were searched.
    pub contexts: FxHashSet<u32>,
}

/// What `roots` and the values of `fresh` reach, without the metavariables that `include` leaves out, the local contexts
/// that are `covered`, and what only they reach.
pub(crate) fn reachable<C: Core>(
    m: &mut C, roots: Vec<Expr>, fresh: &[u32], include: impl Fn(u32) -> bool, covered: impl Fn(Ctx) -> bool,
) -> Reach {
    reachable_at(m, roots, fresh, |var| match var {
        Variable::Expr(i) => include(i),
        Variable::Level(_) => true,
    }, covered, None)
}

/// The engine's state at some time, to tell later what changed since.
#[derive(Clone)]
pub(crate) struct StateMark {
    root_state_id: u64,
    version: Version,
    /// The history and epoch of the undone variables and universe variables.
    undone: [(u64, u64); 2],
    /// How many variables and universe variables there were, those undone included.
    made: [u32; 2],
    local_edits: u64,
    user_names: super::MVarNames,
}

/// The variables whose bindings can have changed since a [`StateMark`]: those written, and of the variables and the
/// universe variables each all from a lowest one on, which were undone or brought back.
pub(crate) struct Changed {
    pub written: Vec<Reference>,
    /// Those of them whose declarations were written.
    pub declarations: Vec<Reference>,
    pub undone_from: [Option<u32>; 2],
    /// How many variables and universe variables there were at the mark, those undone included.
    pub made: [u32; 2],
    /// The user names that mean another variable, or none or one where it was the other way.
    pub names: Vec<Name>,
}

impl StateMark {
    pub(crate) fn now(m: &mut Meta) -> Self {
        m.materialize_lazy_mvar_tys();
        let trail = m.trail.len();
        Self { root_state_id: m.root_state_id(), version: m.diagnostic_versions.capture(trail),
            undone: [&m.undone.0, &m.undone.1].map(|undone| (undone.history(), undone.epoch())),
            made: [m.mvars.len() as u32, m.lmvars.len() as u32], local_edits: m.local_edits, user_names: m.user_names.clone() }
    }

    /// None when the engine's state doesn't come from this one, or when a local was changed in place since, which any
    /// goal's context can have.
    pub(crate) fn changed(&self, m: &mut Meta) -> Option<Changed> {
        m.materialize_lazy_mvar_tys();
        let undone = [&m.undone.0, &m.undone.1];
        if self.root_state_id != m.root_state_id() || self.local_edits != m.local_edits || undone.iter().zip(&self.undone).any(|(now, then)| now.history() != then.0) { return None; }
        let undone_from = [0, 1].map(|k| undone[k].low_since(self.undone[k].1));
        let trail = m.trail.len();
        let now = m.diagnostic_versions.capture(trail);
        let names = if self.user_names.ptr_eq(&m.user_names) { Vec::new() } else {
            self.user_names.diff(&m.user_names).map(|change| match change {
                DiffItem::Add(&name, _) | DiffItem::Remove(&name, _) | DiffItem::Update { new: (&name, _), .. } => name,
            }).collect()
        };
        let (written, declarations) = self.version.changes_between(&now, m);
        Some(Changed { written, declarations, undone_from, made: self.made, names })
    }
}

fn reachable_at<C: Core>(
    m: &mut C, roots: Vec<Expr>, fresh: &[u32], include: impl Fn(Variable) -> bool,
    covered: impl Fn(Ctx) -> bool, bindings: Option<&Bindings>,
) -> Reach {
    let mut stack = roots;
    let mut out = FxHashSet::default();
    let mut levels = Vec::new();
    // Declared metavariables' types and contexts are already in the Lean state. Only new assignments can
    // introduce further declarations through them.
    for &i in fresh {
        stack.extend(m.assignment(i));
        if let Some(p) = m.delayed(i).map(|d| d.pending) { stack.push(m.st().mvar(p)); }
    }
    let mut seen = FxHashSet::default();
    let mut ctxs = FxHashSet::default();
    while let Some(e) = stack.pop() {
        if !m.st_ref().ex.has_any_mvar(e) || !seen.insert(e) {
            continue;
        }
        match m.st_ref().get(e) {
            E::MVar(j) => {
                let variable = Variable::Expr(j);
                if !include(variable) { continue; }
                let decl = bindings.and_then(|b| b.decls.get(&j)).unwrap_or_else(|| m.mdecl(j));
                // Write-back exports declarations. A frozen reader also needs
                // assignments of names with no declaration in its snapshot.
                if (decl.declared() || bindings.is_some()) && out.insert(j) {
                    if decl.declared() {
                        stack.push(decl.ty);
                        context_roots(m, decl.lctx, &covered, &mut ctxs, &mut stack);
                    }
                    if let Some(v) = bindings.and_then(|b| b.assignments.get(&j)).copied().unwrap_or_else(|| m.assignment(j)) {
                        stack.push(v);
                    }
                    if let Some(p) = bindings.and_then(|b| b.delayed.get(&j)).map_or_else(|| m.delayed(j), Option::as_ref).map(|d| d.pending) {
                        let pe = m.st().mvar(p);
                        stack.push(pe);
                    }
                }
            }
            E::Sort(l) => levels.push(l),
            E::Const(_, us) => levels.extend_from_slice(m.st_ref().lv.list_get(us)),
            E::App(f, x) => stack.extend([f, x]),
            E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => stack.extend([d, b]),
            E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
            E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
            _ => {}
        }
    }
    let mut universe = FxHashSet::default();
    let mut seen_levels = FxHashSet::default();
    while let Some(l) = levels.pop() {
        if !m.st_ref().lv.has_mvar(l) || !seen_levels.insert(l) { continue; }
        match m.st_ref().lv.get(l) {
            LNode::MVar(i) => {
                let variable = Variable::Level(i);
                if !include(variable) { continue; }
                universe.insert(i);
                levels.extend(bindings.and_then(|b| b.level_assignments.get(&i)).copied().unwrap_or_else(|| m.lassignment(i)));
            }
            LNode::Succ(l) => levels.push(l),
            LNode::Max(a, b) | LNode::IMax(a, b) => levels.extend([a, b]),
            _ => {}
        }
    }
    Reach { exprs: out, levels: universe, contexts: ctxs }
}

fn context_roots(m: &impl Core, mut c: Ctx, covered: &impl Fn(Ctx) -> bool, seen: &mut FxHashSet<u32>, out: &mut Vec<Expr>) {
    while !covered(c) && seen.insert(c.0) {
        let Some((prev, x)) = m.ctx_tail(c) else { break; };
        let d = m.fdecl(x);
        out.push(d.ty);
        out.extend(d.val);
        c = prev;
    }
}

/// A tactic state's engine bindings. A retained bookmark follows the state's branch when the engine rolls back.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct TacticVersion {
    /// The caller can still hold older handles, but its assignments are not this declaration's.
    owner: usize,
    depth: u32,
    level_assign_depth: u32,
    version: Version,
    exprs: u32,
    levels: u32,
}

impl TacticVersion {
    pub(crate) fn order(&self) -> (u32, u32, usize) {
        (self.exprs, self.levels, self.version.trail_position())
    }

    pub(crate) fn capture(m: &mut Meta) -> Self {
        m.materialize_lazy_mvar_tys();
        Self { owner: m.tactic_owner(), depth: m.depth, level_assign_depth: m.level_assign_depth,
            version: m.diagnostic_versions.capture(m.trail.len()),
            exprs: m.mvars.len() as u32, levels: m.lmvars.len() as u32 }
    }

    /// Bring `history` to this version: the bindings that `roots` and `locals` reach in it, with those that the versions
    /// before it reached. What changed in them is all there is to do for a version, and all it returns.
    pub(crate) fn project(&self, m: &mut Meta, history: &mut History, roots: &[Expr], locals: &[Ctx]) -> TacticChanges {
        let History { versions, dependencies, reached } = history;
        let (mut current, mut changes) = match reached.take() {
            Some(known) if known.owner == self.owner && known.root_state_id == m.root_state_id() && !known.foreign_use => (known, Changes::default()),
            known => Reached::after(m, self, known, Changes::default()),
        };
        current.move_to(self, m, versions, dependencies, &mut changes);
        if current.foreign_use {
            (current, changes) = Reached::after(m, self, Some(current), changes);
            current.move_to(self, m, versions, dependencies, &mut changes);
        }
        for &e in roots {
            current.walk.term(dependencies, m, e);
        }
        for &c in locals {
            current.walk.local(dependencies, m, c);
        }
        if !current.walk.pending.is_empty() {
            let indexed = self.version.indexed(m, versions);
            current.read_pending(self, m, &indexed, dependencies, &mut changes);
        }
        let changes = TacticChanges {
            depth: self.depth, level_assign_depth: self.level_assign_depth,
            exprs: differences(changes.exprs, |i| current.exprs.get(i).cloned()),
            levels: differences(changes.levels, |i| current.levels.get(i).copied()),
            fvar_assignments: differences(changes.fvar_assignments, |i| current.fvar_assignments.get(i).copied()),
        };
        *reached = Some(current);
        changes
    }
}

/// A variable with its bindings in the last state and in this one.
pub(crate) type Difference<T> = (u32, Option<T>, Option<T>);

/// What is different in a tactic state from the one projected before it, in the order of the variables.
#[derive(Default)]
pub(crate) struct TacticChanges {
    pub depth: u32,
    pub level_assign_depth: u32,
    pub exprs: Vec<Difference<Rc<ExprBinding>>>,
    pub levels: Vec<Difference<LevelBinding>>,
    /// The declaration's assignments that mention local variables, of the metavariables that nothing reaches.
    pub fvar_assignments: Vec<Difference<Expr>>,
}

/// The bindings that were replaced on the way to a state, a variable's first one before the later ones.
#[derive(Default)]
struct Changes {
    exprs: Vec<(u32, Option<Rc<ExprBinding>>)>,
    levels: Vec<(u32, Option<LevelBinding>)>,
    fvar_assignments: Vec<(u32, Option<Expr>)>,
}

fn differences<T: PartialEq>(mut replaced: Vec<(u32, Option<T>)>, now: impl Fn(&u32) -> Option<T>) -> Vec<Difference<T>> {
    replaced.sort_by_key(|change| change.0);
    replaced.dedup_by_key(|change| change.0);
    replaced.into_iter().map(|(i, old)| { let new = now(&i); (i, old, new) }).filter(|(_, old, new)| old != new).collect()
}

/// A metavariable's declaration, assignment and delayed assignment.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct ExprBinding {
    pub decl: MVarDecl,
    pub value: Option<Expr>,
    pub delayed: Option<Delayed>,
}

/// A universe metavariable's depth and assignment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LevelBinding {
    pub depth: u32,
    pub value: Option<Level>,
}

#[derive(Default)]
pub(crate) struct History {
    versions: VersionHistory,
    dependencies: Dependencies,
    reached: Option<Reached>,
}

impl History {
    /// Forget what earlier versions reached: the next one has only what its own roots reach, and returns all of it.
    pub(crate) fn restart(&mut self) {
        self.reached = None;
    }

    pub(crate) fn term_references(&mut self, m: &impl Core, e: Expr) -> &[Reference] {
        self.dependencies.term(m, e)
    }

    pub(crate) fn level_references(&mut self, m: &impl Core, l: Level) -> &[Reference] {
        self.dependencies.level(m, l)
    }
}

/// The variables that one of a declaration's projected versions reached, with their bindings in the last of these. They
/// are closed under references: whatever a binding mentions is among them, or in `later`.
struct Reached {
    owner: usize,
    root_state_id: u64,
    version: Version,
    exprs: BTreeMap<u32, Rc<ExprBinding>>,
    levels: BTreeMap<u32, LevelBinding>,
    /// The unused-variables linter reads `ti.mctxAfter.eAssignment` across all tactic states, including assignments from
    /// implicit arguments in the declaration header that no tactic goal reaches: these, as `exprs` has the others. A
    /// forwarded declaration starts a fresh Meta state in Lean: these are its own alone, while roots can still refer to
    /// the caller's variables.
    fvar_assignments: FxHashMap<u32, Expr>,
    /// Reached variables that the last version does not have yet.
    later: (BTreeSet<u32>, BTreeSet<u32>),
    walk: ReferenceWalk,
    /// Whether a variable of another declaration is among them with an assignment that mentions local variables, in
    /// which the unused-variables linter finds their uses. Only the states whose own roots reach it may have it, so the
    /// next one starts afresh.
    foreign_use: bool,
    /// The bindings read so far.
    #[cfg(test)]
    reads: usize,
}

impl Reached {
    /// Nothing reached yet, at the engine's current state, for a first move to `version`; what `known` had is gone.
    fn after(m: &mut Meta, to: &TacticVersion, known: Option<Self>, mut changes: Changes) -> (Self, Changes) {
        if let Some(known) = known {
            changes.exprs.extend(known.exprs.into_iter().map(|(i, b)| (i, Some(b))));
            changes.levels.extend(known.levels.into_iter().map(|(i, b)| (i, Some(b))));
            changes.fvar_assignments.extend(known.fvar_assignments.into_iter().map(|(i, e)| (i, Some(e))));
        }
        let owner = to.owner;
        let trail = m.trail.len();
        let version = m.diagnostic_versions.capture(trail);
        let start = m.tactic_start(owner);
        let fvar_assignments: FxHashMap<u32, Expr> = m.massign.iter().enumerate().take(to.exprs as usize).skip(start as usize).filter_map(|(i, &value)| {
            let i = i as u32;
            value.filter(|&e| m.st.ex.has_fvar(e) && m.tactic_owns(owner, i)).map(|e| (i, e))
        }).collect();
        changes.fvar_assignments.extend(fvar_assignments.keys().map(|&i| (i, None)));
        (Self {
            owner, root_state_id: m.root_state_id(), version, fvar_assignments,
            exprs: Default::default(), levels: Default::default(), later: Default::default(), walk: Default::default(), foreign_use: false,
            #[cfg(test)]
            reads: 0,
        }, changes)
    }

    /// Continue at version `to`.
    fn move_to(&mut self, to: &TacticVersion, m: &Meta, versions: &mut VersionHistory, dependencies: &mut Dependencies, changes: &mut Changes) {
        while let Some(last) = self.exprs.last_entry() && *last.key() >= to.exprs {
            let (i, old) = last.remove_entry();
            changes.exprs.push((i, Some(old)));
            self.later.0.insert(i);
        }
        while let Some(last) = self.levels.last_entry() && *last.key() >= to.levels {
            let (i, old) = last.remove_entry();
            changes.levels.push((i, Some(old)));
            self.later.1.insert(i);
        }
        while let Some(&i) = self.later.0.first() && i < to.exprs {
            self.later.0.pop_first();
            self.walk.pending.push(Variable::Expr(i));
        }
        while let Some(&i) = self.later.1.first() && i < to.levels {
            self.later.1.pop_first();
            self.walk.pending.push(Variable::Level(i));
        }
        if self.version == to.version { return; }
        let written = self.version.written_between(&to.version, m);
        self.version = to.version.clone();
        if written.is_empty() && self.walk.pending.is_empty() { return; }
        let indexed = to.version.indexed(m, versions);
        for variable in written {
            match variable {
                Variable::Expr(i) if self.exprs.contains_key(&i) => self.read_expr(i, m, &indexed, dependencies, changes),
                // Not assigned yet at `to`.
                Variable::Expr(i) if i >= to.exprs => self.use_locals(i, None, changes),
                Variable::Expr(i) if m.tactic_owns(self.owner, i) => {
                    let value = indexed.assignment(m, i).filter(|&e| m.st.ex.has_fvar(e));
                    self.use_locals(i, value, changes);
                }
                Variable::Expr(_) => {}
                Variable::Level(i) => if self.levels.contains_key(&i) { self.read_level(i, m, &indexed, dependencies, changes); },
            }
        }
        self.read_pending(to, m, &indexed, dependencies, changes);
    }

    /// Set the assignment with local variables of metavariable `i`, which nothing reaches.
    fn use_locals(&mut self, i: u32, value: Option<Expr>, changes: &mut Changes) {
        let old = match value {
            Some(e) => self.fvar_assignments.insert(i, e),
            None => self.fvar_assignments.remove(&i),
        };
        if old != value { changes.fvar_assignments.push((i, old)); }
    }

    fn read_pending(&mut self, at: &TacticVersion, m: &Meta, indexed: &Indexed<'_>, dependencies: &mut Dependencies, changes: &mut Changes) {
        while let Some(variable) = self.walk.pending.pop() {
            match variable {
                Variable::Expr(i) if i < at.exprs => self.read_expr(i, m, indexed, dependencies, changes),
                Variable::Level(i) if i < at.levels => self.read_level(i, m, indexed, dependencies, changes),
                Variable::Expr(i) => { self.later.0.insert(i); }
                Variable::Level(i) => { self.later.1.insert(i); }
            }
        }
    }

    /// Take in the binding of metavariable `i`, and what it mentions.
    fn read_expr(&mut self, i: u32, m: &Meta, indexed: &Indexed<'_>, dependencies: &mut Dependencies, changes: &mut Changes) {
        #[cfg(test)]
        { self.reads += 1; }
        let (decl, value, delayed) = indexed.expr(m, i);
        let binding = ExprBinding { decl, value, delayed };
        if self.exprs.get(&i).is_some_and(|known| **known == binding) { return; }
        self.foreign_use |= value.is_some_and(|e| m.st.ex.has_fvar(e)) && !m.tactic_owns(self.owner, i);
        if binding.decl.declared() {
            self.walk.term(dependencies, m, binding.decl.ty);
            self.walk.local(dependencies, m, binding.decl.lctx);
        }
        if let Some(e) = value { self.walk.term(dependencies, m, e); }
        if let Some(d) = &binding.delayed { self.walk.push(Variable::Expr(d.pending)); }
        let old = self.exprs.insert(i, Rc::new(binding));
        if old.is_none() { self.use_locals(i, None, changes); }
        changes.exprs.push((i, old));
    }

    /// Take in the binding of universe metavariable `i`, and what it mentions.
    fn read_level(&mut self, i: u32, m: &Meta, indexed: &Indexed<'_>, dependencies: &mut Dependencies, changes: &mut Changes) {
        let (depth, value) = indexed.level(m, i);
        let binding = LevelBinding { depth, value };
        if self.levels.get(&i) == Some(&binding) { return; }
        if let Some(l) = value { self.walk.extend(dependencies.level(m, l)); }
        changes.levels.push((i, self.levels.insert(i, binding)));
    }
}

type Variables = SmallVec<[Variable; 4]>;

/// Raw terms are immutable within a conversion. Every projection can use their direct references
/// while resolving the bindings for those references in its own version.
#[derive(Default)]
struct Dependencies {
    terms: FxHashMap<Expr, Variables>,
    levels: FxHashMap<Level, Variables>,
    locals: Vec<Option<LocalDependencies>>,
}

struct LocalDependencies {
    parent: Ctx,
    variables: Variables,
}

/// What was visited so far, and the variables among it that are still to be read.
#[derive(Default)]
struct ReferenceWalk {
    pending: Vec<Variable>,
    terms: FxHashSet<Expr>,
    locals: Visits,
    exprs: Visits,
    levels: Visits,
}

impl ReferenceWalk {
    fn term(&mut self, dependencies: &mut Dependencies, m: &Meta, e: Expr) {
        if m.st_ref().ex.has_any_mvar(e) && self.terms.insert(e) {
            self.extend(dependencies.term(m, e));
        }
    }

    fn push(&mut self, variable: Variable) {
        let new = match variable {
            Variable::Expr(i) => self.exprs.insert(i),
            Variable::Level(i) => self.levels.insert(i),
        };
        if new { self.pending.push(variable); }
    }

    fn extend(&mut self, variables: &[Variable]) {
        for &variable in variables { self.push(variable); }
    }

    fn local(&mut self, dependencies: &mut Dependencies, m: &Meta, mut c: Ctx) {
        while c.0 != 0 && self.locals.insert(c.0) {
            let Some(local) = dependencies.local(m, c) else { break; };
            self.extend(&local.variables);
            c = local.parent;
        }
    }
}

/// The visited entries of an arena.
#[derive(Default)]
struct Visits(Vec<bool>);

impl Visits {
    fn insert(&mut self, id: u32) -> bool {
        let i = id as usize;
        if i >= self.0.len() { self.0.resize(i + 1, false); }
        !std::mem::replace(&mut self.0[i], true)
    }
}

impl Dependencies {
    fn local(&mut self, m: &Meta, c: Ctx) -> Option<&LocalDependencies> {
        let i = c.0 as usize;
        if i >= self.locals.len() { self.locals.resize_with(i + 1, || None); }
        if self.locals[i].is_none() {
            let (parent, x) = m.ctx_tail(c)?;
            let d = m.fdecl(x);
            let mut variables = Variables::from_slice(self.term(m, d.ty));
            if let Some(value) = d.val { variables.extend_from_slice(self.term(m, value)); }
            self.locals[i] = Some(LocalDependencies { parent, variables });
        }
        self.locals[i].as_ref()
    }

    fn term(&mut self, m: &impl Core, e: Expr) -> &[Variable] {
        if !m.st_ref().ex.has_any_mvar(e) { return &[]; }
        if let E::MVar(i) = m.st_ref().get(e) {
            return self.terms.entry(e).or_insert_with(|| smallvec::smallvec![Variable::Expr(i)]);
        }
        if self.terms.contains_key(&e) {
            return &self.terms[&e];
        }
        let mut todo = SmallVec::<[Expr; 16]>::from_slice(&[e]);
        let mut seen = FxHashSet::default();
        let mut vars = Variables::new();
        while let Some(sub) = todo.pop() {
            if !m.st_ref().ex.has_any_mvar(sub) || !seen.insert(sub) { continue; }
            if let Some(cached) = self.terms.get(&sub) {
                vars.extend_from_slice(cached);
                continue;
            }
            match m.st_ref().get(sub) {
                    E::MVar(i) => vars.push(Variable::Expr(i)),
                    E::Sort(l) => vars.extend_from_slice(Self::level_in(m, &mut self.levels, l)),
                    E::Const(_, us) => {
                        for &l in m.st_ref().lv.list_get(us) {
                            vars.extend_from_slice(Self::level_in(m, &mut self.levels, l));
                        }
                    }
                    E::App(f, x) => todo.extend([f, x]),
                    E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => todo.extend([d, b]),
                    E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                    E::Proj(_, _, x) | E::MData(_, x) => todo.push(x),
                    _ => {}
                }
            }
        vars.sort_unstable();
        vars.dedup();
        self.terms.entry(e).or_insert(vars)
    }

    fn level(&mut self, m: &impl Core, l: Level) -> &[Variable] {
        Self::level_in(m, &mut self.levels, l)
    }

    fn level_in<'a>(m: &impl Core, cache: &'a mut FxHashMap<Level, Variables>, l: Level) -> &'a [Variable] {
        if !m.st_ref().lv.has_mvar(l) { return &[]; }
        cache.entry(l).or_insert_with(|| {
            let mut todo = SmallVec::<[Level; 8]>::from_slice(&[l]);
            let mut seen = FxHashSet::default();
            let mut vars = Variables::new();
            while let Some(l) = todo.pop() {
                if !m.st_ref().lv.has_mvar(l) || !seen.insert(l) { continue; }
                match m.st_ref().lv.get(l) {
                    LNode::MVar(i) => vars.push(Variable::Level(i)),
                    LNode::Succ(l) => todo.push(l),
                    LNode::Max(a, b) | LNode::IMax(a, b) => todo.extend([a, b]),
                    _ => {}
                }
            }
            vars
        })
    }

}

/// A metavariable: its ID, declaration, assignment and delayed assignment.
pub(crate) type ExprVariable = (u32, MVarDecl, Option<Expr>, Option<Delayed>);
/// A universe metavariable: its ID, depth and assignment.
pub(crate) type LevelVariable = (u32, u32, Option<Level>);

#[derive(Default, PartialEq, Eq)]
pub(crate) struct Metavariables {
    pub depth: u32,
    pub level_assign_depth: u32,
    pub exprs: Vec<ExprVariable>,
    pub levels: Vec<LevelVariable>,
}

impl Metavariables {
    fn from_bindings(m: &Meta, depth: u32, level_assign_depth: u32, mut bindings: Bindings, exprs: FxHashSet<u32>, levels: FxHashSet<u32>) -> Self {
        let mut exprs: Vec<_> = exprs.into_iter().map(|i| {
            let decl = bindings.decls.remove(&i).unwrap_or_else(|| m.mdecl(i).clone());
            let value = bindings.assignments.remove(&i).unwrap_or_else(|| m.assignment(i));
            let delayed = bindings.delayed.remove(&i).unwrap_or_else(|| Core::delayed(m, i).cloned());
            (i, decl, value, delayed)
        }).collect();
        let mut levels: Vec<_> = levels.into_iter().map(|i| {
            let depth = bindings.level_depths.remove(&i).unwrap_or_else(|| m.lmvar_depth(i));
            let value = bindings.level_assignments.remove(&i).unwrap_or_else(|| m.lassignment(i));
            (i, depth, value)
        }).collect();
        exprs.sort_unstable_by_key(|d| d.0);
        levels.sort_unstable_by_key(|d| d.0);
        Self { depth, level_assign_depth, exprs, levels }
    }
}

/// The parts of a native reader that a diagnostic names. The local telescope and term
/// handles are shared within a declaration. The context version holds both sides of any
/// rollback that crosses it.
pub struct DiagnosticReader {
    local: Ctx,
    depth: u32,
    level_assign_depth: u32,
    config: u64,
    version: Version,
    auxiliary: super::aux::DiagnosticView,
    matchers: crate::info::MatcherMap,
    exporting: bool,
    module: bool,
}

impl DiagnosticReader {
    pub(crate) fn capture(m: &mut Meta) -> Self {
        m.materialize_lazy_mvar_tys();
        Self {
            local: m.lctx,
            depth: m.depth, level_assign_depth: m.level_assign_depth,
            config: Core::meta_config_key(m),
            version: m.diagnostic_versions.capture(m.trail.len()),
            auxiliary: m.aux.diagnostic_view(),
            matchers: m.info.matchers.clone(),
            exporting: m.exported_lookup,
            module: m.is_export_module(),
        }
    }

    pub(crate) fn project(&self, m: &mut Meta, roots: &[Expr]) -> DiagnosticContext {
        let bindings = self.version.bindings(m);
        let mut roots = roots.to_vec();
        for x in m.ctx_fvars(self.local) {
            let decl = m.fdecl(x);
            roots.push(decl.ty);
            roots.extend(decl.val);
        }
        let Reach { exprs, levels, .. } = reachable_at(m, roots, &[], |_| true, |_| false, Some(&bindings));
        let variables = Metavariables::from_bindings(m, self.depth, self.level_assign_depth, bindings, exprs, levels);
        let mut seen = FxHashSet::default();
        let auxiliary = self.auxiliary.iter().rev().filter(|entry| seen.insert(entry.constant.name)).filter_map(|entry| {
            let constant = entry.get(self.exporting)?.clone();
            let export = match (self.module, entry.exported, constant.has_value()) {
                (false, _, _) => crate::modules::Exported::AsIs,
                (true, crate::modules::Exported::Axiom, false) => crate::modules::Exported::AsIs,
                (_, export, _) => export,
            };
            Some(DiagnosticAuxiliary { matcher: self.matchers.get(&constant.name).map(|m| m.to_owned()), constant, export })
        }).collect();
        DiagnosticContext { local: self.local, variables, config: self.config, auxiliary }
    }
}

pub(crate) struct DiagnosticAuxiliary {
    pub constant: crate::env::Const,
    pub export: crate::modules::Exported,
    pub matcher: Option<crate::info::MatcherInfo>,
}

/// A pure Meta exception leaves the inference telescope before the elaborator can capture
/// its Lean reader. Keep the exception's local context and the bindings it could observe.
pub struct DiagnosticContext {
    pub local: Ctx,
    pub(crate) variables: Metavariables,
    pub config: u64,
    pub(crate) auxiliary: Vec<DiagnosticAuxiliary>,
}

impl super::Meta {
    /// The message composed of `parts`, captured at the exception for the elaborator to render.
    pub(crate) fn message_from_parts(&mut self, parts: Vec<super::msg_data::MsgData>) -> super::ErrMsg {
        let data = super::msg_data::MsgData::Compose(parts);
        let mut text = String::new();
        data.render(&mut |e| crate::pp::pp(&*self, e, 8), &self.st, &mut text);
        let msg = super::Msg::Data { data: std::rc::Rc::new(data), context: Vec::new() };
        let ctx = DiagnosticReader::capture(self);
        let data = crate::elab::lean_meta::StructuredMessage::native(ctx, msg);
        super::ErrMsg::from(text).with_structure(data)
    }
}

#[cfg(test)]
mod tests {
    /// The bindings that a history has after a projection.
    #[derive(Default, Clone, PartialEq, Debug)]
    struct State {
        exprs: BTreeMap<u32, Rc<ExprBinding>>,
        levels: BTreeMap<u32, LevelBinding>,
        fvar_assignments: BTreeMap<u32, Expr>,
    }

    impl State {
        fn of(history: &History) -> Self {
            let known = history.reached.as_ref().unwrap();
            let fvar_assignments = known.fvar_assignments.iter().map(|(&i, &e)| (i, e)).collect();
            Self { exprs: known.exprs.clone(), levels: known.levels.clone(), fvar_assignments }
        }

        fn change(&mut self, changes: TacticChanges) {
            fn apply<T: PartialEq + std::fmt::Debug>(state: &mut BTreeMap<u32, T>, changes: Vec<Difference<T>>) {
                for (i, old, new) in changes {
                    assert_ne!(old, new);
                    assert_eq!(match new { Some(new) => state.insert(i, new), None => state.remove(&i) }, old, "variable {i}");
                }
            }
            apply(&mut self.exprs, changes.exprs);
            apply(&mut self.levels, changes.levels);
            apply(&mut self.fvar_assignments, changes.fvar_assignments);
        }
    }

    fn state(version: &TacticVersion, m: &mut Meta, history: &mut History, roots: &[Expr]) -> State {
        version.project(m, history, roots, &[]);
        State::of(history)
    }

    #[test]
    fn resumed_tactics_exclude_nested_assignments_even_after_rollback() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let prop = m.st.prop();
        let local = m.push_local_raw(crate::name::Name::ANON, prop, None, crate::expr::BI::Default);
        let fresh = |m: &mut Meta| {
            let e = m.new_mvar(prop, MKind::Natural);
            let E::MVar(id) = m.st.get(e) else { unreachable!() };
            m.assign(id, local);
            id
        };
        let first = fresh(&mut m);
        let before = TacticVersion::capture(&mut m);
        let branch = m.save();
        let outer = m.enter_tactic_scope();
        let child = fresh(&mut m);
        let inner = TacticVersion::capture(&mut m);
        m.leave_tactic_scope(outer);
        let last = fresh(&mut m);
        let resumed = TacticVersion::capture(&mut m);
        let mut history = History::default();
        let ids = |m: &mut Meta, history: &mut History, v: &TacticVersion| {
            state(v, m, history, &[]).fvar_assignments.keys().copied().collect::<Vec<_>>()
        };
        assert_eq!(ids(&mut m, &mut history, &resumed), vec![first, last]);
        m.restore(branch);
        assert_eq!(ids(&mut m, &mut history, &inner), vec![child]);
        assert_eq!(ids(&mut m, &mut history, &before), vec![first]);
        assert_eq!(ids(&mut m, &mut history, &resumed), vec![first, last]);
    }

    use super::*;
    use crate::{env::{Env, Store}, meta::MKind};

    #[test]
    fn tactic_projections_follow_their_branches() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let prop = m.st.prop();
        let u = m.new_lmvar();
        let LNode::MVar(level) = m.st.lv.get(u) else { unreachable!() };
        let sort = m.st.sort(u);
        let value = m.new_mvar(sort, MKind::Natural);
        let E::MVar(id) = m.st.get(value) else { unreachable!() };
        let delayed = m.new_mvar(sort, MKind::SyntheticOpaque);
        let E::MVar(delayed_id) = m.st.get(delayed) else { unreachable!() };
        let before = TacticVersion::capture(&mut m);
        let branch = m.save();
        let one = m.st.lv.succ(Level(0));
        m.lassign_set(level, one);
        m.assign(id, prop);
        m.assign_delayed(delayed_id, vec![], id);
        let after = TacticVersion::capture(&mut m);
        m.restore(branch);
        m.lassign_set(level, Level(0));
        m.set_kind(id, MKind::Synthetic);
        let sibling = TacticVersion::capture(&mut m);

        let mut history = History::default();
        let mut project = |version: &TacticVersion| state(version, &mut m, &mut history, &[value, delayed]);
        let sibling = project(&sibling);
        assert_eq!(sibling.levels[&level].value, Some(Level(0)));
        assert_eq!(sibling.exprs[&id].decl.kind, MKind::Synthetic);
        assert!(sibling.exprs[&id].value.is_none());
        assert!(sibling.exprs[&delayed_id].delayed.is_none());
        let after = project(&after);
        assert_eq!(after.levels[&level].value, Some(one));
        assert_eq!(after.exprs[&id].decl.kind, MKind::Natural);
        assert_eq!(after.exprs[&id].value, Some(prop));
        assert_eq!(after.exprs[&delayed_id].delayed.as_ref().unwrap().pending, id);
        let before = project(&before);
        assert!(before.levels[&level].value.is_none());
        assert_eq!(before.exprs[&id].decl.kind, MKind::Natural);
        assert!(before.exprs[&id].value.is_none());
        assert!(before.exprs[&delayed_id].delayed.is_none());
    }

    #[test]
    fn forwarded_tactic_info_keeps_header_assignments_and_earlier_roots() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let prop = m.st.prop();
        let local = m.push_local_raw(crate::name::Name::ANON, prop, None, crate::expr::BI::Default);
        let old = m.new_mvar(prop, MKind::Natural);
        let E::MVar(id) = m.st.get(old) else { unreachable!() };
        m.assign(id, local);
        let earlier = TacticVersion::capture(&mut m);
        m.reset_settings();
        let child = m.push_local_raw(crate::name::Name::ANON, prop, None, crate::expr::BI::Default);
        let header = m.new_mvar(prop, MKind::Natural);
        let E::MVar(h) = m.st.get(header) else { unreachable!() };
        let branch = m.save();
        m.assign(h, child);
        let inner = TacticVersion::capture(&mut m);
        m.restore(branch);
        let later = TacticVersion::capture(&mut m);
        let mut history = History::default();
        let p = state(&inner, &mut m, &mut history, &[old]);
        assert_eq!(p.exprs[&id].value, Some(local));
        assert_eq!(p.fvar_assignments.get(&h), Some(&child));
        assert_eq!(p.fvar_assignments.get(&id), None);
        assert!(state(&later, &mut m, &mut history, &[]).fvar_assignments.is_empty());
        assert_eq!(state(&earlier, &mut m, &mut history, &[]).fvar_assignments.get(&id), Some(&local));
        assert_eq!(state(&inner, &mut m, &mut history, &[]).fvar_assignments.get(&h), Some(&child));
    }

    #[test]
    fn tactic_projections_retain_local_assignments_across_restore() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let prop = m.st.prop();
        let local1 = m.push_local_raw(crate::name::Name::ANON, prop, None, crate::expr::BI::Default);
        let local2 = m.push_local_raw(crate::name::Name::ANON, prop, None, crate::expr::BI::Default);
        let goal = m.new_mvar(prop, MKind::Natural);
        let E::MVar(id) = m.st.get(goal) else { unreachable!() };
        let live_goal = m.new_mvar(prop, MKind::Natural);
        let E::MVar(live_id) = m.st.get(live_goal) else { unreachable!() };
        let initial = TacticVersion::capture(&mut m);
        m.assign(live_id, local1);
        let live_with_local1 = TacticVersion::capture(&mut m);
        let branch = m.save();
        m.assign(id, local1);
        let with_local = TacticVersion::capture(&mut m);
        m.assign(id, prop);
        let without_local = TacticVersion::capture(&mut m);
        m.restore(branch);
        let before = TacticVersion::capture(&mut m);
        m.set_assignment_opt(live_id, Some(local2));
        let live_with_local2 = TacticVersion::capture(&mut m);
        m.assign(live_id, prop);
        let live_without_local = TacticVersion::capture(&mut m);

        let mut history = History::default();
        let mut project = |version: &TacticVersion| state(version, &mut m, &mut history, &[]);
        // Unreachable local assignments stay out of `exprs` and appear in `fvar_assignments`.
        assert!(project(&initial).exprs.is_empty());
        assert!(project(&initial).fvar_assignments.is_empty());
        assert_eq!(project(&live_with_local1).fvar_assignments.get(&live_id), Some(&local1));
        assert_eq!(project(&before).fvar_assignments.get(&live_id), Some(&local1));
        assert_eq!(project(&before).fvar_assignments.get(&id), None);
        assert!(project(&with_local).exprs.is_empty());
        assert_eq!(project(&with_local).fvar_assignments.get(&id), Some(&local1));
        assert_eq!(project(&with_local).fvar_assignments.get(&live_id), Some(&local1));
        assert_eq!(project(&without_local).fvar_assignments.get(&id), None);
        assert_eq!(project(&without_local).fvar_assignments.get(&live_id), Some(&local1));
        // Step forward and backward across live versions as well.
        assert_eq!(project(&live_with_local2).fvar_assignments.get(&live_id), Some(&local2));
        assert!(project(&live_without_local).fvar_assignments.is_empty());
        assert_eq!(project(&live_with_local1).fvar_assignments.get(&live_id), Some(&local1));
        assert!(project(&initial).fvar_assignments.is_empty());
    }

    #[test]
    fn incremental_fvar_history_matches_fresh_and_shares_across_syncs() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let prop = m.st.prop();
        let local1 = m.push_local_raw(crate::name::Name::ANON, prop, None, crate::expr::BI::Default);
        let local2 = m.push_local_raw(crate::name::Name::ANON, prop, None, crate::expr::BI::Default);
        let mut ids = Vec::new();
        for _ in 0..8 {
            let mv = m.new_mvar(prop, MKind::Natural);
            let E::MVar(id) = m.st.get(mv) else { unreachable!() };
            ids.push(id);
        }

        let mut inc = History::default();
        let check_all = |m: &mut Meta, inc: &mut History, versions: &[TacticVersion]| {
            let mut fresh = History::default();
            for v in versions {
                let got = state(v, m, inc, &[]).fvar_assignments;
                let expected = state(v, m, &mut fresh, &[]).fvar_assignments;
                assert_eq!(got, expected);
            }
        };

        let mut versions = vec![TacticVersion::capture(&mut m)];
        m.assign(ids[0], local1);
        let v1 = TacticVersion::capture(&mut m);
        versions.push(v1.clone());
        let map_v1 = state(&v1, &mut m, &mut inc, &[]).fvar_assignments;
        assert_eq!(map_v1.get(&ids[0]), Some(&local1));

        // Assignments without local variables change nothing.
        m.assign(ids[1], prop);
        let one = m.st.lv.succ(Level(0));
        let sort1 = m.st.sort(one);
        m.assign(ids[1], sort1);
        let v2 = TacticVersion::capture(&mut m);
        versions.push(v2.clone());
        assert!(v2.project(&mut m, &mut inc, &[], &[]).fvar_assignments.is_empty());

        // Multiple mutations to the same mvar in one sync window (fvar -> fvar2 -> non-fvar, and non-fvar -> fvar).
        let cp1 = m.save();
        m.assign(ids[2], local1);
        let v_mid = TacticVersion::capture(&mut m);
        versions.push(v_mid);
        m.assign(ids[2], local2);
        m.reassign_pub(ids[2], prop);
        m.assign(ids[3], prop);
        m.assign(ids[3], local2);
        let v3 = TacticVersion::capture(&mut m);
        versions.push(v3);
        check_all(&mut m, &mut inc, &versions);

        // Shallow rollback, advance, then deeper rollback across already-synced prefix.
        let cp2 = m.save();
        m.assign(ids[4], local1);
        let p_branch = m.point();
        versions.push(TacticVersion::capture(&mut m));
        check_all(&mut m, &mut inc, &versions);

        m.restore(cp2);
        m.assign(ids[5], local2);
        versions.push(TacticVersion::capture(&mut m));
        check_all(&mut m, &mut inc, &versions);

        m.restore(cp1);
        m.assign(ids[2], local2);
        versions.push(TacticVersion::capture(&mut m));
        check_all(&mut m, &mut inc, &versions);

        // World switch via `goto_point` (rollback + replay) stays in sync.
        m.goto_point(&p_branch);
        versions.push(TacticVersion::capture(&mut m));
        check_all(&mut m, &mut inc, &versions);

        // External invalidation (`bump_epoch`) and full `reset` rebuild cleanly.
        m.bump_epoch();
        check_all(&mut m, &mut inc, &versions);

        m.reset();
        let prop = m.st.prop();
        let local3 = m.push_local_raw(crate::name::Name::ANON, prop, None, crate::expr::BI::Default);
        let mv = m.new_mvar(prop, MKind::Natural);
        let E::MVar(new_id) = m.st.get(mv) else { unreachable!() };
        m.assign(new_id, local3);
        let after_reset = TacticVersion::capture(&mut m);
        check_all(&mut m, &mut inc, &[after_reset]);
    }

    /// A step that adds a hypothesis, whose type mentions a variable of its own, reads as much after many steps as after
    /// a few, and its state shares the bindings of the one before.
    #[test]
    fn a_step_reads_what_it_changes() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let prop = m.st.prop();
        let mut goal = m.new_mvar(prop, MKind::SyntheticOpaque);
        let mut history = History::default();
        let mut reads = Vec::new();
        for _ in 0..400 {
            let ty = m.new_mvar(prop, MKind::Natural);
            let (E::MVar(t), E::MVar(g)) = (m.st.get(ty), m.st.get(goal)) else { unreachable!() };
            m.assign(t, prop);
            m.push_local_raw(crate::name::Name::ANON, ty, None, crate::expr::BI::Default);
            let next = m.new_mvar(prop, MKind::SyntheticOpaque);
            m.assign(g, next);
            let version = TacticVersion::capture(&mut m);
            let changes = version.project(&mut m, &mut history, &[goal, next], &[]);
            reads.push(history.reached.as_ref().unwrap().reads);
            assert!(changes.exprs.len() <= 3);
            goal = next;
        }
        assert_eq!(State::of(&history).exprs.len(), 801);
        assert!(reads.windows(2).skip(1).all(|w| w[1] - w[0] == reads[2] - reads[1]), "{reads:?}");
        assert!(reads[2] - reads[1] <= 4);
    }

    /// The variable of a nested declaration, reached while it was unassigned, is not in a later state of the outer one
    /// that doesn't reach it, once its assignment mentions a local variable.
    #[test]
    fn nested_assignments_are_only_in_states_that_reach_them() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let prop = m.st.prop();
        let local = m.push_local_raw(crate::name::Name::ANON, prop, None, crate::expr::BI::Default);
        let goal = m.new_mvar(prop, MKind::Natural);
        let outer = m.enter_tactic_scope();
        let nested = m.new_mvar(prop, MKind::Natural);
        let E::MVar(n) = m.st.get(nested) else { unreachable!() };
        m.leave_tactic_scope(outer);
        let before = TacticVersion::capture(&mut m);
        m.assign(n, local);
        let after = TacticVersion::capture(&mut m);
        let mut history = History::default();
        let mut project = |v: &TacticVersion, root| state(v, &mut m, &mut history, &[root]);
        assert_eq!(project(&before, nested).exprs[&n].value, None);
        let unrelated = project(&after, goal);
        assert!(!unrelated.exprs.contains_key(&n) && unrelated.fvar_assignments.is_empty());
        assert_eq!(project(&after, nested).exprs[&n].value, Some(local));
        // Nor does it stay for the next roots, of the same version or a later one.
        assert!(!project(&after, goal).exprs.contains_key(&n));
        assert_eq!(project(&after, nested).exprs[&n].value, Some(local));
        assert!(!project(&before, goal).exprs.contains_key(&n));
    }

    /// The other way round: a state of the nested declaration that doesn't reach the outer one's variable.
    #[test]
    fn outer_assignments_are_only_in_nested_states_that_reach_them() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let prop = m.st.prop();
        let local = m.push_local_raw(crate::name::Name::ANON, prop, None, crate::expr::BI::Default);
        let outer = m.new_mvar(prop, MKind::Natural);
        let E::MVar(o) = m.st.get(outer) else { unreachable!() };
        m.enter_tactic_scope();
        let goal = m.new_mvar(prop, MKind::Natural);
        let before = TacticVersion::capture(&mut m);
        m.assign(o, local);
        let after = TacticVersion::capture(&mut m);
        let mut history = History::default();
        let mut project = |v: &TacticVersion, root| state(v, &mut m, &mut history, &[root]);
        assert_eq!(project(&before, outer).exprs[&o].value, None);
        assert!(!project(&after, goal).exprs.contains_key(&o));
        assert_eq!(project(&after, outer).exprs[&o].value, Some(local));
        let unrelated = project(&after, goal);
        assert!(!unrelated.exprs.contains_key(&o) && unrelated.fvar_assignments.is_empty());
    }

    /// A variable that every step writes again is read by its first write after the version, not by all later ones,
    /// also in a branch that was rolled back.
    #[test]
    fn a_variable_written_often_is_read_once() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let prop = m.st.prop();
        let e = m.new_mvar(prop, MKind::Natural);
        let E::MVar(i) = m.st.get(e) else { unreachable!() };
        let branch = m.save();
        let values = [prop, e];
        let kinds = [MKind::Synthetic, MKind::Natural];
        let versions: Vec<_> = (0..400).map(|k| {
            m.set_assignment_opt(i, Some(values[k % 2]));
            m.set_kind(i, kinds[k % 2]);
            TacticVersion::capture(&mut m)
        }).collect();
        let mut history = History::default();
        for rolled_back in [false, true] {
            if rolled_back { m.restore(branch.clone()); }
            for (k, v) in versions.iter().enumerate() {
                assert!(v.version.indexed(&m, &mut VersionHistory::default()).changes(&m, Variable::Expr(i)).count() <= 2);
                let binding = state(v, &mut m, &mut history, &[e]).exprs[&i].clone();
                assert_eq!((binding.value, binding.decl.kind), (Some(values[k % 2]), kinds[k % 2]));
            }
        }
    }

    /// Versions along many branches, projected in any order, have the bindings of their own state, and everything that
    /// a projection of its own reaches.
    #[test]
    fn a_continued_projection_is_the_version_s_own() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let prop = m.st.prop();
        let local = m.push_local_raw(crate::name::Name::ANON, prop, None, crate::expr::BI::Default);
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut random = move |n: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % n as u64) as usize
        };
        let (mut ids, mut us) = (Vec::new(), Vec::new());
        let (mut versions, mut saved) = (Vec::new(), Vec::new());
        let (mut history, mut followed) = (History::default(), State::default());
        for step in 0..3000 {
            let fresh = |m: &mut Meta, ids: &mut Vec<u32>, ty| {
                let e = m.new_mvar(ty, MKind::Natural);
                let E::MVar(i) = m.st.get(e) else { unreachable!() };
                ids.push(i);
            };
            if ids.len() < 3 { fresh(&mut m, &mut ids, prop); }
            let i = ids[random(ids.len())];
            let other = m.st.mvar(ids[random(ids.len())]);
            match random(14) {
                0 | 1 => {
                    let u = m.new_lmvar();
                    let LNode::MVar(l) = m.st.lv.get(u) else { unreachable!() };
                    us.push(l);
                    let sort = m.st.sort(u);
                    fresh(&mut m, &mut ids, sort);
                }
                2 => { let app = m.st.app(other, local); m.set_assignment_opt(i, Some(app)); }
                3 => m.set_assignment_opt(i, Some(if random(2) == 0 { prop } else { other })),
                4 => m.set_assignment_opt(i, None),
                5 => { let E::MVar(pending) = m.st.get(other) else { unreachable!() }; m.assign_delayed(i, vec![], pending); }
                6 => m.clear_delayed(i),
                7 => m.set_kind(i, if random(2) == 0 { MKind::Synthetic } else { MKind::Natural }),
                8 => if let Some(&u) = us.last() { m.set_level_assignment(us[random(us.len())].min(u), (random(2) == 0).then_some(Level(0))); },
                9 => saved.push(m.save()),
                10 => if !saved.is_empty() {
                    let k = random(saved.len());
                    saved.truncate(k + 1);
                    m.restore(saved.pop().unwrap());
                },
                11 => { let name = m.n(["a", "b"][random(2)]); m.set_mvar_user_name(i, name); }
                12 => { let name = m.n("c"); m.redeclare_mvar(i, prop, Ctx(0), MKind::Synthetic, random(3) as u32, name); }
                _ => versions.push((TacticVersion::capture(&mut m), other)),
            }
            if step % 7 != 0 || versions.is_empty() { continue; }
            let (version, root) = versions[random(versions.len())].clone();
            let roots = vec![root];
            let bindings = version.version.bindings(&m);
            followed.change(version.project(&mut m, &mut history, &roots, &[]));
            let got = State::of(&history);
            assert_eq!(followed, got, "step {step}");
            let own = state(&version, &mut m, &mut History::default(), &roots);
            // What the linter finds: the assignments with local variables, of reached variables or others.
            let uses = |p: &State| {
                let reached = p.exprs.iter().filter_map(|(&i, b)| b.value.map(|e| (i, e)));
                let all = reached.chain(p.fvar_assignments.iter().map(|(&i, &e)| (i, e)));
                all.filter(|&(_, e)| m.st.ex.has_fvar(e)).collect::<std::collections::BTreeMap<_, _>>()
            };
            assert_eq!(uses(&got), uses(&own), "step {step}");
            assert!(got.fvar_assignments.keys().all(|i| !got.exprs.contains_key(i)), "step {step}");
            assert!(own.exprs.iter().all(|(i, b)| got.exprs.get(i) == Some(b)), "step {step}");
            assert!(own.levels.iter().all(|(i, b)| got.levels.get(i) == Some(b)), "step {step}");
            for (i, b) in &got.exprs {
                assert!(*i < version.exprs);
                assert_eq!(b.value, bindings.assignments.get(i).copied().unwrap_or_else(|| m.assignment(*i)), "step {step}");
                assert_eq!(b.delayed.as_ref(), bindings.delayed.get(i).map_or_else(|| Core::delayed(&m, *i), Option::as_ref), "step {step}");
                assert_eq!(&b.decl, bindings.decls.get(i).unwrap_or_else(|| m.mdecl(*i)), "step {step}");
            }
            for (i, b) in &got.levels {
                assert_eq!(b.value, bindings.level_assignments.get(i).copied().unwrap_or_else(|| m.lassignment(*i)), "step {step}");
            }
        }
        assert!(versions.len() > 100);
    }

    #[test]
    fn diagnostic_and_tactic_capture_materialize_lazy_mvar_types() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let prop = m.st.prop();
        let arg = m.new_mvar(prop, MKind::Natural);
        // Raw binder type `BVar(0)` referencing `arg`, stored lazily in `lazy_mvar_tys`.
        let b0 = m.st.bvar(0);
        let mark = m.lazy_mvar_tys.mark();
        let next_id = m.mvars.len() as u32;
        let lazy_ty = m.lazy_mvar_tys.push_entry(next_id, b0, &[arg], 0, 0);
        let mv = m.new_mvar(lazy_ty, MKind::Natural);
        let E::MVar(id) = m.st.get(mv) else { unreachable!() };
        assert_eq!(id, next_id);

        // Capturing a diagnostic or tactic snapshot while lazy entries exist materializes them first.
        let reader = DiagnosticReader::capture(&mut m);
        let tactic_v = TacticVersion::capture(&mut m);
        m.lazy_mvar_tys.truncate(mark);
        assert!(m.lazy_mvar_tys.entries.is_empty());

        // Reading the mvar type and projecting both captured snapshots succeed without touching lazy_mvar_tys.
        assert_eq!(m.mvar_ty(id), arg);
        let ctx = reader.project(&mut m, &[mv]);
        assert!(ctx.variables.exprs.iter().any(|(mid, decl, _, _)| *mid == id && decl.ty == arg));
        let mut history = History::default();
        let proj = state(&tactic_v, &mut m, &mut history, &[mv]);
        assert_eq!(proj.exprs[&id].decl.ty, arg);
    }

    #[test]
    fn dependencies_term_reuses_cached_subterms() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let prop = m.st.prop();
        let m1 = m.new_mvar(prop, MKind::Natural);
        let m2 = m.new_mvar(prop, MKind::Natural);
        let E::MVar(id1) = m.st.get(m1) else { unreachable!() };
        let E::MVar(id2) = m.st.get(m2) else { unreachable!() };
        let child = m.st.app(m1, prop);
        let parent = m.st.app(child, m2);
        let mut deps = Dependencies::default();
        assert!(deps.term(&m, child) == [Variable::Expr(id1)]);
        let mut expected = vec![Variable::Expr(id1), Variable::Expr(id2)];
        expected.sort_unstable();
        assert!(deps.term(&m, parent) == expected.as_slice());
    }
}
