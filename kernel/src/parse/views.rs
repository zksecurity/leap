//! Module views: which declarations a module of a file build sees, as Lean resolves names per import closure.
//!
//! Two modules outside each other's import closures may each declare the same name. The second declaration is
//! installed under a fresh structural copy name (either `n._leap_copy.k` or, when a proper prefix of `n` was
//! already copied in the current module, under that copied prefix so inductive constructors stay inside their
//! inductive's namespace), which only [`Input::declaration_name`] mints, so every installed declaration keeps a
//! unique name and everything after name resolution works on these names unchanged. A module's view maps each display
//! name with several copies to
//! the one its import closure sees; two visible copies are an import clash unless one subsumes the other as stock's
//! `subsumesInfo` decides (equal types and universe parameters, a theorem over a theorem or an axiom, or two
//! propositional axioms), and then resolve to the subsuming one.
//!
//! Base declarations have no module unless [`Input::base_owner`] names one, and every module sees them. The NDJSON
//! reader never enters a module: without a view, resolution is the identity, so a repeated name stays a duplicate
//! declaration. Checkpoints journal the views; a view lasts until the checkpoint that entered it closes.
use super::{Checkpoint, DeclarationIdentity, Input, ModuleIdentity};
use crate::check::Result;
use crate::env::{Decl, Environment, Identity, Kind, NameKey};
use crate::expr_ast::Node;
use crate::storage::{Base, Map};
use crate::term::{Expr, Name, Terms};
use std::sync::Arc;

#[path = "views/bootstrap.rs"]
mod bootstrap;

/// The name component of copies.
pub(crate) const COPY: &str = "_leap_copy";

#[derive(Default)]
pub(crate) struct ModuleViews {
    /// The ordinal of each module entered, by the caller's module index.
    modules: Map<u32, u32>,
    ordinals_by_name: Map<Arc<str>, u32>,
    names: Base<Arc<str>>,
    /// Direct requirements, by ordinal, used to order mutually subsuming copies.
    parents: Base<Vec<u32>>,
    /// Each module's import closure, itself included, as a bitset over ordinals.
    closures: Base<Vec<u64>>,
    /// The number of base modules, which take the first ordinals.
    base: usize,
    /// The module of each declaration installed in a module, and of the base declarations given one.
    owner: Map<Name, u32>,
    /// Native identities supplied for caller module indices, before entering them.
    native_modules: Map<u32, Arc<str>>,
    native_indices: Map<Arc<str>, u32>,
    /// Committed kernel sections by caller module index.
    pub(super) artifacts: Map<u32, Arc<super::artifact::Installed>>,
    /// Logical module names by ordinal. Unnamed modules use their local ordinal.
    identities: Base<Option<Arc<str>>>,
    /// Section-local row indices for native declarations.
    declaration_rows: Map<Name, (u32, u32)>,
    next_row: u32,
    pub(super) direct_imports: Vec<u32>,
    pub(super) installed_blocks: Vec<Vec<Name>>,
    /// Every installed declaration of each display name that has copies, in installation order.
    copies: Map<Name, Vec<Name>>,
    /// The display name of each installed copy.
    copy_of: Map<Name, Name>,
    /// The display names that have copies, in the order they got their first.
    repeated: Base<Name>,
    /// The current module's ordinal.
    current: Option<u32>,
    /// The current view's declaration of each display name it does not resolve to itself.
    local: Map<Name, Name>,
    /// The copies minted in the current view, with their display names.
    minted: Map<Name, Name>,
    /// Insertion order of [`Self::minted`], for suspending and resuming without iterating a hash map.
    minted_order: Vec<(Name, Name)>,
    /// Copies minted by a suspended outer view while a deferred dependency replays.
    suspended_minted: Map<Name, Name>,
    /// Full declarations of the current view's imported partial axioms.
    partial_definitions: Vec<Arc<Decl>>,
    /// Requested partial axioms for the current view (re-applied when a deferred owner materializes).
    active_partial_axioms: Vec<(u32, Name)>,
    generation: u64,
    /// Whether an export name record had the component [`COPY`].
    read_copy_component: bool,
}

/// Saved state of an active module view while a deferred dependency artifact replays.
pub(in crate::parse) struct SuspendedView {
    current: u32,
    next_row: u32,
    direct_imports: Vec<u32>,
    installed_blocks: Vec<Vec<Name>>,
    minted_order: Vec<(Name, Name)>,
    partial_definitions: Vec<Arc<Decl>>,
    active_partial_axioms: Vec<(u32, Name)>,
}

/// Where the views stand at a checkpoint.
pub(crate) struct ViewsMark {
    closures: usize,
    base: usize,
    repeated: usize,
    pub(super) current: Option<u32>,
    next_row: u32,
    blocks: usize,
}

impl ModuleViews {
    /// Seal the module sequences, whose values `share` gives out from now on.
    pub(crate) fn seal(&mut self) {
        self.names.seal();
        self.parents.seal();
        self.closures.seal();
        self.identities.seal();
        self.repeated.seal();
    }
    /// The registry and ownership these views hold outside a module, as a loaded image restores them: the sealed
    /// module sequences shared, the maps copied, no current module.
    pub(crate) fn share(&self) -> Self {
        assert!(self.current.is_none(), "share views inside a module");
        Self {
            modules: self.modules.clone(),
            ordinals_by_name: self.ordinals_by_name.clone(),
            names: self.names.share(),
            parents: self.parents.share(),
            closures: self.closures.share(),
            base: self.base,
            owner: self.owner.clone(),
            native_modules: self.native_modules.clone(),
            native_indices: self.native_indices.clone(),
            artifacts: self.artifacts.clone(),
            identities: self.identities.share(),
            declaration_rows: self.declaration_rows.clone(),
            copies: self.copies.clone(),
            copy_of: self.copy_of.clone(),
            repeated: self.repeated.share(),
            ..Self::default()
        }
    }
    pub(super) fn is_empty(&self) -> bool {
        self.current.is_none() && self.local.len() == 0
    }
    pub(crate) fn begin(&mut self) -> ViewsMark {
        self.modules.begin();
        self.ordinals_by_name.begin();
        self.artifacts.begin();
        self.owner.begin();
        self.declaration_rows.begin();
        self.copies.begin();
        self.copy_of.begin();
        ViewsMark {
            closures: self.closures.len(),
            base: self.base,
            repeated: self.repeated.len(),
            current: self.current,
            next_row: self.next_row,
            blocks: self.installed_blocks.len(),
        }
    }
    /// Keep the changes since `mark`; the view ends with the checkpoint that entered it.
    pub(crate) fn commit(&mut self, mark: &ViewsMark) {
        self.modules.commit();
        self.ordinals_by_name.commit();
        self.artifacts.commit();
        self.owner.commit();
        self.declaration_rows.commit();
        self.copies.commit();
        self.copy_of.commit();
        if mark.current.is_none() && self.current.is_some() {
            self.current = None;
            self.next_row = 0;
            self.direct_imports.clear();
            self.installed_blocks.clear();
            self.active_partial_axioms.clear();
            self.clear_view();
        }
    }
    pub(crate) fn rollback(&mut self, t: &Terms, env: &Environment, mark: ViewsMark) {
        self.modules.rollback();
        self.ordinals_by_name.rollback();
        self.artifacts.rollback();
        self.owner.rollback();
        self.declaration_rows.rollback();
        self.copies.rollback();
        self.copy_of.rollback();
        self.closures.truncate(mark.closures);
        self.identities.truncate(mark.closures);
        self.names.truncate(mark.closures);
        self.parents.truncate(mark.closures);
        self.repeated.truncate(mark.repeated);
        self.base = mark.base;
        self.current = mark.current;
        self.next_row = mark.next_row;
        self.installed_blocks.truncate(mark.blocks);
        if self.current.is_none() {
            self.direct_imports.clear();
            self.partial_definitions.clear();
            self.active_partial_axioms.clear();
        } else {
            // A nested rollback may have rolled back a deferred artifact replay whose partial definition was masked.
            let mut kept = Vec::with_capacity(self.partial_definitions.len());
            let mut i = 0;
            while i < self.partial_definitions.len() {
                let d = &self.partial_definitions[i];
                if env.decls().contains_key(&d.name) {
                    kept.push(Arc::clone(d));
                }
                i += 1;
            }
            self.partial_definitions = kept;
        }
        self.clear_view();
        if self.current.is_some() {
            self.select_all(t, env).expect("a rollback removes copies only");
        }
    }
    fn clear_view(&mut self) {
        if self.local.len() != 0 || self.minted.len() != 0 {
            self.generation += 1;
        }
        self.local = Map::default();
        self.minted = Map::default();
        self.minted_order.clear();
    }
    fn add_module(&mut self, module: u32, name: &str, imports: &[u32]) -> Result<u32> {
        if self.modules.contains_key(&module) || self.ordinals_by_name.contains_key(name) {
            return Err(format!("module {name} is entered already").into());
        }
        let ordinal = u32::try_from(self.closures.len()).map_err(|_| "too many modules")?;
        let mut closure = vec![0u64; ordinal as usize / 64 + 1];
        closure[ordinal as usize / 64] |= 1 << (ordinal % 64);
        let mut parents = Vec::with_capacity(imports.len());
        let mut i = 0;
        while i < imports.len() {
            let import = imports[i];
            let Some(&o) = self.modules.get(&import) else {
                return Err(format!("module {module} imports module {import}, which is not entered").into());
            };
            parents.push(o);
            union_closure(&mut closure, &self.closures[o as usize]);
            i += 1;
        }
        self.closures.push(closure);
        self.identities.push(self.native_modules.get(&module).cloned());
        self.modules.insert(module, ordinal);
        let name: Arc<str> = Arc::from(name);
        self.ordinals_by_name.insert(name.clone(), ordinal);
        self.names.push(name);
        self.parents.push(parents);
        Ok(ordinal)
    }
    fn remove_last_module(&mut self, module: u32) {
        let name = self.names.pop().expect("module was added");
        self.modules.remove(&module);
        self.ordinals_by_name.remove(&name);
        self.identities.pop();
        self.parents.pop();
        self.closures.pop();
    }
    fn visible(&self, n: Name) -> bool {
        let Some(current) = self.current else { return true };
        let Some(&owner) = self.owner.get(&n) else { return true };
        self.includes(current, owner)
    }
    /// Select the export form of one installed declaration, before resolving competing copies.
    fn select_partial_axioms(&mut self, env: &mut Environment, axioms: &[(u32, Name)]) -> Result<()> {
        let current = self.current.expect("an entered module");
        for &(module, display) in axioms {
            let &owner = self.modules.get(&module).ok_or("unknown partial axiom owner")?;
            if owner == current || !self.includes(current, owner) {
                return Err("partial axiom owner is outside the module's imports".into());
            }
            if let Some(a) = self.artifacts.get(&module) {
                if a.is_deferred() {
                    continue;
                }
            }
            let n = if let Some(copies) = self.copies.get(&display) {
                let mut found = None;
                let mut ci = 0;
                while ci < copies.len() {
                    let cand = copies[ci];
                    if self.owner.get(&cand) == Some(&owner) {
                        found = Some(cand);
                        break;
                    }
                    ci += 1;
                }
                found
            } else {
                (self.owner.get(&display) == Some(&owner)).then_some(display)
            };
            let n = n.ok_or("partial axiom has no installed declaration")?;
            let d = env.decls().get(&n).ok_or("partial axiom has no installed declaration")?;
            if !d.partial {
                return Err("partial axiom does not name a partial definition".into());
            }
            let axiom = Decl {
                name: n, params: d.params.clone(), ty: d.ty, kind: Kind::Axiom,
                unsafe_: true, partial: false, identity: None,
            };
            self.partial_definitions.push(d.clone());
            env.replace_view_declaration(Arc::new(axiom));
        }
        Ok(())
    }
    fn restore_partial_definitions(&mut self, env: &mut Environment) {
        for d in self.partial_definitions.drain(..) {
            if env.decls().contains_key(&d.name) {
                env.replace_view_declaration(d);
            }
        }
    }
    fn includes(&self, current: u32, owner: u32) -> bool {
        let closure = &self.closures[current as usize];
        closure.get(owner as usize / 64).is_some_and(|w| w & (1 << (owner % 64)) != 0)
    }
    /// Build the current view's resolution of every repeated display name.
    fn select_all(&mut self, t: &Terms, env: &Environment) -> Result<()> {
        let mut local = Map::default();
        let mut i = 0;
        let mut ranks = None;
        while i < self.repeated.len() {
            let display = self.repeated[i];
            if let Some(chosen) = self.select(t, env, display, &mut ranks)?
                && chosen != display
            {
                local.insert(display, chosen);
            }
            i += 1;
        }
        if local.len() != 0 {
            self.generation += 1;
        }
        self.local = local;
        Ok(())
    }
    /// The declaration of `display` the current view sees, as stock's import keeps one of several copies.
    fn select(&self, t: &Terms, env: &Environment, display: Name, ranks: &mut Option<Vec<usize>>) -> Result<Option<Name>> {
        let copies = &self.copies[&display];
        let mut chosen: Option<Name> = None;
        let mut i = 0;
        while i < copies.len() {
            let c = copies[i];
            i += 1;
            if !self.visible(c) {
                continue;
            }
            chosen = match chosen {
                None => Some(c),
                Some(prev) if subsumes(t, env, c, prev) => {
                    if subsumes(t, env, prev, c) {
                        if ranks.is_none() {
                            *ranks = Some(self.canonical_ranks());
                        }
                        let ranks = ranks.as_ref().expect("canonical ranks were calculated");
                        let rank = |name| self.owner.get(&name).map_or(0, |&owner| ranks[owner as usize]);
                        Some(if rank(c) > rank(prev) { c } else { prev })
                    } else {
                        Some(c)
                    }
                }
                Some(prev) if subsumes(t, env, prev, c) => Some(prev),
                Some(_) => {
                    return Err(crate::error::Error::structured(
                        crate::error::KernelException::AlreadyDeclared { name: display },
                        format!("import failed, environment already contains '{}' from another module", env.names()[display as usize]),
                    ));
                }
            };
        }
        Ok(chosen)
    }
    /// Canonical topological order of the current closure, with logical names breaking ties.
    fn canonical_ranks(&self) -> Vec<usize> {
        let current = self.current.expect("a module view is active") as usize;
        let closure = &self.closures[current];
        let mut indegree = vec![0; current + 1];
        let mut dependents = vec![Vec::new(); current + 1];
        let mut ready = Vec::new();
        let mut module = 0;
        while module <= current {
            if closure[module / 64] & (1 << (module % 64)) != 0 {
                let parents = &self.parents[module];
                add_dependents(&mut dependents, parents, module);
                indegree[module] = parents.len();
                if indegree[module] == 0 {
                    self.push_ready(&mut ready, module);
                }
            }
            module += 1;
        }
        let mut ranks = vec![0; current + 1];
        let mut rank = 1;
        while let Some(module) = self.pop_ready(&mut ready) {
            ranks[module] = rank;
            rank += 1;
            self.release_dependents(&dependents[module], &mut indegree, &mut ready);
        }
        ranks
    }
    fn release_dependents(
        &self,
        dependents: &[usize],
        indegree: &mut [usize],
        ready: &mut Vec<usize>,
    ) {
        let mut i = 0;
        while i < dependents.len() {
            let next = dependents[i];
            indegree[next] -= 1;
            if indegree[next] == 0 {
                self.push_ready(ready, next);
            }
            i += 1;
        }
    }
    fn name_precedes(&self, left: usize, right: usize) -> bool {
        let left = self.names[left].as_bytes();
        let right = self.names[right].as_bytes();
        let mut i = 0;
        while i < left.len() && i < right.len() {
            if left[i] != right[i] {
                return left[i] < right[i];
            }
            i += 1;
        }
        left.len() < right.len()
    }
    /// Keep the ready modules in a min-heap ordered by logical name.
    fn push_ready(&self, ready: &mut Vec<usize>, module: usize) {
        let mut i = ready.len();
        ready.push(module);
        while i != 0 {
            let parent = (i - 1) / 2;
            let prior = ready[parent];
            if !self.name_precedes(module, prior) {
                break;
            }
            ready[i] = prior;
            i = parent;
        }
        ready[i] = module;
    }
    fn pop_ready(&self, ready: &mut Vec<usize>) -> Option<usize> {
        if ready.is_empty() {
            return None;
        }
        let first = ready[0];
        let last = ready.pop().expect("the ready heap is nonempty");
        if ready.is_empty() {
            return Some(first);
        }
        let mut i = 0;
        while i < ready.len() / 2 {
            let mut child = 2 * i + 1;
            let right = child + 1;
            if right < ready.len() && self.name_precedes(ready[right], ready[child]) {
                child = right;
            }
            if !self.name_precedes(ready[child], last) {
                break;
            }
            ready[i] = ready[child];
            i = child;
        }
        ready[i] = last;
        Some(first)
    }
    /// Record `n`, just installed, as the current module's, and as a copy of its display name `display`.
    fn register(&mut self, n: Name, display: Name, env: &Environment) {
        let Some(current) = self.current else { return };
        self.owner.insert(n, current);
        if self.identities[current as usize].is_some() {
            self.declaration_rows.insert(n, (current, self.next_row));
            self.next_row += 1;
        }
        if display == n {
            if let Some(copies) = self.copies.get(&display) {
                let mut copies = copies.clone();
                if !copies.contains(&n) {
                    copies.push(n);
                    self.copies.insert(display, copies);
                }
            }
            return;
        }
        let mut copies = match self.copies.get(&display) {
            Some(copies) => copies.clone(),
            None => {
                self.repeated.push(display);
                if env.decls().contains_key(&display) { vec![display] } else { Vec::new() }
            }
        };
        copies.push(n);
        self.copies.insert(display, copies);
        self.copy_of.insert(n, display);
        if self.local.get(&display) != Some(&n) {
            self.local.insert(display, n);
            self.generation += 1;
        }
    }
}

fn union_closure(closure: &mut [u64], imported: &[u64]) {
    let mut i = 0;
    while i < imported.len() {
        closure[i] |= imported[i];
        i += 1;
    }
}

fn add_dependents(dependents: &mut [Vec<usize>], parents: &[u32], module: usize) {
    let mut i = 0;
    while i < parents.len() {
        dependents[parents[i] as usize].push(module);
        i += 1;
    }
}

/// Stock's `subsumesInfo`: `a` may stand for `b` when both have the same type and universe parameters and `a` is a
/// theorem and `b` a theorem or a safe axiom, or both are axioms of the same safety with propositional types.
fn subsumes(t: &Terms, env: &Environment, a: Name, b: Name) -> bool {
    let (Ok(a), Ok(b)) = (env.get(a), env.get(b)) else { return false };
    if a.params != b.params || !t.same_structure(a.ty, b.ty) {
        return false;
    }
    let theorem = |d: &crate::env::Decl| {
        matches!(d.kind, Kind::Opaque)
            && matches!(d.identity.as_deref(), Some(Identity::Body { theorem: true, .. } | Identity::Theorem { .. }))
    };
    if theorem(a) {
        return theorem(b) || (matches!(b.kind, Kind::Axiom) && !b.unsafe_);
    }
    matches!((&a.kind, &b.kind), (Kind::Axiom, Kind::Axiom)) && a.unsafe_ == b.unsafe_ && prop_cheap(t, env, a.ty)
}

/// Stock's `isPropCheap`: `ty = ∀ ..., p xs...` where `p : ∀ args..., Prop` has as many binders as `xs`.
fn prop_cheap(t: &Terms, env: &Environment, ty: Expr) -> bool {
    let mut e = ty;
    while let Node::Pi(_, body) = t.nodes[e as usize] {
        e = body;
    }
    let mut args = 0usize;
    while let Node::App(f, _) = t.nodes[e as usize] {
        e = f;
        args += 1;
    }
    let Node::Const(p, _) = t.nodes[e as usize] else { return false };
    let Ok(p) = env.get(p) else { return false };
    let mut p = p.ty;
    while args > 0 {
        let Node::Pi(_, body) = t.nodes[p as usize] else { return false };
        p = body;
        args -= 1;
    }
    matches!(t.nodes[p as usize], Node::Sort(0))
}

/// Whether some component of `n` is the reserved [`COPY`].
fn has_copy_component(env: &Environment, mut n: Name) -> bool {
    loop {
        match env.name_key(n) {
            NameKey::Root => return false,
            NameKey::Str(pre, s) => {
                if s.as_ref() == COPY {
                    return true;
                }
                n = *pre;
            }
            NameKey::Num(pre, _) => n = *pre,
        }
    }
}

impl Input {
    /// Associate a native module's logical name with its caller index before entering it.
    pub fn name_native_module(&mut self, module: u32, name: &str) -> Result<()> {
        self.transaction_ready()?;
        if self.transaction.is_some() || name.is_empty() {
            return Err("native module identities require a name and no active checkpoint".into());
        }
        if self.views.modules.contains_key(&module)
            || self.views.native_modules.contains_key(&module)
            || self.views.native_indices.contains_key(name)
        {
            return Err("native module identity is already registered".into());
        }
        let name: Arc<str> = Arc::from(name);
        self.views.native_modules.insert(module, name.clone());
        self.views.native_indices.insert(name, module);
        Ok(())
    }

    /// Resolve an installed declaration to the same identity throughout its lifetime.
    pub fn declaration_identity(&self, name: Name) -> Option<DeclarationIdentity<'_>> {
        if let Some(&(module, row)) = self.views.declaration_rows.get(&name) {
            let module = ModuleIdentity::Native(self.views.identities[module as usize].as_deref()?);
            return Some(DeclarationIdentity { module, row });
        }
        if let Some(&ordinal) = self.views.owner.get(&name) {
            if ordinal as usize >= self.views.base {
                return Some(DeclarationIdentity {
                    module: ModuleIdentity::Local(ordinal.checked_add(1)?),
                    row: name,
                });
            }
        }
        if self.env.decls().contains_key(&name) {
            return Some(DeclarationIdentity { module: ModuleIdentity::Local(0), row: name });
        }
        None
    }

    /// Enter the named dependencies' modules once, before any other: each entry imports modules entered
    /// before it. Base declarations stay visible everywhere unless [`Input::base_owner`] gives them a module.
    pub fn base_modules(&mut self, modules: &[(String, Vec<u32>)]) -> Result<()> {
        self.transaction_ready()?;
        if self.views.closures.len() != 0 {
            return Err("base modules must be entered first".into());
        }
        let mut i = 0;
        while i < modules.len() {
            let (name, imports) = &modules[i];
            if let Err(error) = self.views.add_module(i as u32, name, imports) {
                while i > 0 {
                    i -= 1;
                    self.views.remove_last_module(i as u32);
                }
                return Err(error);
            }
            i += 1;
        }
        self.views.base = modules.len();
        self.forget_fingerprints();
        Ok(())
    }
    /// The base declaration `n` belongs to base module `module`: only modules importing it see `n`. Give it before
    /// declaring a copy of `n`; giving it again does nothing.
    pub fn base_owner(&mut self, n: Name, module: u32) -> Result<()> {
        self.transaction_ready()?;
        let o = match self.views.modules.get(&module) {
            Some(&o) if (o as usize) < self.views.base => o,
            _ => return Err(format!("module {module} is not a base module").into()),
        };
        match self.views.owner.get(&n) {
            Some(&owner) if owner == o => Ok(()),
            None if self.env.decls().contains_key(&n) => {
                self.views.owner.insert(n, o);
                self.clear_dependencies();
                self.context_reset = true;
                Ok(())
            }
            _ => Err(format!("'{}' is not an unowned base declaration", self.env.names()[n as usize]).into()),
        }
    }
    /// Enter module `module` (the caller's index, entered once), whose direct imports `imports` are base modules or
    /// modules entered and committed before. It requires an active checkpoint; the view lasts until that checkpoint
    /// closes, whose commit keeps the module importable and whose rollback forgets it. Two visible copies of a name,
    /// neither subsuming the other, are an import clash.
    pub fn enter_module(&mut self, module: u32, name: &str, imports: &[u32]) -> Result<()> {
        if self.root {
            return Err("an import root's input enters its view with enter_root_view".into());
        }
        self.enter_module_view(module, name, imports, &[])
    }
    /// Enter import root `module`'s view in an import root's input, as [`Input::enter_module`] enters a module's, with
    /// the partial definitions of its imports it sees as axioms (`partial_axioms`, as a native module's entry takes
    /// them). The module must not be one registered as a native module: a root publishes nothing.
    pub fn enter_root_view(&mut self, module: u32, name: &str, imports: &[u32], partial_axioms: &[(u32, Name)]) -> Result<()> {
        self.transaction_ready()?;
        if !self.root {
            return Err("only an import root's input enters a root view".into());
        }
        if self.native_module_name(module).is_some() {
            return Err("an import root's view is no native module's".into());
        }
        self.enter_module_view(module, name, imports, partial_axioms)?;
        self.root_view = Some(module);
        Ok(())
    }
    pub(in crate::parse) fn enter_module_view(
        &mut self, module: u32, name: &str, imports: &[u32], partial_axioms: &[(u32, Name)],
    ) -> Result<()> {
        if self.transaction.is_none() {
            return Err("entering a module requires an active checkpoint".into());
        }
        if self.views.current.is_some() {
            return Err("a module is entered already".into());
        }
        // A mask replaces declarations, which the queued and running checks read as they were.
        if !partial_axioms.is_empty() && (!self.jobs.is_empty() || !self.pending.is_empty()) {
            return Err("masking partial axioms requires the earlier checks to be finished".into());
        }
        if self.native_module_name(module).is_some_and(|expected| expected != name) {
            return Err("module name differs from its registered artifact identity".into());
        }
        let ordinal = self.views.add_module(module, name, imports)?;
        self.views.current = Some(ordinal);
        self.views.active_partial_axioms.clear();
        self.views.active_partial_axioms.extend_from_slice(partial_axioms);
        let selected = self.views.select_partial_axioms(&mut self.env, partial_axioms)
            .and_then(|()| self.views.select_all(&self.t, &self.env));
        if let Err(error) = selected {
            self.views.restore_partial_definitions(&mut self.env);
            self.views.active_partial_axioms.clear();
            self.views.current = None;
            self.views.remove_last_module(module);
            return Err(error);
        }
        if self.views.identities[ordinal as usize].is_some() {
            self.views.direct_imports.extend_from_slice(imports);
        }
        if self.has_partial_axioms() {
            self.clear_checking_stores();
        }
        self.clear_dependencies();
        Ok(())
    }
    pub(super) fn has_partial_axioms(&self) -> bool {
        !self.views.partial_definitions.is_empty()
    }
    pub(super) fn restore_partial_definitions(&mut self) {
        if self.has_partial_axioms() {
            self.views.restore_partial_definitions(&mut self.env);
            self.clear_checking_stores();
        }
    }
    /// Whether `module` (a caller module index) lies in the currently entered module's import closure.
    pub fn current_module_imports(&self, module: u32) -> bool {
        let Some(current) = self.views.current else { return false };
        match self.views.modules.get(&module) {
            Some(&owner) => self.views.includes(current, owner),
            None => false,
        }
    }
    /// Whether any module in `direct` (caller module indices) transitively imports `dep` (caller module index).
    pub fn any_imports(&self, direct: &[u32], dep: u32) -> bool {
        let Some(&dep_ord) = self.views.modules.get(&dep) else { return false };
        let mut i = 0;
        while i < direct.len() {
            if let Some(&ord) = self.views.modules.get(&direct[i]) {
                if self.views.includes(ord, dep_ord) {
                    return true;
                }
            }
            i += 1;
        }
        false
    }
    pub(in crate::parse) fn suspend_active_view(&mut self) -> Option<SuspendedView> {
        let current = self.views.current?;
        let partial_definitions = self.views.partial_definitions.clone();
        if !self.views.partial_definitions.is_empty() {
            self.views.restore_partial_definitions(&mut self.env);
        }
        if self.views.minted.len() != 0 {
            self.views.generation += 1;
        }
        self.views.suspended_minted = std::mem::take(&mut self.views.minted);
        let saved = SuspendedView {
            current,
            next_row: self.views.next_row,
            direct_imports: std::mem::take(&mut self.views.direct_imports),
            installed_blocks: std::mem::take(&mut self.views.installed_blocks),
            minted_order: std::mem::take(&mut self.views.minted_order),
            partial_definitions,
            active_partial_axioms: std::mem::take(&mut self.views.active_partial_axioms),
        };
        self.views.current = None;
        self.views.next_row = 0;
        self.views.clear_view();
        Some(saved)
    }
    pub(in crate::parse) fn enter_deferred_replay_view(&mut self, module: u32, partial_axioms: &[(u32, Name)]) -> Result<()> {
        let &ordinal = self.views.modules.get(&module).ok_or("deferred artifact module is not registered")?;
        self.views.current = Some(ordinal);
        self.views.next_row = 0;
        self.views.installed_blocks.clear();
        self.views.clear_view();
        self.views.select_partial_axioms(&mut self.env, partial_axioms)?;
        self.views.select_all(&self.t, &self.env)
    }
    pub(in crate::parse) fn leave_deferred_replay_view(&mut self) {
        if !self.views.partial_definitions.is_empty() {
            self.views.restore_partial_definitions(&mut self.env);
        }
        self.views.current = None;
        self.views.next_row = 0;
        self.views.installed_blocks.clear();
        self.views.clear_view();
    }
    pub(in crate::parse) fn resume_active_view(&mut self, saved: &mut SuspendedView) -> Result<()> {
        self.views.current = Some(saved.current);
        self.views.select_partial_axioms(&mut self.env, &saved.active_partial_axioms)?;
        self.views.select_all(&self.t, &self.env)?;
        let mut i = 0;
        while i < saved.minted_order.len() {
            let (copy, display) = saved.minted_order[i];
            if !self.views.copy_of.contains_key(&copy) {
                if self.declared(display) {
                    return Err(crate::error::Error::structured(
                        crate::error::KernelException::AlreadyDeclared { name: display },
                        format!(
                            "import failed, environment already contains '{}' from another module",
                            self.env.names()[display as usize]
                        ),
                    ));
                }
                self.views.local.insert(display, copy);
            }
            i += 1;
        }
        self.views.next_row = saved.next_row;
        self.views.direct_imports = std::mem::take(&mut saved.direct_imports);
        self.views.installed_blocks = std::mem::take(&mut saved.installed_blocks);
        self.views.active_partial_axioms = std::mem::take(&mut saved.active_partial_axioms);
        self.views.minted = std::mem::take(&mut self.views.suspended_minted);
        self.views.minted_order = saved.minted_order.clone();
        self.views.generation += 1;
        if self.has_partial_axioms() {
            self.clear_checking_stores();
        }
        self.clear_dependencies();
        Ok(())
    }
    pub(in crate::parse) fn rollback_suspended_view(
        &mut self,
        checkpoint: Checkpoint,
        saved: Option<SuspendedView>,
    ) -> Result<()> {
        self.views.suspended_minted = Map::default();
        self.rollback(checkpoint)?;
        if let Some(saved) = saved {
            if !saved.direct_imports.is_empty() {
                self.views.direct_imports = saved.direct_imports;
            }
            if !saved.installed_blocks.is_empty() {
                self.views.installed_blocks = saved.installed_blocks;
            }
            if !saved.active_partial_axioms.is_empty() {
                self.views.active_partial_axioms = saved.active_partial_axioms;
            }
            self.views.partial_definitions = saved.partial_definitions;
            let mut i = 0;
            while i < saved.minted_order.len() {
                let (copy, display) = saved.minted_order[i];
                self.views.minted.insert(copy, display);
                if !self.views.copy_of.contains_key(&copy) {
                    self.views.local.insert(display, copy);
                }
                i += 1;
            }
            self.views.minted_order = saved.minted_order;
            self.views.generation += 1;
        }
        Ok(())
    }
    /// The current view's declaration of display name `n`: the visible copy, else `n`.
    pub fn visible_constant(&self, n: Name) -> Name {
        if self.views.local.len() == 0 {
            return n;
        }
        self.views.local.get(&n).copied().unwrap_or(n)
    }
    /// The name to declare display name `n` under in the current view: its visible declaration, or `n` when no
    /// declaration has or reserves it ([`Environment::taken`]) and no proper prefix of `n` is a copy declared in the
    /// current view; when all existing declarations are invisible, or a proper prefix of `n` was copied in this view
    /// (so constructors of a copied inductive stay inside its namespace), a fresh copy, which
    /// [`Input::visible_constant`] returns for `n` from now on in this view. An import root's input declares a
    /// protected name ([`crate::synthetic::is_protected`]) under a fresh copy also when no declaration has it, so that
    /// nothing a running program declares is a builtin or resolves a spelling. A root's primitive quotients are copies
    /// too, which the quotient check reads through the root's view (`quotient::declare`). Without a view, `n`.
    pub fn declaration_name(&mut self, n: Name) -> Name {
        let protect = self.root;
        self.view_declaration_name(n, protect)
    }
    /// The name a replayed module section declares display name `n` under: [`Input::declaration_name`]'s, but a protected
    /// spelling no declaration has keeps its exact key also in an import root's input, as the section's writer
    /// declared it (`check_relocation` refuses to move the fixed names).
    pub(crate) fn replay_declaration_name(&mut self, n: Name) -> Name {
        self.view_declaration_name(n, false)
    }
    fn view_declaration_name(&mut self, n: Name, protect: bool) -> Name {
        if self.views.current.is_none() {
            return n;
        }
        if let Some(&c) = self.views.local.get(&n) {
            return c;
        }
        // A package registers its generated recursor names also when it omits a recursor, so a hidden block's
        // reserved name gets a copy like a hidden declaration's.
        if self.env.taken(n) && self.views.visible(n) {
            return n;
        }
        // Do not relocate names crafted with the reserved `_leap_copy` component: leave them to `screen_copy_name`.
        let relocated = if has_copy_component(&self.env, n) {
            None
        } else {
            self.minted_prefix(n)
        };
        let exact = relocated.is_none()
            && !self.env.taken(n)
            && !(protect && crate::synthetic::is_protected(&self.env, n));
        if exact {
            return n;
        }
        let copy = match relocated {
            Some(candidate)
                if !self.env.taken(candidate)
                    && !self.views.minted.contains_key(&candidate)
                    && !self.views.suspended_minted.contains_key(&candidate) =>
            {
                candidate
            }
            _ => {
                let base = relocated.unwrap_or(n);
                let marker = self.env.str_name(base, COPY);
                let mut k: u32 = 1;
                loop {
                    let copy = self.env.num_name(marker, k.into());
                    if !self.env.taken(copy)
                        && !self.views.minted.contains_key(&copy)
                        && !self.views.suspended_minted.contains_key(&copy)
                    {
                        break copy;
                    }
                    k += 1;
                }
            }
        };
        self.views.minted.insert(copy, n);
        self.views.minted_order.push((copy, n));
        self.views.local.insert(n, copy);
        self.views.generation += 1;
        copy
    }
    /// Whether `copy` is a copy minted or already installed in the current module's view.
    fn is_current_view_copy(&self, copy: Name) -> bool {
        self.views.minted.contains_key(&copy)
            || (self.views.copy_of.contains_key(&copy)
                && self.views.owner.get(&copy) == self.views.current.as_ref())
    }
    /// If a proper prefix of `n` is a copy in the current view, return `n` with its longest such
    /// prefix replaced by that copy (so constructors of a copied inductive stay inside its
    /// namespace, as nested inductive specialization requires).
    fn minted_prefix(&mut self, n: Name) -> Option<Name> {
        if self.views.local.len() == 0 {
            return None;
        }
        self.relocate_minted_prefix(n)
    }
    fn relocate_minted_prefix(&mut self, n: Name) -> Option<Name> {
        match self.env.name_key(n).clone() {
            NameKey::Root => None,
            NameKey::Str(pre, s) => {
                let relocated_pre = if let Some(&copy) = self.views.local.get(&pre)
                    && self.is_current_view_copy(copy)
                {
                    copy
                } else {
                    self.relocate_minted_prefix(pre)?
                };
                Some(self.env.str_name(relocated_pre, &s))
            }
            NameKey::Num(pre, i) => {
                let relocated_pre = if let Some(&copy) = self.views.local.get(&pre)
                    && self.is_current_view_copy(copy)
                {
                    copy
                } else {
                    self.relocate_minted_prefix(pre)?
                };
                Some(self.env.num_name(relocated_pre, i))
            }
        }
    }
    /// The installed declaration spelling `text` names in the current view (`synthetic`): the declaration spelled
    /// exactly so, when the view sees it and routes the spelling to it. A copy is never a builtin, so a view routing
    /// the spelling to a copy has none.
    pub(crate) fn spelling(&self, text: &str) -> Option<Name> {
        let &n = self.env.name_map().get(text)?;
        (self.visible_constant(n) == n && self.env.decls().contains_key(&n) && self.views.visible(n)).then_some(n)
    }
    /// The spelling context of what is declared now. A context of a new generation replaces the previous one when a
    /// spelling resolves differently, or after a mask, an ownership change or a rollback.
    pub(crate) fn context(&mut self) -> Arc<crate::synthetic::Context> {
        let source = (self.env.synthetic_installs, self.views.current, self.views.generation);
        if source != self.context_source || self.context_reset {
            let mut names: crate::synthetic::Resolutions = [None; crate::synthetic::SPELLINGS.len()];
            for (i, text) in crate::synthetic::SPELLINGS.iter().enumerate() {
                names[i] = self.spelling(text);
            }
            if self.context_reset || !self.context.resolves_as(&names) {
                self.generations += 1;
                self.context = Arc::new(crate::synthetic::Context::new(self.generations, names));
            }
            self.context_source = source;
            self.context_reset = false;
        }
        Arc::clone(&self.context)
    }
    /// Whether the current view sees a declaration of display name `n`.
    pub fn declared(&self, n: Name) -> bool {
        let c = self.visible_constant(n);
        self.env.decls().contains_key(&c) && self.views.visible(c)
    }
    /// The display name of `n`: a copy's original name, also inside the names generated from a copy (`T'.rec`).
    pub fn display_name(&mut self, n: Name) -> Name {
        if self.views.copy_of.len() == 0 && self.views.minted.len() == 0 {
            return n;
        }
        self.display(n)
    }
    fn display(&mut self, n: Name) -> Name {
        if let Some(&d) = self.views.copy_of.get(&n).or_else(|| self.views.minted.get(&n)) {
            return d;
        }
        match self.env.name_key(n).clone() {
            NameKey::Root => n,
            NameKey::Str(pre, s) => {
                let p = self.display(pre);
                if p == pre { n } else { self.env.str_name(p, &s) }
            }
            NameKey::Num(pre, i) => {
                let p = self.display(pre);
                if p == pre { n } else { self.env.num_name(p, i) }
            }
        }
    }
    /// Whether display name `n` has copies or a view-specific declaration: terms naming it depend on the view.
    pub fn repeated(&self, n: Name) -> bool {
        self.views.copies.contains_key(&n) || self.views.local.contains_key(&n)
    }
    /// The installed copies of each display name that has them, by display name, and the display names in the order
    /// they got their first copy: what tests compare across a load.
    #[cfg(test)]
    pub(crate) fn copies(&self) -> (Vec<(Name, Vec<Name>)>, Vec<Name>) {
        let mut copies: Vec<(Name, Vec<Name>)> = self.views.copies.iter().map(|(&d, c)| (d, c.clone())).collect();
        copies.sort();
        (copies, self.views.repeated.iter().copied().collect())
    }
    /// Changes whenever the current view's resolution of some display name changes.
    pub fn view_generation(&self) -> u64 {
        self.views.generation
    }
    /// Note an export name record with component `part`.
    #[inline(always)]
    pub(crate) fn read_name_part(&mut self, part: &str) {
        if part.len() == COPY.len() && part == COPY {
            self.views.read_copy_component = true;
        }
    }
    /// Reject an export's declaration of a name with the reserved component [`COPY`]. Export names only have it
    /// after a name record with that component.
    #[inline(always)]
    pub(crate) fn reject_copy_name(&self, n: Name) -> Result<()> {
        if !self.views.read_copy_component {
            return Ok(());
        }
        self.screen_copy_name(n)
    }
    /// Only [`Input::declaration_name`] makes names with the reserved component [`COPY`]: a copy minted in the current
    /// view, or an installed copy that the view resolves a display name to, which the declaration then redeclares.
    /// An unknown handle is left to the declaration's own validation.
    pub(crate) fn screen_copy_name(&self, n: Name) -> Result<()> {
        if self.env.name_keys().try_get(n as usize).is_none() {
            return Ok(());
        }
        if has_copy_component(&self.env, n) && !self.views.minted.contains_key(&n) && !self.views.copy_of.contains_key(&n) {
            return Err(format!("invalid declaration '{}', it uses the reserved component '{COPY}'", self.env.names()[n as usize]).into());
        }
        Ok(())
    }
    pub(crate) fn screen_copy_names(&self, names: &[Name]) -> Result<()> {
        let mut i = 0;
        while i < names.len() {
            self.screen_copy_name(names[i])?;
            i += 1;
        }
        Ok(())
    }
    pub fn in_module(&self) -> bool {
        self.views.current.is_some()
    }
    pub(super) fn native_module_name(&self, module: u32) -> Option<&str> {
        self.views.native_modules.get(&module).map(Arc::as_ref)
    }
    pub(super) fn native_module_index(&self, name: &str) -> Option<u32> {
        self.views.native_indices.get(name).copied()
    }
    pub fn artifact_imports(&self, module: u32, dependency: u32) -> bool {
        let Some(&module) = self.views.modules.get(&module) else { return false };
        let Some(&dependency) = self.views.modules.get(&dependency) else { return false };
        module != dependency && self.views.includes(module, dependency)
    }
    pub(super) fn has_unowned_declarations(&self) -> bool {
        self.env.decls().len() != self.views.owner.len()
    }
    pub(super) fn current_module_is(&self, module: u32) -> bool {
        self.views.current.is_some_and(|ordinal| self.views.modules.get(&module) == Some(&ordinal))
    }
    pub(super) fn committed_display_name(&self, name: Name) -> Name {
        self.views.copy_of.get(&name).copied().unwrap_or(name)
    }
    pub(super) fn artifact_has_copy_component(&self, name: Name) -> bool {
        has_copy_component(&self.env, name)
    }
    pub(super) fn register_artifact_declaration(&mut self, name: Name, display: Name) {
        self.views.register(name, display, &self.env);
    }
    /// Resolve an already elaborated declaration identity in the current view.
    pub(crate) fn get_dependency(&self, name: Name) -> Result<&Decl> {
        self.check_dependency_visibility(name)?;
        self.env.get(name)
    }
    pub(crate) fn check_dependency_visibility(&self, name: Name) -> Result<()> {
        if !self.views.visible(name) {
            return Err(self.env.unknown_constant(name));
        }
        Ok(())
    }
    /// Record the declarations `names`, just installed in the current module, with the recursors generated for
    /// the inductive `types` among them (`T.rec`, and the nested `T.rec_i` of the first).
    pub(crate) fn register_installed(&mut self, names: &[Name], types: &[Name]) {
        let mut installed = names.to_vec();
        let mut i = 0;
        while i < types.len() {
            installed.push(self.env.str_name(types[i], "rec"));
            i += 1;
        }
        if let Some(&first) = types.first() {
            let Ok(Decl { kind: Kind::Inductive { nested, .. }, .. }) = self.env.get(first) else {
                unreachable!("the accepted package installed its first inductive")
            };
            let nested = *nested;
            let mut k = 0;
            while k < nested {
                k += 1;
                let mut suffix = String::from("rec_");
                crate::env::push_decimal(&mut suffix, k as u64);
                installed.push(self.env.str_name(first, &suffix));
            }
        }
        let mut i = 0;
        while i < installed.len() {
            let n = installed[i];
            i += 1;
            let display = self.display_name(n);
            self.views.register(n, display, &self.env);
        }
        if self.views.current.is_some_and(|module| self.views.identities[module as usize].is_some()) {
            self.views.installed_blocks.push(installed);
        }
    }
}

#[cfg(test)]
#[path = "views_tests.rs"]
mod tests;
