//! Command state shared by the running elaborator, editor restarts and deferred consumers.
#![forbid(unsafe_code)]

use super::{
    HeldRealization, LocalEntries, MarkedMeta, PersistentMap, PersistentSet, Realization,
    RealizationOwner, Scope, command, predef, syntax_cmds,
};
use crate::{name::Name, shared::Shared, syntax::Syntax};

/// The lexical scope and declaration metadata left by a command. All growing collections
/// are persistent or copy-on-write. A reader keeps this value as long as it needs the
/// command's view, independently of term backtracking and of later command results.
///
/// A linter's input also carries the task-local quotation context, messages and frozen
/// Lean environment. An editor restart has its own parser and kernel checkpoints.
#[derive(Clone, Default)]
pub struct CommandState {
    roots: CommandRoots,
    pub(super) realized_by: Realizations,
    /// What the file's commands left that can act when it is dropped: the cancellation tokens of their snapshot tasks, as a
    /// dropped token cancels like one that is set, and the values Lean code put into their info trees. Stock's snapshot tree
    /// holds them as long as it has the command: to the end of the file, or until an edit replaces the command.
    held: im::Vector<lean_rt::obj::Obj>,
}

impl std::ops::Deref for CommandState {
    type Target = CommandRoots;
    fn deref(&self) -> &Self::Target { &self.roots }
}

impl std::ops::DerefMut for CommandState {
    fn deref_mut(&mut self) -> &mut Self::Target { &mut self.roots }
}

pub(super) type ModUse = (Name, bool, bool);

/// Who recorded the entries of `extraModUses`. The synchronous extension exports all of them. Its local state has only
/// those of the command prefix and of the proof whose branch it is.
#[derive(Clone, Default)]
pub(super) struct ModUses {
    /// For each entry who recorded it, in the order of the module's records.
    settled: PersistentMap<ModUse, Shared<Vec<Recorded>>>,
    /// Whether a proof is among them.
    by_proofs: bool,
    /// Writes in the current command still subject to tactic backtracking
    /// and Lean environment selection.
    pending: Option<LocalEntries<(ModUse, Recorded)>>,
    /// Names the content: every change draws a new one, and a copy keeps it.
    stamp: u64,
}

#[derive(Clone, Copy)]
struct Recorded {
    /// The proof that recorded it, or none for the command prefix.
    proof: Option<Name>,
    /// Its content's stamp (`ModUses::stamp`): later ones are larger.
    stamp: u64,
    /// A proof records only what it doesn't see. So the environments in which the prefix recorded the entry through this
    /// stamp are gone.
    gone: u64,
}

impl Recorded {
    fn join(self, all: &mut Vec<Self>) {
        if self.proof.is_some() { all.retain(|r| r.proof.is_some() || r.stamp > self.gone); }
        all.push(self);
    }

    /// Whether the branch of `proof` sees it.
    fn seen_by(&self, proof: Option<Name>) -> bool { self.proof.is_none() || self.proof == proof }
}

impl ModUses {
    fn changed(&mut self) -> u64 {
        static STAMPS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        self.stamp = STAMPS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        self.stamp
    }

    /// The content's stamp when a proof recorded any entry, so that [`Self::hidden`] can hold of one.
    pub(super) fn proofs_stamp(&self) -> Option<u64> {
        let recorded = self.by_proofs
            || self.pending.as_ref().is_some_and(|pending| pending.iter().any(|(_, r)| r.proof.is_some()));
        recorded.then_some(self.stamp)
    }

    fn recorded(&self, key: ModUse) -> std::borrow::Cow<'_, [Recorded]> {
        let mut all = std::borrow::Cow::Borrowed(self.settled.get(&key).map_or(&[][..], |all| &all[..]));
        for &(entry, recorded) in self.pending.iter().flat_map(|pending| pending.iter()) {
            if entry == key { recorded.join(all.to_mut()); }
        }
        all
    }

    pub(super) fn record(&mut self, key: ModUse, proof: Option<Name>, layer: crate::record::RecordLayer) {
        let stamp = self.changed();
        self.pending.get_or_insert_with(Default::default).push((key, Recorded { proof, stamp, gone: stamp }), layer);
    }

    /// An entry that the proof recorded in the branch that it forked from `start`, which joins the module's.
    pub(super) fn merge_proof(&mut self, key: ModUse, proof: Name, start: &Self) {
        let recorded = Recorded { proof: Some(proof), stamp: self.changed(), gone: start.stamp };
        match &mut self.pending {
            Some(pending) => pending.push((key, recorded), crate::record::MODULE_LAYER),
            None => self.settle_one(key, recorded),
        }
    }

    fn settle_one(&mut self, key: ModUse, recorded: Recorded) {
        recorded.join(self.settled.entry(key).or_default());
        self.by_proofs |= recorded.proof.is_some();
    }

    pub(super) fn select_layers(&mut self, visibility: &dyn Fn(crate::record::RecordLayer) -> Option<bool>) {
        if let Some(pending) = &mut self.pending {
            pending.select_layers(visibility);
            self.changed();
        }
    }

    /// Commit only the environment selected at the end of the command.
    pub(super) fn settle(&mut self) {
        let Some(pending) = self.pending.take() else { return };
        for &(key, recorded) in pending.iter() { self.settle_one(key, recorded); }
        self.changed();
    }

    /// Whether the entry was recorded, but only by proofs whose branches `proof` (none: the command prefix) does not see.
    pub(super) fn hidden(&self, key: ModUse, proof: Option<Name>) -> bool {
        let recorded = self.recorded(key);
        !recorded.is_empty() && !recorded.iter().any(|r| r.seen_by(proof))
    }

    /// Whether the branch of `proof` sees an entry, for the module's entries in the order in which they were recorded.
    pub(super) fn seen_in(&self, proof: Option<Name>) -> impl FnMut(ModUse) -> bool + '_ {
        let mut all: rustc_hash::FxHashMap<ModUse, (std::borrow::Cow<'_, [Recorded]>, usize)> = Default::default();
        move |key| {
            let (recorded, at) = all.entry(key).or_insert_with(|| (self.recorded(key), 0));
            *at += 1;
            recorded.get(*at - 1).is_none_or(|r| r.seen_by(proof))
        }
    }
}

/// A module-local set of names whose writes during the current command belong to their
/// `RecordLayer`, so Lean environment restores (`setEnv` / `withoutModifyingEnv`) drop
/// registrations made on discarded branches, can re-select them if another saved environment
/// still sees that layer, and `take_effects` settles the surviving entries.
#[derive(Clone, Default)]
pub struct LayeredNameSet {
    committed: PersistentSet<Name>,
    pending: Option<LocalEntries<Name>>,
}

impl LayeredNameSet {
    pub fn contains(&self, n: &Name) -> bool {
        self.committed.contains(n) || self.pending.as_ref().is_some_and(|p| p.iter().any(|x| x == n))
    }

    pub fn insert(&mut self, n: Name, layer: crate::record::RecordLayer) -> bool {
        if self.contains(&n) {
            return false;
        }
        self.pending.get_or_insert_with(Default::default).push(n, layer);
        true
    }

    pub fn select_layers(&mut self, visibility: &dyn Fn(crate::record::RecordLayer) -> Option<bool>) {
        if let Some(pending) = &mut self.pending {
            pending.select_layers(visibility);
        }
    }

    pub fn settle(&mut self) {
        let Some(pending) = self.pending.take() else { return };
        for &n in pending.iter() {
            self.committed.insert(n);
        }
    }
}

/// The roots a reader can use without entering the command's runtime.
#[derive(Clone, Default)]
pub struct CommandRoots {
    pub(super) definitions: DefinitionMetadata,
    pub scope: Shared<Scope>,
    /// The enclosing scopes, outermost first.
    pub scopes: Shared<Vec<command::OuterScope>>,
    /// What the outermost scope is (`OuterScope::opening`): 0 for that of the file.
    pub outermost_opening: u64,
    /// The namespaces this file registered, layered so discarded Lean environments drop theirs.
    pub file_namespaces: LayeredNameSet,
    /// Where each declaration the module added was added (`addDecl`'s reference), for the kernel's later refusal.
    pub(super) decl_refs: PersistentMap<Name, Syntax>,
    /// The declarations added while elaboration errors were suppressed (after a parse error), whose kernel refusal
    /// Lean's `addDecl` logs into the suppressed log.
    pub(super) suppressed_decls: PersistentSet<Name>,
    /// The options each of the module's declarations was made under, native and Lean's: its realizations run under
    /// them, as Lean's realization context keeps the options `enableRealizationsForConst` saw.
    pub(super) declaration_options: PersistentMap<Name, (crate::meta::Opts, super::lean_meta::ScopeOptions)>,
    /// The declarations the command gave `@[extern]` (Lean's `isExtern`), layered with the environment.
    pub extern_decls: LayeredNameSet,
    /// The module's declarations marked `meta` (Lean's `markMeta`).
    pub marked_meta: MarkedMeta,
    /// The equation theorems registered for their definitions by `getEqnsFor?` in the module's environment, each
    /// with its definition (Lean's `eqnsExt` `mapInv`, not exported).
    pub(super) eqn_thm_owner: PersistentMap<Name, Name>,
    /// The module's realizations made on an asynchronous proof's branch only: a later declaration's branch lacks them,
    /// and its `realizeConst` realizes them again.
    pub(super) async_realized: PersistentSet<Name>,
    /// Realizations requested on the main branch after reading a proof
    /// but before its declarations reached the module's ordered journal.
    pub(super) main_projections: PersistentSet<Name>,
    /// Realizations asynchronous proofs made whose names are not reserved. While `async_realized` has one too, only
    /// its proof's branch does: the module's environment finds what a proof realized by its reserved name alone.
    pub(super) unreserved_in_proof: PersistentSet<Name>,
    /// The map-declaration entries that commands of the module made for realizations on proofs' branches alone: the
    /// module exports one once the main branch realizes its declaration too.
    pub(super) branch_only_entries: PersistentMap<Name, crate::record::Record>,
    /// The module's private realizations the public view finds through `allRealizations` only: `addDecl` leaves
    /// them out of the public `asyncConstsMap` collection.
    /// Each with the constant of the module that it is realized for, whose realization context can export it; none when
    /// that is an imported constant.
    pub(super) private_realizations: PersistentMap<Name, Option<Name>>,
    /// The realizations a restore of the environment took back and no request realized again since: the restored
    /// environment lacks them, so the next request realizes them again (Lean's realization context hands back their
    /// constants and the environment takes them anew).
    pub(super) dropped_realized: PersistentSet<Name>,
    /// The constants each theorem elaborated on a branch of its own added there, in the order the module has them,
    /// itself among them: the theorem's nested constants in Lean's `Environment.asyncConstsMap`.
    pub proof_branches: PersistentMap<Name, std::sync::Arc<[Name]>>,
    /// The constants of `realized_by`: the module's, whichever Lean environment branch realized them, as Lean
    /// memoizes a realization for every branch.
    pub(super) realized_consts: PersistentSet<Name>,
    pub(super) realization_env_len: PersistentMap<Name, usize>,
    pub(super) realization_owners_generation: u64,
    /// The branch visibility of `extraModUses`, independently of the order
    /// in which proof jobs delivered their contributions to the journal.
    pub(super) mod_uses: ModUses,
    /// Matcher and auxiliary lemma limits at the point a declaration enables realizations.
    pub(super) realization_offsets: PersistentMap<Name, (usize, usize)>,
    /// The module's global and scoped (with their namespace) native macros, by declaration order.
    pub(super) module_macros: LocalEntries<(u64, Option<Name>, std::sync::Arc<syntax_cmds::native_macro::NativeMacro>)>,
    /// The declaration order of the module's native macros.
    pub(super) macro_seq: u64,
    /// The constants `addAndCompileUnsafe` added (`_unsafe_rec` cliques and `unsafe` definitions), which have no
    /// realization context.
    pub(super) unsafe_cliques: PersistentSet<Name>,
    pub(super) equation_views: predef::EquationViews,
    /// The module's constants with a realization context (`enableRealizationsForConst`), from where Lean's elaborators
    /// and Lean code give them one, each with its place in the order they got one: only these, and imported constants,
    /// have constants realized for them.
    pub(super) realizations_enabled: PersistentMap<Name, RealizationsEnabled>,
    /// The module's entries of the realizations its environment does not hold: made on a branch Lean code left, they
    /// stay memoized and return to the module when a request replays them into its environment.
    pub(super) held_realizations: PersistentMap<Name, HeldRealization>,
    /// The constant each realized constant was realized for (`realizeConst`'s `forConst`), and the realized constants
    /// of each: a realization lives in the context of its constant, and leaves with it.
    pub(super) realized_for: PersistentMap<Name, Vec<(Option<usize>, RealizationOwner)>>,
    pub(super) realizations_of: PersistentMap<Name, Vec<Name>>,
}

/// The realization contexts of the constants of one name.
#[derive(Clone)]
pub(super) struct RealizationsEnabled {
    /// The place of the first in the order the constants got theirs.
    pub(super) at: usize,
    contexts: Vec<RealizationOptions>,
}

/// What the realization context of one declaration keeps of its options.
#[derive(Clone, Copy)]
struct RealizationOptions {
    /// The declaration's installation, none when it got the context before it was installed.
    installation: Option<usize>,
    /// The length of the environment then: a declaration installed later has no lower index.
    env_len: usize,
    /// `backward.privateInPublic`, under which private realizations are exported.
    private_in_public: bool,
}

impl RealizationsEnabled {
    pub(super) fn new(at: usize) -> Self { Self { at, contexts: Vec::new() } }

    fn options(&self, installation: Option<usize>) -> Option<&RealizationOptions> {
        self.contexts.iter().rfind(|c| installation.is_some() && c.installation == installation)
            .or_else(|| self.contexts.iter().filter(|c| c.installation.is_none() && installation.is_none_or(|i| c.env_len <= i))
                .max_by_key(|c| c.env_len))
    }

    /// Enable realizations for the declaration at `installation`, which keeps the context it has.
    pub(super) fn enable(&mut self, installation: Option<usize>, env_len: usize, private_in_public: bool) {
        if installation.is_some() && self.options(installation).is_some() { return; }
        // Those of an environment at least as long are of attempts it no longer has.
        self.contexts.retain(|c| installation.is_some() || c.installation.is_some() || c.env_len < env_len);
        self.contexts.push(RealizationOptions { installation, env_len, private_in_public });
    }

    /// `backward.privateInPublic` in the context of the declaration at `installation`.
    pub(super) fn private_in_public(&self, installation: Option<usize>) -> bool {
        self.options(installation).is_some_and(|c| c.private_in_public)
    }
}

/// Metadata attached to constants in the environment. A file starts with the
/// definitions of its dependencies, including those installed from checkpoints.
#[derive(Clone, Default)]
pub(super) struct DefinitionMetadata {
    /// Lean's `defHeightOverrideExt`: the heights `getMaxHeight` takes for the structural `_f` helpers, abbreviations.
    /// Keyed by `(decl, owner_module)` so sibling modules declaring the same name stay isolated.
    pub(super) height_overrides: PersistentMap<(Name, Name), u32>,
    /// Structural and well-founded recursion metadata (`Structural.eqnInfoExt`
    /// and `WF.eqnInfoExt`) of the environment, indexed by `(function, owner_module)`.
    /// Local definitions, stand-in installs, and workspace checkpoints
    /// live here; immutable dependency-snapshot cliques live lazily in `rec_eqn_base`.
    pub(super) rec_eqn_infos: PersistentMap<(Name, Name), std::sync::Arc<predef::fun_ind::RecEqnInfo>>,
    /// Lazily queried binary index of the dependency snapshot's recursion cliques (`set-data.bin`).
    pub(super) rec_eqn_base: Option<std::sync::Arc<predef::fun_ind::BaseRecEqnIndex>>,
    /// The fixpoint information of the functions defined by `partial_fixpoint` and its lattice variants
    /// (`PartialFixpoint.eqnInfoExt`), keyed by `(function, owner_module)`.
    pub(super) pf_eqn_infos: PersistentMap<(Name, Name), std::sync::Arc<predef::partial_fixpoint::EqnInfo>>,
    /// The argument correspondences of native functional principles, keyed by `(induct_name, owner_module)`.
    pub(super) fun_ind_infos: PersistentMap<(Name, Name), predef::fun_ind::FunIndInfo>,
}

/// Lean replays a realization's snapshot task with its constants. The entries are
/// immutable native data. A task may contain a callback into its originating
/// runtime, so the two roots are updated together and projected only as a unit.
#[derive(Clone, Default)]
pub(super) struct Realizations {
    entries: PersistentMap<Name, Realization>,
    tasks: PersistentMap<Name, lean_rt::obj::Obj>,
}

impl std::ops::Deref for Realizations {
    type Target = PersistentMap<Name, Realization>;
    fn deref(&self) -> &Self::Target { &self.entries }
}

impl Realizations {
    pub(super) fn insert(&mut self, n: Name, value: Realization, task: Option<lean_rt::obj::Obj>) {
        self.entries.insert(n, value);
        if let Some(task) = task {
            self.tasks.insert(n, task);
        } else {
            self.tasks.remove(&n);
        }
    }

    pub(super) fn snapshot(&self, n: &Name) -> Option<lean_rt::obj::Obj> {
        self.tasks.get(n).cloned()
    }

    pub(super) fn set_snapshot(&mut self, n: Name, task: Option<lean_rt::obj::Obj>) {
        if !self.entries.contains_key(&n) {
            return;
        }
        if let Some(task) = task {
            self.tasks.insert(n, task);
        } else {
            self.tasks.remove(&n);
        }
    }

    pub(super) fn remove(&mut self, n: &Name) {
        self.entries.remove(n);
        self.tasks.remove(n);
    }

    pub(super) fn forget_containing(&mut self, left: &[Name]) {
        self.entries.retain(|_, r| !r.consts.iter().any(|m| left.contains(m)));
        self.tasks.retain(|n, _| self.entries.contains_key(n));
    }
}

#[derive(Clone)]
pub(super) struct PublishedCommand {
    roots: CommandRoots,
    entries: PersistentMap<Name, Realization>,
}

impl PublishedCommand {
    pub(super) fn mod_uses(&self) -> &ModUses { &self.roots.mod_uses }

    pub(super) fn into_local(self) -> CommandState {
        CommandState {
            roots: self.roots,
            realized_by: Realizations { entries: self.entries, tasks: Default::default() },
            held: Default::default(),
        }
    }
}

impl CommandState {
    pub(super) fn hold(&mut self, values: impl IntoIterator<Item = lean_rt::obj::Obj>) { self.held.extend(values); }

    /// Let go of what the commands hold. Whether they hold more than `kept`, the state after an earlier one.
    pub(super) fn release_held(&mut self, kept: &Self) -> bool { std::mem::take(&mut self.held).len() > kept.held.len() }

    /// Whether the module's environment lacks the realization `n`: only the branch of a proof has it.
    pub(super) fn on_proof_branch_alone(&self, n: Name) -> bool {
        self.async_realized.contains(&n) && self.unreserved_in_proof.contains(&n)
    }

    /// Whether the module exports `record`, an entry of a map declaration extension only if the module's environment has
    /// its declaration.
    pub(super) fn exports_entry(&self, record: &crate::record::Record) -> bool {
        use crate::record::Record;
        !matches!(record, Record::FunIndInfo { name, .. } | Record::CongrKinds { name, .. } if self.on_proof_branch_alone(*name))
    }

    /// Whether the module exports `record` so far (`exports_entry`): an entry it does not is kept in
    /// `branch_only_entries`.
    pub(super) fn exports_declaration_entry(&mut self, record: &crate::record::Record) -> bool {
        let exports = self.exports_entry(record);
        if !exports && let Some((_, name)) = record.declaration_key() {
            self.branch_only_entries.insert(name, record.clone());
        }
        exports
    }

    /// A snapshot task has to be replayed by the runtime that created it.
    pub(super) fn publish(&self) -> Option<PublishedCommand> {
        self.realized_by.tasks.is_empty().then(|| PublishedCommand {
            roots: self.roots.clone(),
            entries: self.realized_by.entries.clone(),
        })
    }

    /// Start a fresh file in the same engine. Cache generations belong to the engine,
    /// so two files must not reuse a realization cache generation.
    pub(super) fn begin_file(&mut self, red: &crate::info::Reducibility) {
        let mut next = Self::default();
        next.definitions = std::mem::take(&mut self.definitions);
        next.equation_views.new_file(red);
        self.install(next);
    }

    /// Resume editing from this boundary. Invalidate caches filled on the discarded suffix,
    /// even when the next command repeats the same changes to realization owners.
    pub(super) fn resume(&mut self, saved: &Self) {
        self.install(saved.clone());
    }

    fn install(&mut self, mut next: Self) {
        next.realization_owners_generation = self.realization_owners_generation.max(next.realization_owners_generation) + 1;
        *self = next;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{elab::Elab, env::{Env, Store}, meta::Meta, syntax::{Info, Node}};

    #[test]
    fn publishing_a_command_preserves_the_whole_realization_result() {
        let mut st = Store::empty();
        let name = st.names.of("a");
        let nested = st.names.of("a.nested");
        let memo = || Realization { consts: vec![name, nested].into(), records: Vec::new().into() };
        let mut state = CommandState::default();
        let task = || lean_rt::obj::Obj::scalar(7);
        state.realized_by.insert(name, memo(), Some(task()));
        let saved = state.clone();
        assert!(state.publish().is_none());
        state.realized_by.insert(name, memo(), None);
        let reader = state.publish().unwrap();
        state.realized_by.remove(&name);
        let reader = std::thread::spawn(move || {
            assert_eq!(reader.entries[&name].consts.as_ref(), &[name, nested]);
            reader
        }).join().unwrap().into_local();
        assert!(reader.realized_by.snapshot(&name).is_none());
        state.resume(&saved);
        assert_eq!(state.realized_by.snapshot(&name).unwrap().borrow().addr(), task().borrow().addr());
        state.realized_by.forget_containing(&[nested]);
        assert!(state.publish().unwrap().entries.is_empty());
        state.resume(&saved);
        state.realized_by.remove(&name);
        assert!(state.publish().unwrap().entries.is_empty());
    }

    #[test]
    fn realization_options_belong_to_a_declaration_of_the_name() {
        let mut enabled = RealizationsEnabled::new(0);
        // An abandoned attempt at 10, then one that is installed at 12, after an auxiliary of its own.
        enabled.enable(None, 10, true);
        assert!(enabled.private_in_public(None));
        enabled.enable(None, 11, false);
        assert!(!enabled.private_in_public(None));
        assert!(!enabled.private_in_public(Some(12)));
        // The first declaration was installed at 10 and can be selected again.
        assert!(enabled.private_in_public(Some(10)));
        // An installed declaration keeps its context.
        enabled.enable(Some(12), 20, true);
        assert!(!enabled.private_in_public(Some(12)));
        enabled.enable(Some(9), 20, true);
        enabled.enable(Some(9), 21, false);
        assert!(enabled.private_in_public(Some(9)));
        // An attempt at the same place replaces the one before it.
        enabled.enable(None, 11, true);
        assert!(enabled.private_in_public(Some(12)));
    }

    #[test]
    fn a_late_proof_does_not_hide_the_owners_module_use() {
        let mut uses = super::ModUses::default();
        let key = (Name(1), false, false);
        uses.record(key, Some(Name(2)), crate::record::MODULE_LAYER);
        let snapshot = uses.clone();
        assert!(uses.hidden(key, None));
        assert!(uses.hidden(key, Some(Name(3))));
        assert!(!uses.hidden(key, Some(Name(2))));
        uses.record(key, None, crate::record::MODULE_LAYER);
        uses.merge_proof(key, Name(3), &snapshot);
        assert!(!uses.hidden(key, None));
        assert!(snapshot.hidden(key, Some(Name(3))));
    }

    #[test]
    fn a_discarded_module_use_does_not_make_a_proof_use_visible() {
        let mut uses = super::ModUses::default();
        let key = (Name(1), false, false);
        uses.record(key, None, crate::record::MODULE_LAYER);
        // A temporary Lean environment registered the key and was
        // discarded. The next proof sees it absent and adds it again.
        let start = uses.clone();
        let mut inline = start.clone();
        inline.record(key, Some(Name(2)), crate::record::MODULE_LAYER);
        uses.merge_proof(key, Name(2), &start);
        for state in [&inline, &uses] {
            assert!(state.hidden(key, None));
            assert!(state.hidden(key, Some(Name(3))));
            assert!(!state.hidden(key, Some(Name(2))));
        }
        uses.record(key, None, crate::record::MODULE_LAYER);
        uses.merge_proof(key, Name(3), &start);
        // Those of the first proof, the command and the second proof: the discarded one is gone, the later one stays.
        for _ in 0..2 {
            let seen = |proof: Option<Name>| [key; 3].map(uses.seen_in(proof));
            assert_eq!(seen(None), [false, true, false]);
            assert_eq!(seen(Some(Name(2))), [true, true, false]);
            assert_eq!(seen(Some(Name(3))), [false, true, true]);
            assert!(!uses.hidden(key, None));
            uses.settle();
        }
    }

    #[test]
    fn hidden_record_layer_does_not_expose_proof_mod_use_on_main_branch() {
        let mut uses = super::ModUses::default();
        let key = (Name(1), false, false);
        uses.record(key, Some(Name(2)), crate::record::MODULE_LAYER);
        uses.settle();
        assert!(uses.hidden(key, None));
        uses.record(key, None, 7);
        let at_fork = uses.clone();
        assert!(!uses.hidden(key, None));
        uses.select_layers(&|layer| (layer == 7).then_some(false));
        assert!(uses.hidden(key, None));
        uses.merge_proof(key, Name(3), &at_fork);
        uses.settle();
        assert!(uses.hidden(key, None));
        assert!(!uses.hidden(key, Some(Name(2))));
        assert!(!uses.hidden(key, Some(Name(3))));
    }

    #[test]
    fn a_branch_sees_its_own_occurrences_and_the_prefixs() {
        let mut uses = super::ModUses::default();
        let (key, other) = ((Name(1), false, false), (Name(9), false, false));
        for proof in [2, 3] { uses.record(key, Some(Name(proof)), crate::record::MODULE_LAYER); }
        uses.record(other, Some(Name(3)), crate::record::MODULE_LAYER);
        uses.settle();
        uses.record(key, None, crate::record::MODULE_LAYER);
        let list = [key, key, other, key];
        let seen = |uses: &super::ModUses, proof: Option<Name>| list.map(uses.seen_in(proof));
        assert_eq!(seen(&uses, None), [false, false, false, true]);
        assert_eq!(seen(&uses, Some(Name(2))), [true, false, false, true]);
        assert_eq!(seen(&uses, Some(Name(3))), [false, true, true, true]);
        uses.settle();
        assert_eq!(seen(&uses, Some(Name(3))), [false, true, true, true]);
    }

    #[test]
    fn a_restored_request_keeps_an_earlier_public_view_of_a_pending_proof() {
        let mut elab = Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Default::default()));
        use crate::branch_terms::{BranchDeclarations, BranchRealizations, BranchTerms, TermRoots};
        use crate::env::{Block, Const, Kind, LazyExpr, Proof, ProofValue};
        let m = &mut elab.m;
        let name = m.st.names.of("t");
        let n = m.st.names.of("f.eq_1");
        let ty = m.st.prop();
        let ty = m.st.persist(ty).unwrap();
        let realized = Const { name: n, lparams: Vec::new(), ty, unsafe_: false, kind: Kind::Axiom };
        let constants = crate::build::const_section::write(&m.st, &[&realized], &m.env);
        let (proof, writer) = Proof::channel();
        let index = m.env.len();
        m.env.push_with_proof(Const {
            name, lparams: Vec::new(), ty, unsafe_: false,
            kind: Kind::Thm { value: LazyExpr::Pending(index), all: Block::Alone },
        }, Some(proof));
        writer.finish(Some(ProofValue {
            value: BranchTerms::relative(&m.st, &TermRoots { exprs: vec![ty], ..Default::default() }),
            nested: Some(BranchDeclarations {
                terms: BranchTerms::relative(&m.st, &TermRoots::default()),
                entries: Vec::new(), records: Vec::new(),
                realizations: BranchRealizations { constants, exports: vec![crate::modules::Exported::AsIs] }.into(),
            }.into()),
        }));
        assert!(m.env.value(&m.st, m.env.at_eager(index)).is_some());
        assert!(elab.projected_realization(n));
        elab.note_realized(n);
        assert!(elab.command.main_projections.contains(&n));
        elab.branch_realized.clear();
        let mark = elab.realized_undo.len();
        elab.note_realized(n);
        elab.restore_async_views(mark, &[n].into_iter().collect());
        assert!(elab.command.main_projections.contains(&n));
        assert!(!elab.branch_realized.contains(&n));
        elab.restore_async_views(0, &[n].into_iter().collect());
        assert!(!elab.command.main_projections.contains(&n));
    }

    /// A realization that a proof made first, asked for by an alternative that fails and by the next: the module exports
    /// its entry with the request that stays.
    #[test]
    fn a_proofs_entry_is_exported_by_the_request_that_stays() {
        let mut elab = Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Default::default()));
        elab.in_file = true;
        let n = elab.m.st.names.of("f._unary.induct");
        let entry = crate::record::Record::FunIndInfo { name: n, fun_name: elab.m.st.names.of("f._unary"), level_mask: Vec::new(), params: vec!["target".into()] };
        elab.command.async_realized.insert(n);
        elab.command.unreserved_in_proof.insert(n);
        assert!(!elab.command.exports_declaration_entry(&entry));
        let start = elab.save_env();
        elab.note_realized(n);
        assert!(elab.command.exports_declaration_entry(&entry) && elab.effects.entries.contains(&entry));
        let asked = elab.env_forward(&start);
        elab.restore_env(&start);
        assert!(!elab.command.exports_declaration_entry(&entry) && !elab.effects.entries.contains(&entry));
        elab.note_realized(n);
        assert!(elab.command.exports_declaration_entry(&entry) && elab.effects.entries.contains(&entry));
        elab.restore_env(&start);
        elab.replay_env(&asked);
        assert!(elab.command.exports_declaration_entry(&entry) && elab.effects.entries.contains(&entry));
    }

    #[test]
    fn readers_keep_their_lexical_scope_and_declaration_sites() {
        let mut elab = Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Default::default()));
        let outer = elab.m.st.names.of("Outer");
        let inner = elab.m.st.names.of("Inner");
        let decl = elab.m.st.names.of("first");
        let site = |pos| Syntax::with_info(Node::Atom("first".into()), Info::Synth { pos, end: pos + 5, canonical: true });
        let live = &mut elab.command;
        live.scope.ns = outer;
        let saved = live.scope.clone();
        live.scopes.push(command::OuterScope { id: 1, opening: 1, header: inner, saved, local_attrs_from: None });
        live.scope.ns = inner;
        live.decl_refs.insert(decl, site(12));
        live.marked_meta.insert(decl);
        live.definitions.height_overrides.insert((decl, Name::ANON), 3);
        live.realizations_enabled.insert(decl, RealizationsEnabled::new(0));
        live.realization_offsets.insert(decl, (1, 2));
        let lint = live.clone();
        let restart = elab.save_command_snapshot();
        let live = &mut elab.command;
        assert!(Shared::ptr_eq(&lint.scope, &live.scope));
        assert!(Shared::ptr_eq(&lint.scopes, &live.scopes));
        assert!(lint.decl_refs.ptr_eq(&live.decl_refs));

        live.scope.ns = outer;
        live.scopes[0].saved.ns = Name::ANON;
        live.decl_refs.insert(decl, site(41));
        live.suppressed_decls.insert(decl);
        live.marked_meta.truncate(0);
        live.proof_branches.insert(decl, vec![decl].into());
        live.definitions.height_overrides.insert((decl, Name::ANON), 4);
        live.realizations_enabled.clear();
        live.realization_owners_generation = 11;
        assert_eq!(lint.scope.ns, inner);
        assert_eq!(lint.scopes[0].saved.ns, outer);
        assert_eq!(lint.decl_refs[&decl].head_pos(), Some(12));
        assert!(!lint.suppressed_decls.contains(&decl));
        assert!(lint.marked_meta.contains(&decl));
        assert!(lint.proof_branches.is_empty());

        live.realization_offsets.insert(inner, (7, 9));
        live.mod_uses.record((outer, false, false), Some(inner), crate::record::MODULE_LAYER);
        elab.unlinted_realizations.insert(inner);
        elab.realizations_off.insert(inner, vec![inner].into());
        elab.realized_undo.push(crate::elab::RealizationUndo {
            name: inner, branch: false, asynchronous: true, added_projection: false, export: None,
        });
        elab.restore_command_snapshot(&restart);
        let resumed = &elab.command;
        assert_eq!(resumed.scope.ns, inner);
        assert_eq!(resumed.scopes[0].saved.ns, outer);
        assert!(resumed.decl_refs.ptr_eq(&lint.decl_refs));
        assert!(resumed.marked_meta.contains(&decl));
        assert_eq!(resumed.definitions.height_overrides[&(decl, Name::ANON)], 3);
        assert!(resumed.realizations_enabled.ptr_eq(&lint.realizations_enabled));
        assert_eq!(resumed.realization_offsets[&decl], (1, 2));
        assert!(!resumed.realization_offsets.contains_key(&inner));
        assert!(!resumed.mod_uses.hidden((outer, false, false), None));
        assert!(elab.unlinted_realizations.is_empty());
        assert!(elab.realizations_off.is_empty());
        assert!(resumed.proof_branches.is_empty());
        assert!(!resumed.async_realized.contains(&inner));
        assert!(!resumed.dropped_realized.contains(&inner));
        assert!(resumed.realization_owners_generation > 11);
        assert!(Shared::ptr_eq(&resumed.scope, &lint.scope));
        let generation = resumed.realization_owners_generation;
        elab.new_file(outer, true);
        assert!(elab.command.realization_owners_generation > generation);
        assert!(elab.command.decl_refs.is_empty());
        assert!(elab.command.realizations_enabled.is_empty());
        assert!(elab.command.definitions.height_overrides.ptr_eq(&lint.definitions.height_overrides));
        assert_eq!(elab.command.definitions.height_overrides[&(decl, Name::ANON)], 3);
        assert_eq!(lint.definitions.height_overrides[&(decl, Name::ANON)], 3);
    }

    #[test]
    fn layered_name_set_and_marked_meta_follow_record_layers() {
        let mut ns = LayeredNameSet::default();
        let kept = Name(1);
        let rolled = Name(2);
        let later = Name(3);
        assert!(ns.insert(kept, crate::record::MODULE_LAYER));
        assert!(ns.insert(rolled, 7));
        assert!(!ns.insert(rolled, 7));
        assert!(ns.contains(&kept));
        assert!(ns.contains(&rolled));
        // Dropping layer 7 hides `rolled` so a later registration at the module layer succeeds.
        ns.select_layers(&|l| (l == 7).then_some(false));
        assert!(ns.contains(&kept));
        assert!(!ns.contains(&rolled));
        assert!(ns.insert(later, crate::record::MODULE_LAYER));
        // Re-selecting layer 7 brings `rolled` back; hiding it again and settling drops `rolled`.
        ns.select_layers(&|l| (l == 7).then_some(true));
        assert!(ns.contains(&rolled));
        ns.select_layers(&|l| (l == 7).then_some(false));
        ns.settle();
        assert!(ns.contains(&kept));
        assert!(!ns.contains(&rolled));
        assert!(ns.contains(&later));
        assert!(ns.insert(rolled, crate::record::MODULE_LAYER));

        let mut meta = MarkedMeta::default();
        assert!(meta.insert_at(kept, crate::record::MODULE_LAYER));
        assert!(meta.insert_at(rolled, 9));
        meta.select_layers(&|l| (l == 9).then_some(false));
        assert!(meta.contains(&kept));
        assert!(!meta.contains(&rolled));
        meta.settle();
        assert!(meta.contains(&kept));
        assert!(!meta.contains(&rolled));
        assert!(meta.insert_at(rolled, crate::record::MODULE_LAYER));
    }
}
