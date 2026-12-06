use crate::declaration::{MutualDefinition, Safety, Signature};
use crate::ingest::{Exact, ExprRecord, Index, LevelRecord, NamePart, Record, exactly, index};
use crate::json::Value;
use crate::nbe::Store;
use crate::node_memo::NodeMemo;
use crate::{check::Result, env::*, term::*};
use num_bigint::BigUint;
use rustc_hash::{FxHashMap, FxHashSet};
use std::io::Read;
use std::num::NonZeroUsize;

/// Exporters normally number records consecutively from zero. Store that
/// prefix directly; arbitrary sparse and unbounded indices keep their exact
/// original keys in the fallback map. No input index controls an allocation.
#[derive(Default)]
struct IndexMap {
    dense: Vec<u32>,
    sparse: FxHashMap<Index, u32>,
    undo: Option<IndexUndo>,
}
#[derive(Default)]
struct IndexUndo {
    dense: usize,
    replacements: Vec<(usize, u32)>,
    sparse: Vec<(Index, Option<u32>)>,
    checkpoints: Vec<(usize, usize, usize)>,
}
impl IndexMap {
    fn get(&self, index: &Index) -> Option<&u32> {
        if let Index::Small(n) = index
            && let Ok(n) = usize::try_from(*n)
            && let Some(value) = self.dense.get(n)
        {
            return Some(value);
        }
        self.sparse.get(index)
    }
    fn contains_key(&self, index: &Index) -> bool {
        self.get(index).is_some()
    }
    fn insert(&mut self, index: Index, value: u32) {
        if let Index::Small(n) = &index
            && let Ok(n) = usize::try_from(*n)
        {
            if n < self.dense.len() {
                if let Some(undo) = &mut self.undo {
                    if n < undo.dense { undo.replacements.push((n, self.dense[n])); }
                }
                self.dense[n] = value;
                return;
            }
            if n == self.dense.len() {
                let old = self.sparse.remove(&index);
                if let Some(undo) = &mut self.undo {
                    if old.is_some() { undo.sparse.push((index, old)); }
                }
                self.dense.push(value);
                return;
            }
        }
        let undo_key = self.undo.as_ref().map(|_| index.clone());
        let old = self.sparse.insert(index, value);
        if let Some(key) = undo_key {
            self.undo.as_mut().unwrap().sparse.push((key, old));
        }
    }
    fn begin(&mut self) {
        if let Some(undo) = &mut self.undo {
            undo.checkpoints.push((undo.dense, undo.replacements.len(), undo.sparse.len()));
            undo.dense = self.dense.len();
        } else {
            self.undo = Some(IndexUndo { dense: self.dense.len(), ..IndexUndo::default() });
        }
    }
    fn commit(&mut self) {
        let undo = self.undo.as_mut().expect("missing index checkpoint");
        if let Some((dense, _, _)) = undo.checkpoints.pop() {
            undo.dense = dense;
        } else {
            self.undo = None;
        }
    }
    fn rollback(&mut self) {
        let undo = self.undo.as_mut().expect("missing index checkpoint");
        let dense = undo.dense;
        let checkpoint = undo.checkpoints.pop();
        let (parent_dense, replacements, sparse) = checkpoint.unwrap_or((0, 0, 0));
        while undo.replacements.len() > replacements {
            let (n, value) = undo.replacements.pop().unwrap();
            self.dense[n] = value;
        }
        self.dense.truncate(dense);
        while undo.sparse.len() > sparse {
            let (key, old) = undo.sparse.pop().unwrap();
            match old {
                Some(value) => { self.sparse.insert(key, value); }
                None => { self.sparse.remove(&key); }
            }
        }
        if checkpoint.is_some() {
            undo.dense = parent_dense;
        } else {
            self.undo = None;
        }
    }
}
impl IndexMap {
    /// The value of an index numbered in the dense prefix.
    #[inline]
    fn next(&self, n: u64) -> Option<u32> {
        self.dense.get(usize::try_from(n).ok()?).copied()
    }
    /// Whether `n` is the next index of the dense prefix and no other index
    /// is mapped.
    #[inline]
    fn fresh(&self, n: u64) -> Option<()> {
        (self.sparse.is_empty() && usize::try_from(n).ok()? == self.dense.len()).then_some(())
    }
}
impl FromIterator<(Index, u32)> for IndexMap {
    fn from_iter<T: IntoIterator<Item = (Index, u32)>>(values: T) -> Self {
        let mut result = Self::default();
        for (index, value) in values {
            result.insert(index, value);
        }
        result
    }
}
pub(crate) fn has_duplicates(names: &[Name]) -> bool {
    let mut seen = FxHashSet::default();
    for &n in names {
        if !seen.insert(n) {
            return true;
        }
    }
    false
}

/// Check the initial record: format metadata and nothing else.
fn metadata(record: Record) -> Result<()> {
    let Record::Other(v) = record else {
        return Err("initial record must contain only metadata".into());
    };
    if !v.is_object() || v.len() != 1 {
        return Err("initial record must contain only metadata".into());
    }
    let version = v
        .field("meta")?
        .field("format")?
        .field("version")?
        .as_str()?;
    let version = version.as_bytes();
    if !(version.len() > 4
        && version.starts_with(b"3.1.")
        && version[4..].iter().all(u8::is_ascii_digit))
    {
        return Err("unsupported export format".into());
    }
    Ok(())
}

/// The kinds of declaration records besides inductives and quotients.
/// The module registry and ownership of a frozen base: its sealed module sequences, shared with every input thawed
/// from it, and its maps.
pub(crate) struct FrozenViews(views::ModuleViews);

#[derive(Clone, Copy, PartialEq)]
enum Constant {
    Axiom,
    Definition,
    Opaque,
    Theorem,
}

/// The module namespace of a declaration identity.
#[derive(Clone, Copy, Eq, PartialEq)]
#[cfg_attr(test, derive(Debug))]
pub(crate) enum ModuleIdentity<'a> {
    Native(&'a str),
    Local(u32),
}

/// A declaration's position in its original module, independent of replay handles.
#[derive(Clone, Copy, Eq, PartialEq)]
#[cfg_attr(test, derive(Debug))]
pub(crate) struct DeclarationIdentity<'a> {
    pub module: ModuleIdentity<'a>,
    pub row: u32,
}

const NON_JOB_OWNER: u32 = u32::MAX - 1;
/// Marker in `DepGraph::owner` for an expression whose dependencies were
/// checked by a non-job declaration (inductive/quotient) but not yet claimed
/// by any queued checking job.
const CHECKED_UNOWNED: u32 = u32::MAX - 2;

#[derive(Default)]
struct DepGraph {
    owner: Vec<u32>,
    name_to_job: Vec<u32>,
    stamp: Vec<u32>,
    in_deg: Vec<u32>,
    out_deg: Vec<u32>,
    edges: Vec<(u32, u32)>,
}

impl DepGraph {
    #[inline]
    fn record_edge(&mut self, dep: u32, user: u32) {
        if dep < user && self.stamp[dep as usize] != user {
            self.stamp[dep as usize] = user;
            self.edges.push((dep, user));
            self.in_deg[user as usize] += 1;
            self.out_deg[dep as usize] += 1;
        }
    }
}

pub struct Input {
    pub(crate) t: Terms,
    pub(crate) env: Environment,
    names: IndexMap,
    levels: IndexMap,
    exprs: IndexMap,
    pub(crate) count: usize,
    threads: NonZeroUsize,
    jobs: Vec<Job>,
    /// When reading a whole export stream, defer checking until `flush()` so
    /// the environment maps are never CoW-cloned mid-stream and all jobs can
    /// be scheduled together in dependency order.
    defer_submit: bool,
    /// Record job dependency edges during `check_dependencies` while reading a
    /// whole non-transactional export stream, avoiding a second 120M-node walk.
    recording_deps: bool,
    dep_graph: DepGraph,
    /// The outcomes of the workers of the batch being checked.
    pending: Vec<Dispatched>,
    /// The in-flight batch: its jobs and schedule, from which the workers' coverage decides it, and what the cold
    /// re-check of a failed reordered batch needs.
    pending_batch: Option<PendingBatch>,
    large_checking_release: bool,
    /// Value stores kept from batch to batch, one per worker.
    stores: Vec<Store>,
    /// The value store of the term-level checks of one inductive or
    /// quotient declaration.
    pub(crate) checks: Store,
    /// The native verdicts of the operations of the frozen base this input was thawed from (`snapshot::thaw`), and
    /// the engine-known names they were checked with: no rollback reaches below the base, so they hold for the
    /// input's life wherever it resolves those names alike, and every store it makes starts with them.
    pub(crate) base_verdicts: (crate::nbe::Known, rustc_hash::FxHashMap<Name, bool>),
    /// The spelling context of what is declared now (`synthetic`), and what it was resolved from: the number of
    /// spelling installations, the current module and the module view's resolution generation.
    context: std::sync::Arc<crate::synthetic::Context>,
    context_source: (u64, Option<u32>, u64),
    /// Whether the next context needs a new generation even if it resolves every spelling alike: a mask, an
    /// ownership change or a rollback changed what an unchanged resolution names.
    context_reset: bool,
    /// The last context generation given.
    generations: u64,
    /// Whether a node's constants were found declared in the current view.
    dependencies: NodeMemo<bool>,
    dep_todo: Vec<Expr>,
    /// Memoized universe-parameter bitmasks for `check_universe_scope`.
    level_param_ids: FxHashMap<Name, u8>,
    level_masks: NodeMemo<Option<u64>>,
    param_mask_table: Vec<u64>,
    param_mask_ids: FxHashMap<u64, u8>,
    expr_param_ok: NodeMemo<u8>,
    param_todo: Vec<Expr>,
    param_marked: Vec<(Expr, u8)>,
    /// The identity of the innermost open checkpoint.
    transaction: Option<u64>,
    dependency_undo: Vec<usize>,
    transaction_failed: bool,
    /// Whether the environment holds the canonical String package. Accepted
    /// declarations are never replaced, so the verdict is kept once it holds,
    /// until a rollback to a prefix before it.
    string_package: bool,
    /// The unsafe or partial definition records read so far of a mutual
    /// block whose members are still to come.
    clique: Option<Clique>,
    /// The module views of a file build.
    views: views::ModuleViews,
    /// Value fingerprints computed so far (`declaration::fingerprint_of`).
    pub(crate) fingerprints: crate::declaration::Fingerprints,
    /// Whether this input checks the declarations a running Lean program adds to an environment of its own imports
    /// (an import root, [`Input::new_root`]), fixed when it is made: it publishes nothing, and it
    /// declares a name the kernel recognizes by its spelling under a copy of its own.
    root: bool,
    /// The module index of an import root's own view, once entered ([`Input::enter_root_view`]).
    root_view: Option<u32>,
}
/// Definition records sharing an `all` list of several names, which Lean
/// adds as one unsafe or partial mutual block. Members follow each other
/// among the declaration records, in `all` order; name, universe and
/// expression records may come between them.
struct Clique {
    all: Vec<Name>,
    safety: Safety,
    defs: Vec<MutualDefinition>,
}
/// A count from the input. Counts are at most `u32::MAX`, so sums of a few
/// of them cannot overflow.
pub(crate) fn uint(v: Value<'_>, k: &str) -> Result<usize> {
    let n = v
        .field(k)?
        .as_u64()
        .map_err(|_| "expected nonnegative integer")?;
    u32::try_from(n)
        .map(|n| n as usize)
        .map_err(|_| "integer too large".into())
}
pub(crate) fn flag(v: Value<'_>, k: &str) -> Result<bool> {
    v.field(k)?
        .as_bool()
        .map_err(|_| format!("expected boolean {k}").into())
}
impl Drop for Input {
    fn drop(&mut self) {
        if !self.pending.is_empty() && !self.t.leased() {
            // An unwind left a stand-in where the terms were moved out, so their leases are not this store's: the
            // workers are joined and nothing is retired.
            for dispatched in std::mem::take(&mut self.pending) {
                let _ = dispatched.handle.wait();
            }
            self.pending_batch = None;
            return;
        }
        let _ = self.finish();
    }
}
impl Input {
    /// An import root's input without declarations (`root`), for a root of no imports.
    pub fn new_root(threads: NonZeroUsize) -> Self {
        Self::new(threads).into_root()
    }
    /// Whether this is an import root's input (`root`).
    pub(crate) fn is_root(&self) -> bool {
        self.root
    }
    /// Whether the current view is an import root's own (not a section's being replayed).
    pub(crate) fn in_root_view(&self) -> bool {
        self.root_view.is_some_and(|m| self.current_module_is(m))
    }
    /// Seal this quiescent input's module views and give what a frozen base keeps of them (`snapshot::freeze`).
    pub(crate) fn freeze_views(&mut self) -> FrozenViews {
        self.views.seal();
        FrozenViews(self.views.share())
    }
    /// Take the module views of a frozen base, as a loaded image's registry gives them (`snapshot::thaw`).
    pub(crate) fn thaw_views(&mut self, frozen: &FrozenViews) {
        self.views = frozen.0.share();
    }
    /// This input as an import root's (`root`): only [`Input::new_root`] and
    /// [`crate::snapshot::load_bootstrap_mapped_root`] make one.
    pub(crate) fn into_root(mut self) -> Self {
        self.root = true;
        self
    }
    /// Refuse reading an export into an import root's input: the readers install declarations as a module's, outside the
    /// root's view and its naming.
    pub(crate) fn ensure_reads(&self) -> Result<()> {
        if self.root {
            return Err("an import root's kernel input reads no export".into());
        }
        Ok(())
    }
    /// Refuse publication from an import root's input: its declarations belong to no module's section or snapshot.
    pub(crate) fn ensure_publishes(&self) -> Result<()> {
        if self.root {
            return Err("an import root's kernel input publishes nothing".into());
        }
        Ok(())
    }
    /// A reader a snapshot may be taken of: no check pending, no transaction or mutual block open, and no failed check
    /// outside a transaction, whose rejected declarations the reader still holds.
    pub(crate) fn ensure_quiescent(&self) -> std::io::Result<()> {
        self.ensure_publishes().map_err(|e| std::io::Error::other(e.to_string()))?;
        if self.jobs.is_empty() && self.pending.is_empty() && self.transaction.is_none() && self.clique.is_none()
            && !self.transaction_failed
        {
            Ok(())
        } else {
            Err(std::io::Error::other("snapshot requires a reader without pending or failed checks"))
        }
    }
    pub fn new(threads: NonZeroUsize) -> Self {
        Self {
            t: Terms::new(),
            env: Environment::new(),
            names: IndexMap::from_iter([(Index::Small(0), 0)]),
            levels: IndexMap::from_iter([(Index::Small(0), 0)]),
            exprs: IndexMap::default(),
            count: 0,
            threads,
            jobs: Vec::new(),
            defer_submit: false,
            recording_deps: false,
            dep_graph: DepGraph::default(),
            pending: Vec::new(),
            pending_batch: None,
            large_checking_release: false,
            stores: Vec::new(),
            checks: Store::default(),
            base_verdicts: (crate::nbe::Known::NONE, rustc_hash::FxHashMap::default()),
            context: std::sync::Arc::new(crate::synthetic::Context::new(0, [None; crate::synthetic::SPELLINGS.len()])),
            context_source: (0, None, 0),
            context_reset: true,
            generations: 0,
            dependencies: NodeMemo::default(),
            dep_todo: Vec::new(),
            level_param_ids: FxHashMap::default(),
            level_masks: NodeMemo::default(),
            param_mask_table: vec![0],
            param_mask_ids: FxHashMap::default(),
            expr_param_ok: NodeMemo::default(),
            param_todo: Vec::new(),
            param_marked: Vec::new(),
            transaction: None,
            dependency_undo: Vec::new(),
            transaction_failed: false,
            string_package: false,
            clique: None,
            views: views::ModuleViews::default(),
            fingerprints: Default::default(),
            root: false,
            root_view: None,
        }
    }
    #[inline]
    pub fn get_decl(&self, name: Name) -> Result<&Decl> {
        self.env.get(name)
    }
    #[inline]
    pub fn name_key(&self, name: Name) -> &NameKey {
        self.env.name_key(name)
    }
    #[inline]
    pub fn name_text(&self, name: Name) -> &str {
        &self.env.names()[name as usize]
    }
    #[inline]
    pub fn name_count(&self) -> usize {
        self.env.names().len()
    }
    #[inline]
    pub fn get_level(&self, level: Level) -> Univ {
        self.t.u.levels[level as usize]
    }
    #[inline]
    pub fn get_node(&self, expr: Expr) -> &Node {
        &self.t.nodes[expr as usize]
    }
    /// The number of interned expressions and universe levels.
    #[inline]
    pub fn term_counts(&self) -> (usize, usize) {
        self.t.checkpoint()
    }
    /// The number of declaration groups submitted.
    #[inline]
    pub fn count(&self) -> usize {
        self.count
    }
    #[inline]
    pub fn str_name(&mut self, prefix: Name, part: &str) -> Name {
        self.env.str_name(prefix, part)
    }
    #[inline]
    pub fn num_name(&mut self, prefix: Name, part: BigUint) -> Name {
        self.env.num_name(prefix, part)
    }
    #[inline]
    pub fn level(&mut self, level: Univ) -> Level {
        if let Univ::Param(name) = level {
            assert!((name as usize) < self.name_count(), "unknown name handle");
        }
        self.t.level(level)
    }
    #[inline]
    pub fn node(&mut self, node: Node) -> Expr {
        if let Node::Const(name, _) | Node::Proj(name, _, _) = node {
            assert!((name as usize) < self.name_count(), "unknown name handle");
        }
        self.t.node(node)
    }
    pub(crate) fn name(&self, v: Value<'_>) -> Result<Name> {
        self.names
            .get(&index(v)?)
            .copied()
            .ok_or_else(|| "unknown name index".into())
    }
    pub(crate) fn constant_name(&self, v: Value<'_>) -> Result<Name> {
        Ok(self.visible_constant(self.name(v)?))
    }
    pub(crate) fn constant_names(&self, v: Value<'_>) -> Result<Vec<Name>> {
        let mut names = self.names(v)?;
        let mut i = 0;
        while i < names.len() {
            names[i] = self.visible_constant(names[i]);
            i += 1;
        }
        Ok(names)
    }
    pub(crate) fn expr(&self, v: Value<'_>) -> Result<Expr> {
        self.exprs
            .get(&index(v)?)
            .copied()
            .ok_or_else(|| "unknown expression index".into())
    }
    pub(crate) fn names(&self, v: Value<'_>) -> Result<Vec<Name>> {
        let mut names = Vec::new();
        for v in v.elements()? {
            names.push(self.name(v)?);
        }
        Ok(names)
    }
    pub(crate) fn base_decl(&self, v: Value<'_>, kind: Kind) -> Result<Decl> {
        let ps = self.names(v.field("levelParams")?)?;
        if has_duplicates(&ps) {
            return Err(crate::error::duplicate_universe(&self.env, &ps));
        }
        let name = self.constant_name(v.field("name")?)?;
        let ty = self.expr(v.field("type")?)?;
        let unsafe_ = match v.get("isUnsafe") {
            Some(u) => u.as_bool().map_err(|_| "invalid isUnsafe")?,
            None => false,
        };
        Ok(Decl {
            name,
            params: ps,
            ty,
            kind,
            unsafe_,
            partial: false,
            identity: None,
        })
    }
    /// Read and check an export. `size` is its length in bytes, if known: the
    /// term tables are allocated for it at once, as growing them by copying
    /// would briefly hold them twice.
    pub(crate) fn read(&mut self, input: impl Read + Send, size: Option<u64>) -> Result<()> {
        self.transaction_ready()?;
        let result = self.read_inner(input, size, false);
        self.transaction_result(result)
    }
    /// Read and check an export in one-shot CLI mode, consuming `self` so no
    /// caller can observe the ingest-only index and interning tables dropped
    /// before spawning checking workers.
    #[allow(dead_code)]
    pub(crate) fn read_and_check(mut self, input: impl Read + Send, size: Option<u64>) -> (Result<()>, usize) {
        assert!(self.transaction.is_none(), "read_and_check requires no active transaction");
        assert!(self.pending.is_empty() && self.pending_batch.is_none(), "read_and_check requires no pending batch");
        let result = self.read_inner(input, size, true);
        (result, self.count)
    }
    fn release_ingest_tables(&mut self) {
        self.names = IndexMap::default();
        self.levels = IndexMap::default();
        self.exprs = IndexMap::default();
        self.dependencies = NodeMemo::default();
        self.level_param_ids = FxHashMap::default();
        self.level_masks = NodeMemo::default();
        self.param_mask_table = Vec::new();
        self.param_mask_ids = FxHashMap::default();
        self.t.clear_hints();
        self.env.drop_intern_for_checking();
    }
    fn read_inner(&mut self, input: impl Read + Send, size: Option<u64>, drop_ingest: bool) -> Result<()> {
        self.ensure_reads()?;
        if let Some(size) = size {
            // Real exports spend ~54–56 bytes per expression record (Init 54.1, Mathlib 55.3).
            let nodes = usize::try_from(size / 54).unwrap_or(usize::MAX);
            self.t.reserve(nodes);
            self.exprs.dense.reserve(nodes);
            self.names.dense.reserve((nodes / 64).max(64));
            self.env.reserve_for_export(nodes);
        }
        let mut lines = 0;
        let mut doc = crate::json::Document::default();
        self.defer_submit = true;
        self.recording_deps = self.transaction.is_none() && self.jobs.is_empty() && self.dependencies.is_empty();
        let read_result = crate::ingest::lines(input, |line_no, rest| {
            lines = line_no;
            if line_no > 1 {
                if let Some(len) = self.fast_line(rest) {
                    return Ok(len);
                }
                // Within a mutual block, the general reader checks the next member.
                if self.clique.is_none() {
                    if let Some((d, value, theorem, len)) = self.fast_declaration(rest) {
                        return self
                            .declaration(d, Some(value), theorem)
                            .map(|()| len)
                            .map_err(|e| e.context(&format!("line {line_no}")));
                    }
                }
            }
            let len = memchr::memchr(b'\n', rest).unwrap_or(rest.len());
            self.general_line(&mut doc, line_no == 1, &rest[..len])
                .map(|()| len)
                .map_err(|e| e.context(&format!("line {line_no}")))
        });
        self.defer_submit = false;
        self.recording_deps = false;
        if let Err(late_err) = read_result {
            self.dep_graph = DepGraph::default();
            if self.jobs.len() >= BATCH {
                if drop_ingest {
                    self.release_ingest_tables();
                }
                self.submit(STORE_BYTES)?;
                self.finish()?;
            }
            return Err(late_err);
        }
        if lines == 0 {
            return Err("missing metadata".into());
        }
        if std::env::var_os("KERNEL_INDEX_STATS").is_some() {
            eprintln!(
                "export index counts (dense / sparse): names {} / {}, levels {} / {}, expressions {} / {}",
                self.names.dense.len(),
                self.names.sparse.len(),
                self.levels.dense.len(),
                self.levels.sparse.len(),
                self.exprs.dense.len(),
                self.exprs.sparse.len()
            );
            eprintln!(
                "interned objects: nodes {}, levels {}, names {}, declarations {}; node bytes {}",
                self.t.nodes.len(),
                self.t.u.levels.len(),
                self.env.names().len(),
                self.env.decls().len(),
                std::mem::size_of::<Node>()
            );
            eprintln!(
                "arena capacities (base / private): nodes {:?}, metadata {:?}; mutable hint heads / collision links (base len/cap, private len/cap) {:?} / {:?}",
                self.t.nodes.allocation_counts(),
                self.t.meta.allocation_counts(),
                self.t.hints.heads.allocation_counts(),
                self.t.hints.previous.allocation_counts()
            );
        }
        // Release ingest-only scratch tables before spawning checking workers.
        self.expr_param_ok = NodeMemo::default();
        self.param_todo = Vec::new();
        self.param_marked = Vec::new();
        self.dep_todo = Vec::new();
        self.dep_graph.owner = Vec::new();
        self.dep_graph.name_to_job = Vec::new();
        self.dep_graph.stamp = Vec::new();
        if drop_ingest {
            self.release_ingest_tables();
        }
        self.flush()
    }
    /// Read a line with the general reader and commit it; the first line is
    /// the metadata.
    fn general_line(
        &mut self,
        doc: &mut crate::json::Document,
        first: bool,
        line: &[u8],
    ) -> Result<()> {
        let line = std::str::from_utf8(line).map_err(|_| "input is not valid UTF-8")?;
        let record = crate::ingest::decode(doc, line)?;
        if first {
            metadata(record)
        } else {
            self.commit(record)
        }
    }
    pub(crate) fn commit(&mut self, record: Record<'_>) -> Result<()> {
        self.transaction_ready()?;
        let result = self.commit_inner(record);
        self.transaction_result(result)
    }
    fn commit_inner(&mut self, record: Record<'_>) -> Result<()> {
        if let Some(v) = self.commit_term(record)? {
            // The record's scratch expressions go and its levels stay: the rows it installs keep levels it interned
            // (an inductive's result and index levels), and terms of the export's own records.
            let (nodes, _) = self.t.checkpoint();
            self.env.log_writes();
            let r = self.record(v);
            let written = self.env.take_writes();
            r?;
            self.t.rewind_nodes(nodes);
            self.check_kept_handles(&written, nodes);
        }
        Ok(())
    }
    /// Commit a name, universe or expression record. Any other record is
    /// handed back uncommitted.
    pub(crate) fn commit_term<'a>(&mut self, record: Record<'a>) -> Result<Option<Value<'a>>> {
        match record {
            Record::Name(id, prefix, part) => self.name_record(id, prefix, part)?,
            Record::Level(id, level) => self.level_record(id, level)?,
            Record::Expr(id, expr) => self.expr_record(id, expr)?,
            Record::Other(v) => return Ok(Some(v)),
        }
        Ok(None)
    }
    /// Commit the line at the start of `rest` if it has one of the layouts
    /// that make up nearly all of an export (applications, binders,
    /// constants and names, each new and numbered next), without an
    /// intermediate record: the length of the line. Any other line is left to
    /// the general reader: `None`, with nothing committed.
    fn fast_line(&mut self, rest: &[u8]) -> Option<usize> {
        let mut c = Exact::new(rest);
        let len = match rest.get(2)? {
            b'a' => {
                c.literal(b"{\"app\":{\"arg\":")?;
                let a = self.exprs.next(c.natural()?)?;
                c.literal(b",\"fn\":")?;
                let f = self.exprs.next(c.natural()?)?;
                c.literal(b"},\"ie\":")?;
                let id = c.natural()?;
                c.literal(b"}")?;
                let len = c.line_end()?;
                self.exprs.fresh(id)?;
                let e = self.t.import_compound(Node::App(f, a));
                self.exprs.dense.push(e);
                len
            }
            b'f' => {
                c.literal(b"{\"forallE\":{\"binderInfo\":")?;
                c.binder_info()?;
                let (d, b) = self.binder_fields(&mut c)?;
                c.literal(b",\"ie\":")?;
                let id = c.natural()?;
                c.literal(b"}")?;
                let len = c.line_end()?;
                self.exprs.fresh(id)?;
                let e = self.t.import_compound(Node::Pi(d, b));
                self.exprs.dense.push(e);
                len
            }
            b'i' if rest.get(3) == Some(&b'e') => {
                c.literal(b"{\"ie\":")?;
                let id = c.natural()?;
                c.literal(b",\"lam\":{\"binderInfo\":")?;
                c.binder_info()?;
                let (d, b) = self.binder_fields(&mut c)?;
                c.literal(b"}")?;
                let len = c.line_end()?;
                self.exprs.fresh(id)?;
                let e = self.t.import_compound(Node::Lam(d, b));
                self.exprs.dense.push(e);
                len
            }
            b'c' => {
                c.literal(b"{\"const\":{\"name\":")?;
                let n = self.names.next(c.natural()?)?;
                c.literal(b",\"us\":[")?;
                let mut us = Vec::new();
                if c.literal(b"]").is_none() {
                    loop {
                        us.push(self.levels.next(c.natural()?)?);
                        if c.literal(b"]").is_some() {
                            break;
                        }
                        c.literal(b",")?;
                    }
                }
                c.literal(b"},\"ie\":")?;
                let id = c.natural()?;
                c.literal(b"}")?;
                let len = c.line_end()?;
                self.exprs.fresh(id)?;
                let n = self.visible_constant(n);
                let e = self.t.import_node(Node::Const(n, us.into()));
                self.exprs.dense.push(e);
                len
            }
            b'i' if rest.get(3) == Some(&b'n') => {
                c.literal(b"{\"in\":")?;
                let id = c.natural()?;
                let (n, len) = if c.literal(b",\"str\":{\"pre\":").is_some() {
                    let pre = self.names.next(c.natural()?)?;
                    c.literal(b",\"str\":")?;
                    let part = c.plain_string()?;
                    c.literal(b"}}")?;
                    let len = c.line_end()?;
                    self.names.fresh(id)?;
                    self.read_name_part(part);
                    (self.env.str_name(pre, part), len)
                } else {
                    c.literal(b",\"num\":{\"i\":")?;
                    let i = c.natural()?;
                    c.literal(b",\"pre\":")?;
                    let pre = self.names.next(c.natural()?)?;
                    c.literal(b"}}")?;
                    let len = c.line_end()?;
                    self.names.fresh(id)?;
                    (self.env.num_name(pre, BigUint::from(i)), len)
                };
                self.names.dense.push(n);
                len
            }
            _ => return None,
        };
        Some(len)
    }
    /// The `,"body":…,"name":…,"type":…}` tail of a binder: its domain and
    /// body.
    fn binder_fields(&self, c: &mut Exact<'_>) -> Option<(Expr, Expr)> {
        c.literal(b",\"body\":")?;
        let b = self.exprs.next(c.natural()?)?;
        c.literal(b",\"name\":")?;
        self.names.next(c.natural()?)?;
        c.literal(b",\"type\":")?;
        let d = self.exprs.next(c.natural()?)?;
        c.literal(b"}")?;
        Some((d, b))
    }
    fn name_index(&self, i: &Index) -> Result<Name> {
        self.names
            .get(i)
            .copied()
            .ok_or_else(|| "unknown name index".into())
    }
    fn level_index(&self, i: &Index) -> Result<Level> {
        self.levels
            .get(i)
            .copied()
            .ok_or_else(|| "unknown universe index".into())
    }
    fn expr_index(&self, i: &Index) -> Result<Expr> {
        self.exprs
            .get(i)
            .copied()
            .ok_or_else(|| "unknown expression index".into())
    }
    fn name_record(&mut self, id: Index, prefix: Index, part: NamePart) -> Result<()> {
        if self.names.contains_key(&id) {
            return Err("duplicate name index".into());
        }
        let p = self.name_index(&prefix)?;
        let n = match part {
            NamePart::Str(part) => {
                self.read_name_part(&part);
                self.env.str_name(p, &part)
            }
            NamePart::Num(i) => self.env.num_name(p, i),
        };
        self.names.insert(id, n);
        Ok(())
    }
    fn level_record(&mut self, id: Index, level: LevelRecord) -> Result<()> {
        if self.levels.contains_key(&id) {
            return Err("duplicate universe index".into());
        }
        let l = match level {
            LevelRecord::Succ(a) => {
                let a = self.level_index(&a)?;
                self.t.succ(a)
            }
            LevelRecord::Param(a) => {
                let a = self.name_index(&a)?;
                self.t.level(Univ::Param(a))
            }
            // As written: the generated terms compare with the supplied ones on positional level trees, and nested
            // auxiliaries are keyed on the levels as written.
            LevelRecord::Max(a, b) => {
                let (x, y) = (self.level_index(&a)?, self.level_index(&b)?);
                self.t.level(Univ::Max(x, y))
            }
            LevelRecord::IMax(a, b) => {
                let (x, y) = (self.level_index(&a)?, self.level_index(&b)?);
                self.t.level(Univ::IMax(x, y))
            }
        };
        self.levels.insert(id, l);
        Ok(())
    }
    fn expr_record(&mut self, id: Index, expr: ExprRecord) -> Result<()> {
        if self.exprs.contains_key(&id) {
            return Err("duplicate expression index".into());
        }
        let n = match expr {
            ExprRecord::BVar(i) => Node::Bound(i),
            ExprRecord::Sort(l) => Node::Sort(self.level_index(&l)?),
            ExprRecord::Const(n, us) => {
                let n = self.visible_constant(self.name_index(&n)?);
                let mut levels = Vec::with_capacity(us.len());
                for l in &us {
                    levels.push(self.level_index(l)?);
                }
                Node::Const(n, levels.into())
            }
            ExprRecord::App(f, a) => Node::App(self.expr_index(&f)?, self.expr_index(&a)?),
            ExprRecord::Binder(name, lambda, d, b) => {
                self.name_index(&name)?;
                let (d, b) = (self.expr_index(&d)?, self.expr_index(&b)?);
                if lambda {
                    Node::Lam(d, b)
                } else {
                    Node::Pi(d, b)
                }
            }
            ExprRecord::Let(name, t, v, b) => {
                self.name_index(&name)?;
                Node::Let(
                    self.expr_index(&t)?,
                    self.expr_index(&v)?,
                    self.expr_index(&b)?,
                )
            }
            ExprRecord::Proj(n, i, e) => {
                let n = self.visible_constant(self.name_index(&n)?);
                Node::Proj(n, i, self.expr_index(&e)?)
            }
            ExprRecord::Nat(n) => Node::Nat(std::sync::Arc::new(n)),
            ExprRecord::Str(s) => Node::Str(std::sync::Arc::new(s.into())),
            ExprRecord::MData(e) => {
                let e = self.expr_index(&e)?;
                self.exprs.insert(id, e);
                return Ok(());
            }
        };
        let e = self.t.import_node(n);
        self.exprs.insert(id, e);
        Ok(())
    }
    /// Add a declaration record (anything but a name, universe or
    /// expression record).
    pub(crate) fn record(&mut self, v: Value<'_>) -> Result<()> {
        self.ensure_reads()?;
        if !v.is_object() {
            return Err("export record must be an object".into());
        }
        if v.len() != 1 {
            return Err("record must contain exactly one constructor".into());
        }
        if let Some(clique) = &self.clique {
            if v.get("def").is_none() {
                let next = clique.all[clique.defs.len()];
                return Err(format!("mutual definition block interrupted before '{}'", self.env.names()[next as usize]).into());
            }
        }
        if let Some(v) = v.get("inductive") {
            let result = crate::inductive::add(self, v);
            return self.finish_package(result);
        }
        if let Some(v) = v.get("quot") {
            let result = crate::quotient::add(self, v);
            return self.finish_package(result);
        }
        for (key, c) in [
            ("axiom", Constant::Axiom),
            ("def", Constant::Definition),
            ("opaque", Constant::Opaque),
            ("thm", Constant::Theorem),
        ] {
            if let Some(v) = v.get(key) {
                return self.constant(v, c);
            }
        }
        Err("unknown record".into())
    }
    /// A package's intermediate NbE values may refer to its temporary terms
    /// and auxiliary declarations. Only declarations and syntax escape the
    /// check, so a subsequent package must start with a fresh store.
    /// Assert that the rows named `written`, which a record wrote, hold no expression at or above `nodes`, where its
    /// rewind cut the expressions, and no level beyond the level store: everything an installed row names outlives
    /// the record. A term's children precede it, so its root handle bounds them. A name the record wrote and then
    /// removed (an omitted recursor) has no row.
    fn check_kept_handles(&self, written: &[Name], nodes: usize) {
        let levels = self.t.u.levels.len();
        for &n in written {
            let Ok(d) = self.env.get(n) else { continue };
            let mut exprs = vec![d.ty];
            let mut kept_levels = Vec::new();
            match &d.kind {
                Kind::Definition { value, .. } => exprs.push(*value),
                Kind::Recursor { rules, .. } => exprs.extend(rules.iter().map(|r| r.rhs)),
                Kind::Inductive { result, index, .. } => kept_levels.extend([*result, *index]),
                Kind::Axiom | Kind::Opaque | Kind::Constructor { .. } | Kind::Quot(_) => {}
            }
            if let Some(Identity::Body { value, .. }) = d.identity.as_deref() {
                exprs.push(*value);
            }
            assert!(
                exprs.iter().all(|&e| (e as usize) < nodes) && kept_levels.iter().all(|&l| (l as usize) < levels),
                "the row of {} holds a term or level its record's rewind discards",
                self.env.names()[n as usize]
            );
        }
    }
    pub(crate) fn finish_package(&mut self, result: Result<()>) -> Result<()> {
        self.checks.reset_keeping_verdicts();
        result?;
        self.count += 1;
        Ok(())
    }
    /// Add the record `v` of an axiom, definition, opaque constant or
    /// theorem.
    fn constant(&mut self, v: Value<'_>, c: Constant) -> Result<()> {
        match c {
            Constant::Axiom => exactly(v, &["name", "levelParams", "type", "isUnsafe"])?,
            Constant::Definition => exactly(
                v,
                &[
                    "name",
                    "levelParams",
                    "type",
                    "value",
                    "hints",
                    "safety",
                    "all",
                ],
            )?,
            Constant::Opaque => exactly(
                v,
                &["name", "levelParams", "type", "value", "isUnsafe", "all"],
            )?,
            Constant::Theorem => exactly(v, &["name", "levelParams", "type", "value", "all"])?,
        };
        let kind = match c {
            Constant::Definition => {
                let value = self.expr(v.field("value")?)?;
                let h = v.field("hints")?;
                let hint = h.as_str().ok();
                let hints = if hint.as_deref() == Some("abbrev") {
                    Hints::Abbrev
                } else if hint.as_deref() == Some("opaque") {
                    Hints::Opaque
                } else {
                    exactly(h, &["regular"])?;
                    Hints::Regular(
                        u32::try_from(uint(h, "regular")?)
                            .map_err(|_| "definition height too big")?,
                    )
                };
                Kind::Definition { value, hints }
            }
            Constant::Axiom => Kind::Axiom,
            Constant::Opaque | Constant::Theorem => Kind::Opaque,
        };
        if matches!(c, Constant::Axiom | Constant::Opaque) {
            flag(v, "isUnsafe")?;
        }
        let all = if c == Constant::Axiom { Vec::new() } else { self.constant_names(v.field("all")?)? };
        let mut d = self.base_decl(v, kind)?;
        if c == Constant::Definition {
            let safety = match &*v.field("safety")?.as_str()? {
                "safe" => Safety::Safe,
                "unsafe" => Safety::Unsafe,
                "partial" => Safety::Partial,
                _ => return Err("unknown definition safety".into()),
            };
            if self.clique.is_some() || (!matches!(safety, Safety::Safe) && all.len() > 1) {
                return self.clique_member(d, all, safety);
            }
            d.unsafe_ = matches!(safety, Safety::Unsafe);
            d.partial = matches!(safety, Safety::Partial);
        }
        let value = if c == Constant::Axiom {
            None
        } else {
            Some(self.expr(v.field("value")?)?)
        };
        self.declaration(d, value, c == Constant::Theorem)
    }
    /// Add the definition record `d` to the mutual block it belongs to, and
    /// declare the block once its last member is read. Lean rejects mixed
    /// safety in a mutual block; safe records sharing an `all` list are
    /// separate declarations.
    fn clique_member(&mut self, d: Decl, all: Vec<Name>, safety: Safety) -> Result<()> {
        let mut clique = self.clique.take().unwrap_or_else(|| Clique {
            defs: Vec::with_capacity(all.len()),
            all: all.clone(),
            safety,
        });
        let next = clique.all[clique.defs.len()];
        if all != clique.all {
            return Err(format!(
                "inconsistent mutual definition block: '{}' has a different 'all' list than its block",
                self.env.names()[d.name as usize],
            ).into());
        }
        if d.name != next {
            return Err(format!(
                "mutual definition record '{}' out of order: expected '{}'",
                self.env.names()[d.name as usize], self.env.names()[next as usize],
            ).into());
        }
        let same = matches!(
            (safety, clique.safety),
            (Safety::Unsafe, Safety::Unsafe) | (Safety::Partial, Safety::Partial)
        );
        if !same {
            return Err("invalid mutual definition, declarations must have the same safety annotation".into());
        }
        let Kind::Definition { value, hints } = d.kind else {
            unreachable!("definition records have definition kinds")
        };
        clique.defs.push(MutualDefinition {
            signature: Signature { name: d.name, params: d.params, ty: d.ty },
            value,
            hints,
        });
        if clique.defs.len() < clique.all.len() {
            self.clique = Some(clique);
            return Ok(());
        }
        self.mutual_definition_block(clique.defs, clique.safety)
    }
    /// Install a plain declaration. Safe entries are queued for typing;
    /// unsafe and partial entries, which reserved names reject, receive structural checks and remain
    /// uninterpreted, with their flags retained for the evaluator's use guard.
    pub(crate) fn declaration(&mut self, d: Decl, value: Option<Expr>, theorem: bool) -> Result<()> {
        self.install(d, value, theorem, false)
    }
    /// Install a theorem declared through the typed interface: its value's
    /// fingerprint stands for the value in redeclaration checks.
    pub(crate) fn typed_theorem(&mut self, d: Decl, value: Expr) -> Result<()> {
        self.install(d, Some(value), true, true)
    }
    fn install(
        &mut self,
        mut d: Decl,
        value: Option<Expr>,
        theorem: bool,
        fingerprinted: bool,
    ) -> Result<()> {
        self.reject_copy_name(d.name)?;
        // A nested block's auxiliaries are declared under the root `_nested` only
        // while it is admitted, so no other declaration has it, and no term names
        // one: its dependencies are declared constants.
        if self.env.has_root(d.name, "_nested") {
            return Err(format!("invalid declaration '{}', it uses the reserved prefix '_nested'", self.env.names()[d.name as usize]).into());
        }
        if self.env.taken(d.name) {
            return Err(
                crate::error::Error::structured(crate::error::KernelException::AlreadyDeclared { name: d.name }, format!("duplicate declaration {}", self.env.names()[d.name as usize])),
            );
        }
        self.check_closed(d.name, d.ty)?;
        if let Some(value) = value {
            self.check_closed(d.name, value)?;
        }
        let uninterpreted = d.unsafe_ || d.partial;
        if uninterpreted {
            let rejects_unsafe = !d.unsafe_;
            self.check_uninterpreted_expr(d.ty, &d.params, &[], rejects_unsafe).map_err(|error| self.declaration_scope_error(error, d.name, d.ty))?;
            if let Some(value) = value {
                let recursive = [(d.name, d.params.len())];
                let scope: &[(Name, usize)] = if matches!(d.kind, Kind::Definition { .. }) {
                    &recursive
                } else {
                    &[]
                };
                self.check_uninterpreted_expr(value, &d.params, scope, rejects_unsafe).map_err(|error| self.declaration_scope_error(error, d.name, value))?;
            }
        } else if self.recording_deps {
            let job_idx = self.next_job_index();
            if self.dep_graph.in_deg.len() <= job_idx as usize {
                self.dep_graph.in_deg.resize(job_idx as usize + 1, 0);
                self.dep_graph.out_deg.resize(job_idx as usize + 1, 0);
                self.dep_graph.stamp.resize(job_idx as usize + 1, u32::MAX);
            }
            self.check_dependencies_for(d.ty, job_idx)?;
            self.check_universe_scope(d.ty, &d.params, d.name)?;
            if let Some(value) = value {
                self.check_dependencies_for(value, job_idx)?;
                if matches!(d.kind, Kind::Definition { .. }) {
                    self.check_universe_scope(value, &d.params, d.name)?;
                }
            }
        } else {
            self.check_dependencies(d.ty)?;
            self.check_universe_scope(d.ty, &d.params, d.name)?;
            if let Some(value) = value {
                self.check_dependencies(value)?;
                if matches!(d.kind, Kind::Definition { .. }) {
                    self.check_universe_scope(value, &d.params, d.name)?;
                }
            }
        }
        if matches!(d.kind, Kind::Opaque) && d.identity.is_none() {
            let value = value.expect("opaque body");
            d.identity = Some(std::sync::Arc::new(if fingerprinted {
                crate::env::Identity::Theorem { fingerprint: crate::declaration::fingerprint_of(self, value)? }
            } else {
                crate::env::Identity::Body { value, theorem }
            }));
        }
        if uninterpreted {
            let context = self.context();
            crate::builtins::validate(&mut self.t, &self.env, &context, &d)?;
            self.env.insert(d)?;
            self.count += 1;
            return Ok(());
        }
        let job_idx = self.next_job_index();
        if self.recording_deps {
            let name_idx = d.name as usize;
            if self.dep_graph.name_to_job.len() <= name_idx {
                self.dep_graph.name_to_job.resize(name_idx + 1, u32::MAX);
            }
            self.dep_graph.name_to_job[name_idx] = job_idx;
        }
        let d = std::sync::Arc::new(d);
        // The reference checks a safe declaration before adding it, so its check resolves spellings without it.
        let context = self.context();
        self.env.insert_arc(std::sync::Arc::clone(&d))?;
        self.jobs.push(Job { decl: d, value, theorem, limits: crate::limits::Limits::declaring(), context });
        if !self.defer_submit && self.jobs.len() >= BATCH {
            self.submit(STORE_BYTES)?;
        }
        self.count += 1;
        Ok(())
    }
    /// Install an unsafe or partial mutual definition block, all or none.
    /// Members are validated like single uninterpreted definitions, except
    /// that every member's value has the whole block in scope.
    pub(crate) fn mutual_definitions(&mut self, decls: Vec<(Decl, Expr)>) -> Result<()> {
        let names: Vec<Name> = decls.iter().map(|(d, _)| d.name).collect();
        if has_duplicates(&names) {
            return Err(crate::error::duplicate_mutual(&self.env, &names));
        }
        let scope: Vec<(Name, usize)> =
            decls.iter().map(|(d, _)| (d.name, d.params.len())).collect();
        for (d, value) in &decls {
            self.reject_copy_name(d.name)?;
            if self.env.taken(d.name) {
                return Err(
                    crate::error::Error::structured(crate::error::KernelException::AlreadyDeclared { name: d.name }, format!("duplicate declaration {}", self.env.names()[d.name as usize])),
                );
            }
            self.check_closed(d.name, d.ty)?;
            self.check_closed(d.name, *value)?;
            self.check_uninterpreted_expr(d.ty, &d.params, &[], !d.unsafe_).map_err(|error| self.declaration_scope_error(error, d.name, d.ty))?;
            self.check_uninterpreted_expr(*value, &d.params, &scope, !d.unsafe_).map_err(|error| self.declaration_scope_error(error, d.name, *value))?;
            let context = self.context();
            crate::builtins::validate(&mut self.t, &self.env, &context, d)?;
        }
        for (d, _) in decls {
            self.env.insert(d)?;
            self.count += 1;
        }
        Ok(())
    }
    /// A safe declaration's type or definition body uses only the
    /// declaration's own universe parameters. The structural scanner, run only
    /// on rejection, supplies the error.
    fn check_universe_scope(&mut self, root: Expr, params: &[Name], name: Name) -> Result<()> {
        if !self.t.meta[root as usize].polymorphic || self.params_within_fast(root, params) {
            return Ok(());
        }
        match self.check_uninterpreted_expr(root, params, &[], false) {
            Err(error) => Err(self.declaration_scope_error(error, name, root)),
            Ok(()) => unreachable!("params_within rejects only disallowed universes"),
        }
    }

    fn level_param_bit(&mut self, name: Name) -> Option<u64> {
        level_param_bit_in(&mut self.level_param_ids, name)
    }

    fn params_within_fast(&mut self, root: Expr, params: &[Name]) -> bool {
        let mut decl_mask = 0u64;
        for &p in params {
            let Some(bit) = self.level_param_bit(p) else {
                return crate::inductive::params_within(&self.t, root, params);
            };
            decl_mask |= bit;
        }
        let mask_id = if let Some(&id) = self.param_mask_ids.get(&decl_mask) {
            id
        } else if self.param_mask_table.len() < 256 {
            let id = self.param_mask_table.len() as u8;
            self.param_mask_table.push(decl_mask);
            self.param_mask_ids.insert(decl_mask, id);
            id
        } else {
            return crate::inductive::params_within(&self.t, root, params);
        };
        self.expr_param_ok.cover(self.t.nodes.len());
        let root_id = self.expr_param_ok.get(root as usize);
        if root_id != 0 && (self.param_mask_table[root_id as usize] & !decl_mask) == 0 {
            return true;
        }
        self.param_todo.clear();
        self.param_marked.clear();
        self.param_todo.push(root);
        let mut ok = true;
        let mut overflow = false;
        while let Some(e) = self.param_todo.pop() {
            let idx = e as usize;
            if !self.t.meta[idx].polymorphic {
                continue;
            }
            let prev = self.expr_param_ok.get(idx);
            if prev != 0 && (self.param_mask_table[prev as usize] & !decl_mask) == 0 {
                continue;
            }
            self.expr_param_ok.replace(idx, mask_id);
            self.param_marked.push((e, prev));
            match &self.t.nodes[idx] {
                Node::Sort(l) => {
                    let lm = level_mask_of(&self.t.u.levels, &mut self.level_masks, &mut self.level_param_ids, *l);
                    if lm & (1u64 << 63) != 0 {
                        overflow = true;
                        break;
                    }
                    if lm & !decl_mask != 0 {
                        ok = false;
                        break;
                    }
                }
                Node::Const(_, us) => {
                    let (levels_ok, levels_overflow) = check_level_masks(us.as_slice(), &self.t.u.levels, &mut self.level_masks, &mut self.level_param_ids, decl_mask);
                    if levels_overflow {
                        overflow = true;
                        break;
                    }
                    if !levels_ok {
                        ok = false;
                        break;
                    }
                }
                Node::App(a, b) | Node::Pi(a, b) | Node::Lam(a, b) => {
                    self.param_todo.push(*a);
                    self.param_todo.push(*b);
                }
                Node::Let(a, b, c) => {
                    self.param_todo.push(*a);
                    self.param_todo.push(*b);
                    self.param_todo.push(*c);
                }
                Node::Proj(_, _, a) => self.param_todo.push(*a),
                _ => {}
            }
        }
        if !ok || overflow {
            for &(e, prev) in self.param_marked.iter().rev() {
                self.expr_param_ok.replace(e as usize, prev);
            }
            if overflow {
                return crate::inductive::params_within(&self.t, root, params);
            }
            return false;
        }
        true
    }

    /// Every root expression of a submitted declaration is closed, as Lean's
    /// `add_decl` requires: a free local in a type or value is rejected before
    /// any other check can introduce locals of the same index.
    pub(crate) fn check_closed(&self, name: Name, root: Expr) -> Result<()> {
        if self.t.meta[root as usize].free == 0 {
            return Ok(());
        }
        Err(crate::error::Error::structured(
            crate::error::KernelException::DeclHasFVars { name, expr: root },
            format!("declaration has free variables '{}'", self.env.names()[name as usize]),
        ))
    }

    fn declaration_scope_error(&self, error: crate::error::Error, name: Name, expr: Expr) -> crate::error::Error {
        if self.t.meta[expr as usize].free != 0 {
            error.replace_exception(crate::error::KernelException::DeclHasFVars { name, expr })
        } else { error }
    }

    /// Validate closed syntax, universe arguments and declared dependencies
    /// without inferring types or evaluating terms. The names in `scope`, a
    /// recursive definition's own name or its mutual block's, are in scope only
    /// in bodies, each at its declared universe arity. With `rejects_unsafe`,
    /// the root belongs to a partial declaration, which, as in Lean, must not
    /// use an unsafe declaration.
    fn check_uninterpreted_expr(
        &mut self,
        root: Expr,
        params: &[Name],
        scope: &[(Name, usize)],
        rejects_unsafe: bool,
    ) -> Result<()> {
        let meta = self.t.meta[root as usize];
        if meta.short_bound() != 0 {
            return Err("type checker does not support loose bound variables, replace them with free variables before invoking it".into());
        }
        if meta.free != 0 {
            return Err("declaration contains free locals".into());
        }
        let mut seen = FxHashSet::default();
        let mut todo = vec![root];
        while let Some(expr) = todo.pop() {
            if !seen.insert(expr) {
                continue;
            }
            match &self.t.nodes[expr as usize] {
                Node::Sort(level) => {
                    if !self.t.u.level_allowed(*level, params) {
                        return Err(crate::error::undefined_universe(&self.env, &self.t.u.levels, *level, params));
                    }
                }
                Node::Const(name, levels) => {
                    if self.env.names().try_get(*name as usize).is_none() {
                        return Err("unknown name handle".into());
                    }
                    let arity = match scope.iter().find(|(n, _)| n == name) {
                        Some(&(_, arity)) => arity,
                        None => {
                            let declaration = self.get_dependency(*name)?;
                            if rejects_unsafe && declaration.unsafe_ {
                                return Err(format!(
                                    "invalid declaration, it uses unsafe declaration '{}'",
                                    self.env.names()[*name as usize]
                                )
                                .into());
                            }
                            declaration.params.len()
                        }
                    };
                    if arity != levels.len() {
                        return Err(crate::error::universe_arity(&self.env, *name, arity, levels.len()));
                    }
                    for level in levels.iter() {
                        if !self.t.u.level_allowed(*level, params) {
                            return Err(crate::error::undefined_universe(&self.env, &self.t.u.levels, *level, params));
                        }
                    }
                }
                Node::Pi(a, b) | Node::Lam(a, b) | Node::App(a, b) => {
                    todo.push(*a);
                    todo.push(*b);
                }
                Node::Let(a, b, c) => {
                    todo.push(*a);
                    todo.push(*b);
                    todo.push(*c);
                }
                Node::Proj(name, _, argument) => {
                    if self.env.names().try_get(*name as usize).is_none() {
                        return Err("unknown name handle".into());
                    }
                    let owner = self.get_dependency(*name)?;
                    if rejects_unsafe && owner.unsafe_ {
                        return Err(format!(
                            "invalid declaration, it uses unsafe declaration '{}'",
                            self.env.names()[*name as usize]
                        )
                        .into());
                    }
                    todo.push(*argument);
                }
                Node::Nat(_) => self.literal_dependencies(&NAT_LITERAL_NAMES)?,
                Node::Str(_) => self.string_literal_support()?,
                Node::Bound(_) | Node::Free(_) => {}
            }
        }
        Ok(())
    }
    /// Read the theorem or safe definition at the start of `rest`, if its
    /// line has the layout of nearly all of them: the declaration and the
    /// length of the line. Any other line is left to the general reader.
    fn fast_declaration(&self, rest: &[u8]) -> Option<(Decl, Expr, bool, usize)> {
        let mut c = Exact::new(rest);
        let theorem = c.literal(b"{\"thm\":{\"all\":[").is_some();
        if !theorem {
            c.literal(b"{\"def\":{\"all\":[")?;
        }
        self.name_list(&mut c)?;
        let hints = if theorem {
            None
        } else {
            c.literal(b",\"hints\":")?;
            Some(if c.literal(b"\"abbrev\"").is_some() {
                Hints::Abbrev
            } else if c.literal(b"\"opaque\"").is_some() {
                Hints::Opaque
            } else {
                c.literal(b"{\"regular\":")?;
                let height = u32::try_from(c.natural()?).ok()?;
                c.literal(b"}")?;
                Hints::Regular(height)
            })
        };
        c.literal(b",\"levelParams\":[")?;
        let params = self.name_list(&mut c)?;
        if has_duplicates(&params) {
            return None;
        }
        c.literal(b",\"name\":")?;
        let name = self.visible_constant(self.names.next(c.natural()?)?);
        if !theorem {
            c.literal(b",\"safety\":\"safe\"")?;
        }
        c.literal(b",\"type\":")?;
        let ty = self.exprs.next(c.natural()?)?;
        c.literal(b",\"value\":")?;
        let value = self.exprs.next(c.natural()?)?;
        c.literal(b"}}")?;
        let len = c.line_end()?;
        let kind = match hints {
            None => Kind::Opaque,
            Some(hints) => Kind::Definition { value, hints },
        };
        let d = Decl {
            name,
            params,
            ty,
            kind,
            unsafe_: false,
            partial: false,
            identity: if theorem { Some(std::sync::Arc::new(crate::env::Identity::Body { value, theorem })) } else { None },
        };
        Some((d, value, theorem, len))
    }
    /// The names of a list of dense name indices, up to its closing `]`.
    fn name_list(&self, c: &mut Exact<'_>) -> Option<Vec<Name>> {
        let mut names = Vec::new();
        if c.literal(b"]").is_some() {
            return Some(names);
        }
        loop {
            names.push(self.names.next(c.natural()?)?);
            if c.literal(b"]").is_some() {
                return Some(names);
            }
            c.literal(b",")?;
        }
    }
    /// Check that every constant `e` mentions is declared in the current view.
    pub(crate) fn check_dependencies(&mut self, e: Expr) -> Result<()> {
        if self.recording_deps {
            return self.check_dependencies_for(e, NON_JOB_OWNER);
        }
        self.dependencies.cover(self.t.nodes.len());
        // An expression is marked when it is first reached: a missing
        // constant rejects the export or the enclosing module transaction.
        if self.mark_dependency(e) {
            return Ok(());
        }
        let mut todo = std::mem::take(&mut self.dep_todo);
        todo.clear();
        todo.push(e);
        let result = self.check_dependencies_loop(&mut todo);
        self.dep_todo = todo;
        result
    }
    /// The index the next queued job takes, below the owner markers `CHECKED_UNOWNED` and `NON_JOB_OWNER`.
    fn next_job_index(&self) -> u32 {
        assert!(self.jobs.len() < CHECKED_UNOWNED as usize, "too many queued jobs");
        self.jobs.len() as u32
    }
    /// Check dependencies while recording job ownership and dependency edges
    /// in a single pass during whole-stream import.
    fn check_dependencies_for(&mut self, root: Expr, owner_id: u32) -> Result<()> {
        let nodes = self.t.nodes.len();
        if self.dep_graph.owner.len() < nodes {
            self.dep_graph.owner.resize(nodes, u32::MAX);
        }
        let is_job = owner_id != NON_JOB_OWNER;
        let root_prev = self.dep_graph.owner[root as usize];
        if !is_job {
            if root_prev != u32::MAX {
                return Ok(());
            }
        } else if root_prev == owner_id {
            return Ok(());
        } else if root_prev < CHECKED_UNOWNED && !matches!(self.t.nodes[root as usize], Node::Const(..)) {
            self.dep_graph.record_edge(root_prev, owner_id);
            return Ok(());
        }
        let mut todo = std::mem::take(&mut self.dep_todo);
        todo.clear();
        todo.push(root);
        let result = self.check_dependencies_for_loop(&mut todo, owner_id, is_job);
        self.dep_todo = todo;
        result
    }
    /// `check_dependencies` on its worklist `todo`.
    fn check_dependencies_loop(&mut self, todo: &mut Vec<Expr>) -> Result<()> {
        while let Some(e) = todo.pop() {
            let transactional = self.transaction.is_some();
            match self.t.nodes[e as usize] {
                Node::Pi(a, b) | Node::Lam(a, b) | Node::App(a, b) => {
                    if !self.dependencies.replace(a as usize, true) {
                        if transactional { self.dependency_undo.push(a as usize); }
                        todo.push(a);
                    }
                    if !self.dependencies.replace(b as usize, true) {
                        if transactional { self.dependency_undo.push(b as usize); }
                        todo.push(b);
                    }
                }
                Node::Let(a, b, c) => {
                    if !self.dependencies.replace(a as usize, true) {
                        if transactional { self.dependency_undo.push(a as usize); }
                        todo.push(a);
                    }
                    if !self.dependencies.replace(b as usize, true) {
                        if transactional { self.dependency_undo.push(b as usize); }
                        todo.push(b);
                    }
                    if !self.dependencies.replace(c as usize, true) {
                        if transactional { self.dependency_undo.push(c as usize); }
                        todo.push(c);
                    }
                }
                Node::Proj(n, _, a) => {
                    if !self.dependencies.replace(a as usize, true) {
                        if transactional { self.dependency_undo.push(a as usize); }
                        todo.push(a);
                    }
                    self.get_dependency(n)?;
                }
                Node::Const(n, _) => {
                    self.get_dependency(n)?;
                }
                Node::Nat(_) => self.literal_dependencies(&NAT_LITERAL_NAMES)?,
                Node::Str(_) => self.string_literal_support()?,
                _ => {}
            }
        }
        Ok(())
    }
    /// `check_dependencies_for` on its worklist `todo`.
    fn check_dependencies_for_loop(&mut self, todo: &mut Vec<Expr>, owner_id: u32, is_job: bool) -> Result<()> {
        while let Some(e) = todo.pop() {
            let idx = e as usize;
            let prev = self.dep_graph.owner[idx];
            if !is_job {
                if prev != u32::MAX {
                    continue;
                }
                match self.t.nodes[idx] {
                    Node::Const(n, _) => {
                        self.get_dependency(n)?;
                        self.dep_graph.owner[idx] = NON_JOB_OWNER;
                    }
                    Node::Proj(n, _, a) => {
                        self.get_dependency(n)?;
                        self.dep_graph.owner[idx] = CHECKED_UNOWNED;
                        todo.push(a);
                    }
                    Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => {
                        self.dep_graph.owner[idx] = CHECKED_UNOWNED;
                        todo.push(a);
                        todo.push(b);
                    }
                    Node::Let(a, b, c) => {
                        self.dep_graph.owner[idx] = CHECKED_UNOWNED;
                        todo.push(a);
                        todo.push(b);
                        todo.push(c);
                    }
                    Node::Nat(_) => {
                        self.literal_dependencies(&NAT_LITERAL_NAMES)?;
                        self.dep_graph.owner[idx] = NON_JOB_OWNER;
                    }
                    Node::Str(_) => {
                        self.string_literal_support()?;
                        self.dep_graph.owner[idx] = NON_JOB_OWNER;
                    }
                    _ => {}
                }
                continue;
            }
            if prev == owner_id {
                continue;
            }
            match self.t.nodes[idx] {
                Node::Const(n, _) => {
                    if prev == u32::MAX {
                        self.get_dependency(n)?;
                        self.dep_graph.owner[idx] = NON_JOB_OWNER;
                    }
                    if let Some(&dep) = self.dep_graph.name_to_job.get(n as usize) {
                        self.dep_graph.record_edge(dep, owner_id);
                    }
                }
                Node::Proj(n, _, a) => {
                    if prev < CHECKED_UNOWNED {
                        self.dep_graph.record_edge(prev, owner_id);
                        continue;
                    }
                    if prev == u32::MAX {
                        self.get_dependency(n)?;
                    }
                    self.dep_graph.owner[idx] = owner_id;
                    if let Some(&dep) = self.dep_graph.name_to_job.get(n as usize) {
                        self.dep_graph.record_edge(dep, owner_id);
                    }
                    todo.push(a);
                }
                Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => {
                    if prev < CHECKED_UNOWNED {
                        self.dep_graph.record_edge(prev, owner_id);
                        continue;
                    }
                    self.dep_graph.owner[idx] = owner_id;
                    todo.push(a);
                    todo.push(b);
                }
                Node::Let(a, b, c) => {
                    if prev < CHECKED_UNOWNED {
                        self.dep_graph.record_edge(prev, owner_id);
                        continue;
                    }
                    self.dep_graph.owner[idx] = owner_id;
                    todo.push(a);
                    todo.push(b);
                    todo.push(c);
                }
                Node::Nat(_) => {
                    if prev == u32::MAX {
                        self.literal_dependencies(&NAT_LITERAL_NAMES)?;
                        self.dep_graph.owner[idx] = NON_JOB_OWNER;
                    }
                }
                Node::Str(_) => {
                    if prev == u32::MAX {
                        self.string_literal_support()?;
                        self.dep_graph.owner[idx] = NON_JOB_OWNER;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
    fn mark_dependency(&mut self, e: Expr) -> bool {
        let old = self.dependencies.replace(e as usize, true);
        if !old && self.transaction.is_some() { self.dependency_undo.push(e as usize); }
        old
    }
    /// Forget memoized dependency walks after the set of visible names changes.
    fn clear_dependencies(&mut self) {
        self.dependencies.clear();
        self.dep_graph.owner.clear();
        self.string_package = false;
    }
    fn literal_dependencies(&self, names: &[&str]) -> Result<()> {
        for name in names {
            if self.spelling(name).is_none() {
                let &n = self.env.name_map().get(*name).ok_or_else(|| format!("missing literal support: {name}"))?;
                self.get_dependency(n)?;
                return Err(self.env.unknown_constant(n));
            }
        }
        Ok(())
    }
    /// A string literal requires the canonical String package: its support
    /// names are declared with Lean's signatures, as in every elaborated
    /// environment.
    pub(crate) fn string_literal_support(&mut self) -> Result<()> {
        if self.string_package {
            return Ok(());
        }
        self.literal_dependencies(&STRING_LITERAL_NAMES)?;
        let known = crate::nbe::Known::resolved(|text| self.spelling(text));
        if !crate::nbe::canonical_string_package(&self.t, &self.env, known) {
            return Err("string literal requires the canonical String package".into());
        }
        self.string_package = true;
        Ok(())
    }
    /// Check the string literals of `root` against [`Self::string_literal_support`].
    pub(crate) fn check_string_literals(&mut self, root: Expr) -> Result<()> {
        if self.string_package {
            return Ok(());
        }
        let mut seen = FxHashSet::default();
        let mut todo = vec![root];
        while let Some(e) = todo.pop() {
            if !seen.insert(e) {
                continue;
            }
            match self.t.nodes[e as usize] {
                Node::Pi(a, b) | Node::Lam(a, b) | Node::App(a, b) => {
                    todo.push(a);
                    todo.push(b);
                }
                Node::Let(a, b, c) => {
                    todo.push(a);
                    todo.push(b);
                    todo.push(c);
                }
                Node::Proj(_, _, a) => todo.push(a),
                Node::Str(_) => return self.string_literal_support(),
                _ => {}
            }
        }
        Ok(())
    }
    /// Settle the pending batch: `Ok` only when its workers checked and accepted every job. The input stands failed
    /// while the batch is settled, so that an unwind out of it leaves the input failed, and a returned verdict restores
    /// the state from before; a returned `Err` does not itself fail the input, the caller's `transaction_result` does.
    fn finish(&mut self) -> Result<()> {
        // The batch is taken before anything can unwind out of here; until a verdict is returned the input stands
        // failed, so that an unwind leaves it failed.
        let failed = std::mem::replace(&mut self.transaction_failed, true);
        let r = self.settle_batch();
        self.transaction_failed = failed;
        r
    }
    /// Join the batch's workers and decide it: `Ok` only when every worker returned normally without a failure and
    /// together covered every job. A panic or a dead worker is reported over any ordinary failure.
    fn settle_batch(&mut self) -> Result<()> {
        let batch = self.pending_batch.take();
        // The original indices some worker returned as checked.
        let mut seen = vec![false; batch.as_ref().map_or(0, |b| b.jobs.len())];
        let mut earliest: Option<(usize, crate::error::Error)> = None;
        let mut panic: Option<(usize, crate::error::Error)> = None;
        for Dispatched { handle, lease } in std::mem::take(&mut self.pending) {
            let received = handle.wait().ok();
            // The worker's value or disconnect came: its fork is gone.
            self.t.retire(lease);
            let (failure, maybe_store, large_release, lost, covered) = settle_worker_outcome(received);
            self.large_checking_release |= large_release;
            if let Some(store) = maybe_store {
                self.stores.push(store);
            }
            if let Some(failure) = failure {
                keep_earliest(if lost { &mut panic } else { &mut earliest }, failure);
            }
            let order = &batch.as_ref().expect("a worker runs for a pending batch").order;
            assert!(covered_indices(order, &covered, &mut seen), "a worker covered positions outside its schedule");
        }
        let verdict = match (panic, earliest) {
            (Some((_, err)), _) => Err(err),
            (None, None) => {
                assert!(seen.iter().all(|&s| s), "accepted batch with unverified declaration");
                Ok(())
            }
            (None, Some((err_idx, err))) => Err(match &batch {
                // Cold path: re-check any unverified job preceding `err_idx` in original submission order so the
                // reported error is independent of the reordered schedule and thread count.
                Some(batch) if batch.reordered && err_idx > 0 => self.recheck(batch, &seen, err_idx).unwrap_or(err),
                _ => err,
            }),
        };
        // The one exit: the batch, with its checking environment, is gone on every verdict.
        if let Some(batch) = batch {
            self.release_batch(batch);
        }
        verdict.map_err(|mut err| {
            err.import(&mut self.t);
            err
        })
    }
    /// The cold re-check of the jobs of `batch` before `before` that no worker covered, under [`catch_worker`]: the first
    /// failure it finds, a panic included.
    fn recheck(&mut self, batch: &PendingBatch, seen: &[bool], before: usize) -> Option<crate::error::Error> {
        // The parser may have built terms since the batch was submitted; its workers are joined, so they freeze.
        self.t.freeze();
        let (terms, lease) = self.t.fork_leased();
        let base = terms.checkpoint();
        let store = self.pooled_store();
        let mut progress = Progress { at: 0, budget: CheckingBudget { bytes: batch.store_budget, large_release: false } };
        let state = RecheckState { terms, store, batch, seen, before, base };
        let found = match catch_worker(state, &mut progress, recheck_run) {
            Ok((found, store)) => {
                self.stores.push(store);
                found.map(|(_, err)| err)
            }
            Err(()) => Some("worker panic".into()),
        };
        // `recheck_run` returned or its unwind was caught: its fork is gone.
        self.t.retire(lease);
        self.large_checking_release |= progress.budget.large_release;
        found
    }
    /// Return and clear the oversized-store release flag from joined checking
    /// threads, including those that reported an error. Pending threads are
    /// counted when they join.
    pub fn take_large_checking_release(&mut self) -> bool {
        std::mem::take(&mut self.large_checking_release)
    }
    /// Release the values of pooled workers' stores, keeping what they know of declarations by name (relevance
    /// signatures and native verdicts), and trim decoded snapshot pages at a quiescent module boundary. Declarations
    /// and handles survive.
    pub fn release_checking_memory(&mut self) -> Result<()> {
        self.transaction_ready()?;
        if !self.jobs.is_empty() || !self.pending.is_empty() {
            return Err("flush before releasing checking memory".into());
        }
        let mut i = 0;
        while i < self.stores.len() {
            self.stores[i].release_values();
            i += 1;
        }
        pages::trim_decoded_pages(self);
        Ok(())
    }
    /// A pooled checking store, or a new one with the base's native verdicts.
    fn pooled_store(&mut self) -> Store {
        match self.stores.pop() {
            Some(store) => store,
            None => Store::with_verdicts(self.base_verdicts.0, self.base_verdicts.1.clone()),
        }
    }
    /// The native verdicts the input knows for the engine-known names `known`: the base's and its pooled stores'.
    pub(crate) fn pooled_verdicts(&self, known: crate::nbe::Known) -> rustc_hash::FxHashMap<Name, bool> {
        let mut verdicts = rustc_hash::FxHashMap::default();
        if self.base_verdicts.0 == known {
            verdicts = self.base_verdicts.1.clone();
        }
        let mut i = 0;
        while i < self.stores.len() {
            if self.stores[i].verdict_known() == known {
                for (&n, &verdict) in self.stores[i].recorded_verdicts() {
                    verdicts.insert(n, verdict);
                }
            }
            i += 1;
        }
        verdicts
    }
    /// The engine-known names as the environment names them ([`crate::synthetic::Context::LIVE`]).
    pub(crate) fn live_known(&self) -> crate::nbe::Known {
        crate::nbe::Known::new(&self.env, &crate::synthetic::Context::LIVE)
    }
    /// The binary Nat operations the current view resolves a spelling to (`spelling`).
    pub(crate) fn visible_operations(&self) -> Vec<Name> {
        let mut operations = Vec::new();
        let mut i = 0;
        while i < crate::native::Op::ALL.len() {
            if let Some(n) = self.spelling(crate::native::Op::ALL[i].spelling()) {
                operations.push(n);
            }
            i += 1;
        }
        operations
    }
    /// The store of inductive checks for a stage checked in `context`, the current view's (`context`): its values of
    /// that context's generation only, and its own verdicts and the base's kept only when they were checked with the
    /// same engine-known names (`Store::for_context`). A stage checks no schemas: an operation without a kept verdict
    /// is not native in it.
    pub(crate) fn package_store(&mut self, context: &crate::synthetic::Context) -> Store {
        let mut store = std::mem::take(&mut self.checks).for_context(context);
        if context.known() == self.base_verdicts.0 {
            for (&n, &verdict) in &self.base_verdicts.1 {
                store.verdicts().entry(n).or_insert(verdict);
            }
        }
        store
    }
    /// Record in the store of inductive checks, at the start of a package and so on the declarations installed before
    /// it, the native verdict of each operation the current view resolves that has none (`package_store`), checked in
    /// the current context (`native::record`), with the operations its schemas build on, found through its
    /// definition closure.
    pub(crate) fn record_package_verdicts(&mut self) {
        let context = self.context();
        let mut store = self.package_store(&context);
        let operations = self.visible_operations();
        crate::native::record(&mut self.t, &self.env, &context, store.verdicts(), &operations);
        self.checks = store;
    }
    /// Finish all queued declaration checks, reporting the first failing
    /// declaration in submission order, then require every mutual definition
    /// block begun by NDJSON records to be complete. After failure, roll back
    /// the active checkpoint or discard the input.
    pub fn flush(&mut self) -> Result<()> {
        self.transaction_ready()?;
        let result = self.submit(STORE_BYTES).and_then(|()| self.finish()).and_then(|()| self.clique_complete());
        self.transaction_result(result)
    }
    /// Every mutual definition block that was begun has all its members.
    fn clique_complete(&self) -> Result<()> {
        match &self.clique {
            None => Ok(()),
            Some(clique) => {
                let next = clique.all[clique.defs.len()];
                Err(format!("incomplete mutual definition block: missing '{}'", self.env.names()[next as usize]).into())
            }
        }
    }
    /// Settle the previous batch, then dispatch the queued jobs as the pending batch, one worker per checking thread.
    /// The batch stands pending only once every worker was dispatched. When a checking thread cannot start, the
    /// workers already dispatched are joined before the error returns, so their stores and large-release flag are
    /// this input's from that return on, as a settled batch's are from its `finish`.
    fn submit(&mut self, store_budget: usize) -> Result<()> {
        self.finish()?;
        if self.jobs.is_empty() {
            return Ok(());
        }
        // From the first fork to the installed batch the input stands failed, so that only an unwind leaves it so.
        let failed = std::mem::replace(&mut self.transaction_failed, true);
        let r = self.submit_jobs(store_budget);
        self.transaction_failed = failed;
        r
    }
    /// Dispatch the queued jobs as the pending batch (`submit`).
    fn submit_jobs(&mut self, store_budget: usize) -> Result<()> {
        self.t.freeze();
        // Schedule declarations in LIFO topological dependency order so each
        // declaration runs close to the declarations and subterms it uses,
        // maximizing worker Store cache locality.
        let jobs = std::sync::Arc::new(std::mem::take(&mut self.jobs));
        let graph = std::mem::take(&mut self.dep_graph);
        let reordered = jobs.len() >= REORDER_MIN_JOBS;
        let order = std::sync::Arc::new(if reordered {
            let mut order = if graph.in_deg.len() == jobs.len() {
                drop(graph.owner);
                drop(graph.name_to_job);
                drop(graph.stamp);
                kahn_lifo_order(jobs.len(), graph.edges, graph.in_deg, graph.out_deg)
            } else {
                drop(graph);
                reorder_jobs(&jobs, &self.t)
            };
            // Jobs of one context generation run together, as a store serves one generation. Generations grow in
            // submission order, so the order stays topological.
            order.sort_by_key(|&i| jobs[i].context.generation);
            order
        } else {
            drop(graph);
            (0..jobs.len()).collect()
        });
        let (env, snapshot) = self.env.snapshot_for_checking();
        // The batch owns the one checking environment; the workers get clones of it, members of its family.
        let batch = PendingBatch {
            jobs: jobs.clone(),
            env,
            order: order.clone(),
            reordered,
            store_budget,
            snapshot,
        };
        let env = &batch.env;
        let workers = crate::verified_driver::workers(self.threads.get(), jobs.len());
        let total = order.len();
        let dispatched = if workers == 1 {
            // Nobody to share the schedule with: one pass over it.
            self.dispatch(1, |_, terms, store| {
                let (env, jobs, order) = (env.clone(), jobs.clone(), order.clone());
                move || worker_entry(terms, &env, store, &jobs, &order, Cursor { next: 0, end: total }, store_budget)
            })
        } else {
            // Partition the reordered schedule into contiguous ranges, one per
            // worker, so each worker walks a single coherent dependency cluster
            // without jumping across other workers' ranges. Idle workers steal
            // from the back of the largest remaining range for load balance.
            let queues: std::sync::Arc<Vec<std::sync::Mutex<(usize, usize)>>> = std::sync::Arc::new(
                (0..workers)
                    .map(|w| {
                        let s = w * total / workers;
                        let e = (w + 1) * total / workers;
                        std::sync::Mutex::new((s, e))
                    })
                    .collect(),
            );
            self.dispatch(workers, |worker_id, terms, store| {
                let (env, jobs, order, queues) = (env.clone(), jobs.clone(), order.clone(), queues.clone());
                move || worker_entry(terms, &env, store, &jobs, &order, Shared { queues: &queues, worker_id }, store_budget)
            })
        };
        let dispatched = match dispatched {
            Ok(dispatched) => dispatched,
            Err(e) => {
                self.release_batch(batch);
                return Err(e.into());
            }
        };
        self.pending = dispatched;
        self.pending_batch = Some(batch);
        Ok(())
    }
    /// Start `workers` checking threads, the `i`-th running `work(i, fork, store)` on a fork of the terms and a pooled
    /// store. When a thread cannot start, the pool has disposed of its work and the threads already started are joined
    /// (`join_abandoned`): the start's error.
    fn dispatch<W: FnOnce() -> (Outcome, bool) + Send + 'static>(
        &mut self,
        workers: usize,
        mut work: impl FnMut(usize, Terms, Store) -> W,
    ) -> std::result::Result<Vec<Dispatched>, String> {
        let mut dispatched = Vec::with_capacity(workers);
        for worker_id in 0..workers {
            let (terms, lease) = self.t.fork_leased();
            // A store refers only to frozen terms and its own universe levels,
            // so it keeps its values and caches from one batch to the next.
            let store = self.pooled_store();
            match checkers::run(work(worker_id, terms, store)) {
                Ok(handle) => dispatched.push(Dispatched { handle, lease }),
                Err(e) => {
                    // The pool dropped the unstarted work, and its fork with it.
                    self.t.retire(lease);
                    self.join_abandoned(dispatched);
                    return Err(e.to_string());
                }
            }
        }
        Ok(dispatched)
    }
    /// The end of a batch: its checking environment is dropped, the workers' clones of it being gone, and the
    /// snapshot's leases are retired.
    fn release_batch(&mut self, batch: PendingBatch) {
        let PendingBatch { env, snapshot, .. } = batch;
        drop(env);
        self.env.retire_snapshot(snapshot);
    }
    /// `f` on this input with its declarations saved: restored when `f` returns `Ok`, kept as `f` left them when it
    /// returns `Err`. The save is local to this call, out of `f`'s reach, and the input stands failed while `f` runs,
    /// so that only an unwind out of `f` leaves it failed.
    pub(crate) fn with_saved_decls<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let saved = self.env.save_decls();
        let r = self.guarded(f);
        match r {
            Ok(_) => self.env.restore_decls(saved),
            Err(_) => self.env.discard_decls(saved),
        }
        r
    }
    /// `f` with the input standing failed until it returns, `Ok` or `Err` alike, when the earlier state is back: an
    /// unwind out of `f` leaves the input failed, a return leaves the decision to the caller.
    fn guarded<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let failed = std::mem::replace(&mut self.transaction_failed, true);
        let r = f(self);
        self.transaction_failed = failed;
        r
    }
    /// Join the workers of a batch whose dispatch failed, once each, keeping their stores and large-release flags; their
    /// verdicts are moot, as the batch fails with the spawn error.
    fn join_abandoned(&mut self, dispatched: Vec<Dispatched>) {
        for Dispatched { handle, lease } in dispatched {
            let received = handle.wait().ok();
            // The worker's value or disconnect came: its fork is gone.
            self.t.retire(lease);
            let (_, store, large_release, _, _) = settle_worker_outcome(received);
            self.large_checking_release |= large_release;
            if let Some(store) = store {
                self.stores.push(store);
            }
        }
    }
}

/// Stack of every checking thread; the engine's recursion is bounded.
pub(crate) const STACK_BYTES: usize = 1 << 30;
/// Size of the entries at which a worker starts its value store afresh: large
/// enough that little is recomputed, small enough to bound each worker's memory.
const STORE_BYTES: usize = 216 << 20;

/// Declarations checked between two snapshots of the environment when using
/// the incremental `declare()` API.
const BATCH: usize = 32768;
/// Minimum batch size to reorder by dependencies.
const REORDER_MIN_JOBS: usize = 256;
/// Chunk sizes for contiguous per-worker ranges and tail work-stealing.
const LOCAL_CHUNK: usize = 64;
const STEAL_MAX: usize = 512;

/// A dispatched worker and the lease of its term fork, retired once its handle has delivered.
struct Dispatched {
    handle: checkers::Handle<Outcome>,
    lease: crate::term::TermsLease,
}

struct PendingBatch {
    /// The leases of `env`'s name arenas.
    snapshot: crate::env::SnapshotLease,
    jobs: std::sync::Arc<Vec<Job>>,
    env: std::sync::Arc<Environment>,
    /// The schedule: the original index of each position.
    order: std::sync::Arc<Vec<usize>>,
    reordered: bool,
    store_budget: usize,
}

/// Whether the universe levels `us` use only the parameters in `decl_mask`, and whether one of their masks overflowed
/// (then the first is `true`): the outcome of the first level that decides.
fn check_level_masks(
    us: &[Level], levels: &crate::arena::Arena<Univ>, masks: &mut NodeMemo<Option<u64>>, ids: &mut FxHashMap<Name, u8>, decl_mask: u64,
) -> (bool, bool) {
    let mut i = 0;
    while i < us.len() {
        let lm = level_mask_of(levels, masks, ids, us[i]);
        if lm & (1u64 << 63) != 0 {
            return (true, true);
        }
        if lm & !decl_mask != 0 {
            return (false, false);
        }
        i += 1;
    }
    (true, false)
}

/// The bit of universe parameter `name` in a level mask, given in the order parameters are first asked for: `None`
/// once 63 are given.
fn level_param_bit_in(ids: &mut FxHashMap<Name, u8>, name: Name) -> Option<u64> {
    if let Some(&bit) = ids.get(&name) {
        return Some(1u64 << bit);
    }
    let next = ids.len();
    if next >= 63 {
        return None;
    }
    let bit = next as u8;
    ids.insert(name, bit);
    Some(1u64 << bit)
}

/// The universe parameters level `l` mentions, as bits of `level_param_bit_in` (bit 63: one without a bit), memoized
/// in `masks` for `l` and the levels it is made of, and for no other level.
fn level_mask_of(levels: &crate::arena::Arena<Univ>, masks: &mut NodeMemo<Option<u64>>, ids: &mut FxHashMap<Name, u8>, l: Level) -> u64 {
    masks.cover(levels.len());
    if let Some(mask) = masks.get(l as usize) {
        return mask;
    }
    let mut todo = vec![l];
    while let Some(&x) = todo.last() {
        if masks.get(x as usize).is_some() {
            todo.pop();
            continue;
        }
        let mask = match levels[x as usize] {
            Univ::Zero => Some(0),
            Univ::Param(p) => Some(level_param_bit_in(ids, p).unwrap_or(1u64 << 63)),
            Univ::Succ(a) => {
                let ma = masks.get(a as usize);
                if ma.is_none() {
                    todo.push(a);
                }
                ma
            }
            Univ::Max(a, b) | Univ::IMax(a, b) => match (masks.get(a as usize), masks.get(b as usize)) {
                (Some(ma), Some(mb)) => Some(ma | mb),
                (ma, mb) => {
                    if ma.is_none() {
                        todo.push(a);
                    }
                    if mb.is_none() {
                        todo.push(b);
                    }
                    None
                }
            },
        };
        if let Some(mask) = mask {
            masks.replace(x as usize, Some(mask));
            todo.pop();
        }
    }
    masks.get(l as usize).expect("a computed level mask")
}

/// Schedule `jobs` in LIFO topological dependency order so each declaration
/// immediately follows the definitions and shared subterms it depends on.
/// Every edge goes from an earlier job index `j < i` to `i`, so the graph is
/// acyclic and every job is visited exactly once in O(|nodes| + |edges|). Its tables hold the jobs' names and the
/// pages of the nodes their declarations reach, not the store's.
fn reorder_jobs(jobs: &[Job], t: &Terms) -> Vec<usize> {
    let n = jobs.len();
    assert!(n < CHECKED_UNOWNED as usize, "too many queued jobs");
    let mut name_to_job: FxHashMap<Name, u32> = FxHashMap::default();
    for (i, job) in jobs.iter().enumerate() {
        name_to_job.insert(job.decl.name, i as u32);
    }
    let contiguous = t.base_nodes().contiguous();
    // The job that reached each node first, plus one: 0 for none.
    let mut owner: NodeMemo<u32> = NodeMemo::default();
    owner.cover(t.nodes.len());
    let mut dep_stamp = vec![u32::MAX; n];
    let mut in_deg = vec![0u32; n];
    let mut out_deg = vec![0u32; n];
    let mut edges: Vec<(u32, u32)> = Vec::with_capacity(n * 3);
    let mut todo: Vec<Expr> = Vec::with_capacity(256);

    for (i, job) in jobs.iter().enumerate() {
        let iu = i as u32;
        todo.clear();
        todo.push(job.decl.ty);
        if let Some(v) = job.value {
            todo.push(v);
        }
        while let Some(e) = todo.pop() {
            let idx = e as usize;
            let prev = owner.get(idx).wrapping_sub(1);
            if prev == iu {
                continue;
            }
            let node = if idx < contiguous.len() { &contiguous[idx] } else { &t.nodes[idx] };
            match node {
                Node::Const(name, _) => {
                    owner.replace(idx, iu + 1);
                    let dep = name_to_job.get(name).copied().unwrap_or(u32::MAX);
                    if dep < iu && dep_stamp[dep as usize] != iu {
                        dep_stamp[dep as usize] = iu;
                        edges.push((dep, iu));
                        in_deg[i] += 1;
                        out_deg[dep as usize] += 1;
                    }
                }
                Node::Proj(name, _, s) => {
                    if prev != u32::MAX {
                        if prev < iu && dep_stamp[prev as usize] != iu {
                            dep_stamp[prev as usize] = iu;
                            edges.push((prev, iu));
                            in_deg[i] += 1;
                            out_deg[prev as usize] += 1;
                        }
                        continue;
                    }
                    owner.replace(idx, iu + 1);
                    let dep = name_to_job.get(name).copied().unwrap_or(u32::MAX);
                    if dep < iu && dep_stamp[dep as usize] != iu {
                        dep_stamp[dep as usize] = iu;
                        edges.push((dep, iu));
                        in_deg[i] += 1;
                        out_deg[dep as usize] += 1;
                    }
                    todo.push(*s);
                }
                Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => {
                    if prev != u32::MAX {
                        if prev < iu && dep_stamp[prev as usize] != iu {
                            dep_stamp[prev as usize] = iu;
                            edges.push((prev, iu));
                            in_deg[i] += 1;
                            out_deg[prev as usize] += 1;
                        }
                        continue;
                    }
                    owner.replace(idx, iu + 1);
                    todo.push(*a);
                    todo.push(*b);
                }
                Node::Let(a, v, b) => {
                    if prev != u32::MAX {
                        if prev < iu && dep_stamp[prev as usize] != iu {
                            dep_stamp[prev as usize] = iu;
                            edges.push((prev, iu));
                            in_deg[i] += 1;
                            out_deg[prev as usize] += 1;
                        }
                        continue;
                    }
                    owner.replace(idx, iu + 1);
                    todo.push(*a);
                    todo.push(*v);
                    todo.push(*b);
                }
                _ => {}
            }
        }
    }
    drop(owner);
    drop(name_to_job);
    drop(dep_stamp);
    drop(todo);

    kahn_lifo_order(n, edges, in_deg, out_deg)
}

fn kahn_lifo_order(
    n: usize,
    edges: Vec<(u32, u32)>,
    mut in_deg: Vec<u32>,
    out_deg: Vec<u32>,
) -> Vec<usize> {
    // Build CSR adjacency list of dependents.
    let mut offsets = vec![0usize; n + 1];
    for i in 0..n {
        offsets[i + 1] = offsets[i] + out_deg[i] as usize;
    }
    let mut cursor = offsets[..n].to_vec();
    let mut targets = vec![0u32; edges.len()];
    for (dep, user) in edges {
        let pos = cursor[dep as usize];
        cursor[dep as usize] = pos + 1;
        targets[pos] = user;
    }
    drop(cursor);
    drop(out_deg);

    // LIFO Kahn's topological sort: push in reverse order so earlier jobs pop first.
    let mut stack = Vec::with_capacity(n);
    for i in (0..n).rev() {
        if in_deg[i] == 0 {
            stack.push(i as u32);
        }
    }
    let mut order = Vec::with_capacity(n);
    while let Some(u) = stack.pop() {
        order.push(u as usize);
        let start = offsets[u as usize];
        let end = offsets[u as usize + 1];
        for &v in targets[start..end].iter().rev() {
            let d = &mut in_deg[v as usize];
            *d -= 1;
            if *d == 0 {
                stack.push(v);
            }
        }
    }
    assert_eq!(order.len(), n, "dependency order must include every job");
    order
}

/// What a worker yields: its first error, keyed by the failing job's original
/// submission index, its value store, whether it released an oversized store,
/// whether a check panicked (the error then stands for the panic), and the
/// schedule positions it checked successfully.
type Outcome = (std::result::Result<(), (usize, crate::error::Error)>, Store, bool, bool, Coverage);

/// Schedule positions, as intervals `[start, end)` of a batch's order.
type Coverage = Vec<(usize, usize)>;

/// Add schedule position `position` to `covered`, extending its last interval when it ends there.
fn cover(covered: &mut Coverage, position: usize) {
    match covered.last_mut() {
        Some((_, end)) if *end == position => *end += 1,
        _ => covered.push((position, position + 1)),
    }
}

struct CheckingBudget {
    bytes: usize,
    large_release: bool,
}

struct Job {
    decl: std::sync::Arc<Decl>,
    value: Option<Expr>,
    theorem: bool,
    /// The limits of the check that declared it, which apply on the thread that checks it.
    limits: crate::limits::Limits,
    /// The spelling context of its check: the declarations installed before it, as the module view routed them.
    context: std::sync::Arc<crate::synthetic::Context>,
}
/// The outcome a worker handle `received` (`None` when the worker died): its failure, by original job index, the store
/// to keep, whether it took a large release, whether it stands for a panic or a dead worker, and the schedule
/// positions it checked (none for a dead worker).
fn settle_worker_outcome(
    received: Option<Outcome>,
) -> (Option<(usize, crate::error::Error)>, Option<Store>, bool, bool, Coverage) {
    match received {
        Some((r, store, large_release, panicked, covered)) => (r.err(), Some(store), large_release, panicked, covered),
        None => (Some((0, "worker panic".into())), None, false, true, Vec::new()),
    }
}

/// Keep in `slot` the failure of the smaller original index, the earlier one of equals.
fn keep_earliest(slot: &mut Option<(usize, crate::error::Error)>, failure: (usize, crate::error::Error)) {
    if slot.as_ref().is_none_or(|(best, _)| failure.0 < *best) {
        *slot = Some(failure);
    }
}

/// Where a worker gets the ranges of schedule positions it checks.
trait Ranges {
    fn next_range(&mut self) -> Option<(usize, usize)>;
}

/// The whole schedule, in chunks from the front, for a batch's only worker.
struct Cursor {
    next: usize,
    end: usize,
}

impl Ranges for Cursor {
    fn next_range(&mut self) -> Option<(usize, usize)> {
        if self.next == self.end {
            return None;
        }
        let start = self.next;
        self.next += (self.end - start).min(LOCAL_CHUNK);
        Some((start, self.next))
    }
}

/// The queues the workers of a batch share, from which worker `worker_id` claims (`claim_range`).
struct Shared<'q> {
    queues: &'q [std::sync::Mutex<(usize, usize)>],
    worker_id: usize,
}

impl Ranges for Shared<'_> {
    fn next_range(&mut self) -> Option<(usize, usize)> {
        claim_range(self.queues, self.worker_id)
    }
}

/// The next range of schedule positions worker `worker_id` checks: a chunk from the front of its own queue, else the
/// back half (at most `STEAL_MAX`) of the fullest other queue, the first of equals; `None` once every queue is empty.
fn claim_range(
    queues: &[std::sync::Mutex<(usize, usize)>],
    worker_id: usize,
) -> Option<(usize, usize)> {
    {
        let mut own = queues[worker_id].lock().unwrap();
        if own.0 < own.1 {
            let take = (own.1 - own.0).min(LOCAL_CHUNK);
            let s = own.0;
            own.0 += take;
            return Some((s, s + take));
        }
    }
    let mut best_idx = 0usize;
    let mut best_rem = 0usize;
    let mut idx = 0usize;
    while idx < queues.len() {
        if idx != worker_id {
            let guard = queues[idx].lock().unwrap();
            let rem = guard.1 - guard.0;
            if rem > best_rem {
                best_idx = idx;
                best_rem = rem;
            }
        }
        idx += 1;
    }
    if best_rem == 0 {
        return None;
    }
    let mut q = queues[best_idx].lock().unwrap();
    let rem = q.1 - q.0;
    if rem == 0 {
        return None;
    }
    let steal = (rem / 2).clamp(1, STEAL_MAX).min(rem);
    let e = q.1;
    q.1 -= steal;
    Some((e - steal, e))
}

/// Check the ranges `ranges` gives until none is left, recording in `progress.at` the original index of each range's
/// first job and in `covered` the positions checked; the term storage and store come back with the verdict.
fn worker_loop(
    mut terms: Terms,
    env: &Environment,
    mut store: Store,
    jobs: &[Job],
    order: &[usize],
    ranges: &mut impl Ranges,
    base: (usize, usize),
    progress: &mut Progress,
    covered: &mut Coverage,
) -> (Terms, Store, std::result::Result<(), (usize, crate::error::Error)>) {
    while let Some(range) = ranges.next_range() {
        progress.at = order[range.0];
        let r;
        (terms, store, r) = check_positions(terms, env, store, jobs, order, range, covered, base, &mut progress.budget);
        if r.is_err() {
            return (terms, store, r);
        }
    }
    (terms, store, Ok(()))
}

/// What a worker's run keeps across a panic in it: the original index of the first job of the range it is in, and
/// its store budget with the large-release flag.
struct Progress {
    at: usize,
    budget: CheckingBudget,
}

/// What a worker's run owns: its term storage, store and range source, and what it checks.
struct WorkerState<'a, R> {
    terms: Terms,
    store: Store,
    ranges: R,
    env: &'a Environment,
    jobs: &'a [Job],
    order: &'a [usize],
    base: (usize, usize),
}

/// `f(state, out)`, or `Err(())` when it panics; `out` keeps what `f` wrote to it before.
fn catch_worker<S, O, R, F: FnOnce(S, &mut O) -> R>(state: S, out: &mut O, f: F) -> std::result::Result<R, ()> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || f(state, out))).map_err(|_| ())
}

/// A worker's checking, run under [`catch_worker`]: its verdict, its store and the schedule positions it checked.
fn worker_run<R: Ranges>(
    mut state: WorkerState<'_, R>,
    progress: &mut Progress,
) -> (std::result::Result<(), (usize, crate::error::Error)>, Store, Coverage) {
    let mut covered = Vec::new();
    let (_, store, r) = worker_loop(
        state.terms,
        state.env,
        state.store,
        state.jobs,
        state.order,
        &mut state.ranges,
        state.base,
        progress,
        &mut covered,
    );
    (r, store, covered)
}

/// A checking worker's whole run over the ranges `ranges` gives: its outcome, and whether no check panicked (a panic is
/// reported at the original index of the range it occurred in, with a fresh store and no positions).
fn worker_entry(
    terms: Terms,
    env: &Environment,
    store: Store,
    jobs: &[Job],
    order: &[usize],
    ranges: impl Ranges,
    store_budget: usize,
) -> (Outcome, bool) {
    let base = terms.checkpoint();
    let mut progress = Progress { at: 0, budget: CheckingBudget { bytes: store_budget, large_release: false } };
    let state = WorkerState { terms, store, ranges, env, jobs, order, base };
    match catch_worker(state, &mut progress, worker_run) {
        Ok((r, store, covered)) => ((r, store, progress.budget.large_release, false, covered), true),
        Err(()) => {
            let failure = Err((progress.at, "worker panic".into()));
            ((failure, Store::default(), progress.budget.large_release, true, Vec::new()), false)
        }
    }
}

/// Check the jobs at schedule positions `start..end` of `order` on one worker, in order, adding each position checked to
/// `covered`; the first failure ends the run. The term storage and store come back with the verdict.
fn check_positions(
    mut t: Terms,
    env: &Environment,
    mut store: Store,
    jobs: &[Job],
    order: &[usize],
    (start, end): (usize, usize),
    covered: &mut Coverage,
    base: (usize, usize),
    budget: &mut CheckingBudget,
) -> (Terms, Store, std::result::Result<(), (usize, crate::error::Error)>) {
    let mut position = start;
    while position < end {
        let orig_idx = order[position];
        let r;
        (t, store, r) = check_one(t, env, store, &jobs[orig_idx], base, budget);
        if let Err(e) = r {
            return (t, store, Err((orig_idx, e)));
        }
        cover(covered, position);
        position += 1;
    }
    (t, store, Ok(()))
}

/// Check `job` on the term storage and store a worker owns, which it hands back with the verdict, clearing the store
/// (and the terms added since `base`) when the check left it over its budget or left terms above `base`.
fn check_one(
    t: Terms,
    env: &Environment,
    store: Store,
    job: &Job,
    base: (usize, usize),
    budget: &mut CheckingBudget,
) -> (Terms, Store, Result<()>) {
    let (mut t, mut store, r) = check_job(t, env, store, job);
    let size = store.size();
    // Each check starts within budget. Above two budgets, this one
    // declaration grew the store by more than a whole reusable store.
    let oversized = size > 2 * budget.bytes;
    budget.large_release |= oversized;
    if let Err(e) = r {
        // The diagnostic owns its syntax. A failed check leaves no store to keep.
        return (t, Store::default(), Err(e.context(&env.names()[job.decl.name as usize])));
    }
    // An accepted check that left terms above the worker's base, as a retried check could, keeps no store: the store
    // is kept only at the base's terms.
    if size > budget.bytes || t.checkpoint() != base {
        if oversized {
            store.release_values();
        } else {
            store.clear();
        }
        t.rewind(base);
    }
    (t, store, Ok(()))
}

/// The original indices that workers' coverage `covered` of the schedule `order` checked, marked in `seen`: `seen[i]`
/// for the index `i = order[p]` of each covered position `p`. False when an interval leaves the schedule.
fn covered_indices(order: &[usize], covered: &[(usize, usize)], seen: &mut [bool]) -> bool {
    for &(start, end) in covered {
        if start > end || end > order.len() {
            return false;
        }
        for &orig_idx in &order[start..end] {
            seen[orig_idx] = true;
        }
    }
    true
}

/// What the cold re-check owns: its term storage and store, and the batch it checks again.
struct RecheckState<'a> {
    terms: Terms,
    store: Store,
    batch: &'a PendingBatch,
    seen: &'a [bool],
    before: usize,
    base: (usize, usize),
}

/// The cold re-check, run under [`catch_worker`]: check again, in submission order, each job before `before` that no
/// worker covered, recording in `progress.at` the one being checked; its first failure and its store.
fn recheck_run(mut state: RecheckState<'_>, progress: &mut Progress) -> (Option<(usize, crate::error::Error)>, Store) {
    let mut orig_idx = 0;
    while orig_idx < state.before {
        if !state.seen[orig_idx] {
            progress.at = orig_idx;
            let job = &state.batch.jobs[orig_idx];
            let (t, store, r) = check_one(state.terms, &state.batch.env, state.store, job, state.base, &mut progress.budget);
            state.terms = t;
            state.store = store;
            if let Err(e) = r {
                return (Some((orig_idx, e)), state.store);
            }
        }
        orig_idx += 1;
    }
    (None, state.store)
}

fn check_job(
    t: Terms,
    env: &Environment,
    store: Store,
    job: &Job,
) -> (Terms, Store, Result<()>) {
    #[cfg(test)]
    tests::panic_probe(env, job);
    #[cfg(test)]
    let before = store.generation();
    // A store's values may depend on how spellings resolve, so it serves the jobs of one context generation.
    let store = store.for_context(&job.context);
    #[cfg(test)]
    tests::store_probe(env, job, before, &store);
    check_validated(t, env, store, job)
}

/// The expected signature is temporary. Its nodes and levels must not become the base of a cached worker result.
fn validate_worker_signature(t: &mut Terms, env: &Environment, context: &crate::synthetic::Context, decl: &Decl) -> Result<()> {
    let base = t.checkpoint();
    let result = crate::builtins::validate(t, env, context, decl);
    if t.checkpoint() != base {
        t.rewind(base);
    }
    result
}

/// The job's check, its spellings resolved in its context.
fn check_validated(mut t: Terms, env: &Environment, store: Store, job: &Job) -> (Terms, Store, Result<()>) {
    if let Err(e) = validate_worker_signature(&mut t, env, &job.context, &job.decl) {
        return (t, store, Err(e));
    }
    crate::check::check_declaration(t, env, &job.context, store, &job.decl, job.value, job.theorem, job.limits)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn input_with(threads: usize) -> Input {
        Input::new(NonZeroUsize::new(threads).unwrap())
    }

    /// `reorder_jobs` schedules each job once, after the jobs whose constants its declaration uses, from tables of the
    /// jobs' names and the nodes their declarations reach.
    #[test]
    fn reordered_jobs_are_a_topological_permutation() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let identity = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        for k in 0..10_000u32 {
            input.t.node(Node::Nat(std::sync::Arc::new(k.into())));
        }
        let mut uses = Vec::new();
        let mut previous: Option<Name> = None;
        for k in 0..2 * REORDER_MIN_JOBS {
            let name = input.env.name(&format!("d{k}"));
            let value = match previous {
                Some(p) if k % 3 != 0 => {
                    uses.push((name, p));
                    input.t.constant(p, &[])
                }
                _ => identity,
            };
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty: arrow }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
            previous = Some(name);
        }
        let order = reorder_jobs(&input.jobs, &input.t);
        let mut seen = vec![false; input.jobs.len()];
        for &i in &order {
            assert!(!std::mem::replace(&mut seen[i], true), "job {i} scheduled twice");
        }
        assert!(seen.iter().all(|&s| s), "every job scheduled");
        let position: FxHashMap<Name, usize> = order.iter().enumerate().map(|(at, &i)| (input.jobs[i].decl.name, at)).collect();
        for (user, used) in uses {
            assert!(position[&used] < position[&user]);
        }
    }

    /// A dependency memo over a large store holds the pages of the nodes a module's declarations reach, not the store.
    /// A rollback forgets the marks made since its checkpoint.
    #[test]
    fn the_dependency_memo_is_sized_by_what_a_module_reaches() {
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let arrow = input.t.node(Node::Pi(prop, prop));
        for k in 0..100_000u32 {
            input.t.node(Node::Nat(std::sync::Arc::new(k.into())));
        }
        axiom_named(&mut input, "z", prop);
        assert!(input.dependencies.get(prop as usize));
        let checkpoint = input.checkpoint().unwrap();
        axiom_named(&mut input, "a", arrow);
        assert!(input.dependencies.get(arrow as usize));
        assert_eq!(input.dependencies.len(), input.t.nodes.len());
        assert_eq!(input.dependencies.pages_held(), 1);
        let twice = input.t.node(Node::Pi(arrow, arrow));
        axiom_named(&mut input, "b", twice);
        assert!(input.dependencies.get(twice as usize));
        assert_eq!(input.dependencies.pages_held(), 2);
        input.rollback(checkpoint).unwrap();
        assert!(!input.dependencies.get(arrow as usize) && input.dependencies.get(prop as usize));
        assert!(input.dependencies.pages_held() <= 2);
        axiom_named(&mut input, "a", arrow);
        assert!(input.dependencies.get(arrow as usize));
    }

    /// Universe-scope checks give the verdicts of `params_within` for levels made before the level masks' memo started
    /// and after it, and for a level made again at a handle a rollback freed.
    #[test]
    fn universe_masks_cover_levels_made_before_and_after_the_memo_started() {
        use crate::declaration::{Declaration, Signature};
        let mut input = input_with(1);
        let [u, v, w] = ["u", "v", "w"].map(|n| input.env.name(n));
        let lu = input.t.level(Univ::Param(u));
        let lv = input.t.level(Univ::Param(v));
        let max = input.t.level(Univ::Max(lu, lv));
        let sort_max = input.t.node(Node::Sort(max));
        let axiom = |input: &mut Input, name: &str, params: Vec<Name>, ty: Expr| {
            let name = input.env.name(name);
            input.declare(Declaration::Axiom { signature: Signature { name, params, ty }, unsafe_: false })
        };
        // A refused declaration fails its transaction: each is tried under a checkpoint rolled back after it.
        let refused = |input: &mut Input, name: &str, params: Vec<Name>, ty: Expr| {
            let checkpoint = input.checkpoint().unwrap();
            assert!(axiom(input, name, params, ty).is_err(), "{name} is refused");
            input.rollback(checkpoint).unwrap();
        };
        assert!(axiom(&mut input, "both", vec![u, v], sort_max).is_ok());
        refused(&mut input, "only_u", vec![u], sort_max);
        let checkpoint = input.checkpoint().unwrap();
        let lw = input.t.level(Univ::Param(w));
        let succ_w = input.t.level(Univ::Succ(lw));
        let sort_succ = input.t.node(Node::Sort(succ_w));
        assert!(axiom(&mut input, "w_in", vec![w], sort_succ).is_ok());
        refused(&mut input, "w_out", vec![u], sort_succ);
        input.rollback(checkpoint).unwrap();
        // The handle of `w` now names `succ u`: its mask is computed again, not read from before the rollback.
        let succ_u = input.t.level(Univ::Succ(lu));
        assert_eq!(succ_u, lw);
        let sort_succ_u = input.t.node(Node::Sort(succ_u));
        assert!(axiom(&mut input, "u_in", vec![u], sort_succ_u).is_ok());
        refused(&mut input, "u_out", vec![w], sort_succ_u);
    }

    /// The axiom `name : ty`.
    fn axiom_named(input: &mut Input, name: &str, ty: Expr) -> Name {
        use crate::declaration::{Declaration, Signature};
        let n = input.env.name(name);
        input.declare(Declaration::Axiom { signature: Signature { name: n, params: vec![], ty }, unsafe_: false }).unwrap();
        n
    }

    /// `job` with value `value`.
    fn variant(job: &Job, value: Option<Expr>) -> Job {
        Job { decl: std::sync::Arc::clone(&job.decl), value, theorem: job.theorem, limits: job.limits, context: std::sync::Arc::clone(&job.context) }
    }

    #[test]
    fn validating_a_reserved_axiom_preserves_the_worker_term_arenas() {
        let mut input = input_with(1);
        input.read(include_bytes!("../tests/reserved/prelude.ndjson").as_slice(), None).unwrap();
        let context = input.context();
        let prop = input.t.node(Node::Sort(0));
        let mut decl = input.env.get(input.env.name_map()["propext"]).unwrap().clone();
        input.t.freeze();
        let (mut worker, lease) = input.t.fork_leased();
        let base = worker.checkpoint();
        validate_worker_signature(&mut worker, &input.env, &context, &decl).unwrap();
        assert_eq!(worker.checkpoint(), base);
        decl.ty = prop;
        let err = validate_worker_signature(&mut worker, &input.env, &context, &decl).unwrap_err();
        assert!(err.to_string().contains("reserved declaration signature mismatch: propext"), "{err}");
        assert_eq!(worker.checkpoint(), base);
        drop(worker);
        input.t.retire(lease);
    }

    /// The queued job of declaration `name`.
    fn queued(input: &Input, name: Name) -> &Job {
        input.jobs.iter().find(|j| j.decl.name == name).unwrap()
    }

    /// A job resolves spellings among the declarations installed before its own: a fresh `axiom eagerReduce : Prop`
    /// does not resolve its own name, the next declaration's job does, in a later context generation.
    #[test]
    fn a_job_resolves_spellings_without_its_own_declaration() {
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let eager = axiom_named(&mut input, crate::nbe::EAGER_REDUCE_NAME, prop);
        let after = axiom_named(&mut input, "after", prop);
        let (own, next) = (&queued(&input, eager).context, &queued(&input, after).context);
        assert_eq!(own.get(crate::nbe::EAGER_REDUCE_NAME), None);
        assert_eq!(next.get(crate::nbe::EAGER_REDUCE_NAME), Some(eager));
        assert!(next.generation > own.generation);
        input.flush().unwrap();
    }

    /// The pinned `v4.35.0` arithmetic package, after the axiom `A : Type` and the definition `d : Type := A`.
    fn arithmetic_after_definition() -> (Input, Name, Name) {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let one = input.t.succ(0);
        let ty = input.t.node(Node::Sort(one));
        let a = axiom_named(&mut input, "A", ty);
        let at = input.t.constant(a, &[]);
        let d = input.env.name("d");
        input.declare(Declaration::Definition { signature: Signature { name: d, params: vec![], ty }, value: at, hints: Hints::Abbrev, safety: Safety::Safe }).unwrap();
        (input, a, d)
    }

    /// A job queued before a builtin was declared does not see it, though its batch has it: checking the literal
    /// `5` as its value, `Nat` is an unknown constant. A job queued after it gets past the literal.
    #[test]
    fn a_job_queued_before_a_builtin_does_not_see_it() {
        let (mut input, a, d) = arithmetic_after_definition();
        let five = input.t.node(Node::Nat(std::sync::Arc::new(5u32.into())));
        let early = variant(queued(&input, d), Some(five));
        input.read(include_str!("../tests/nat-init-4.35.0.ndjson").as_bytes(), None).unwrap();
        let at = input.t.constant(a, &[]);
        let later = axiom_named(&mut input, "later", at);
        let late = variant(&early, Some(five));
        let late = Job { context: std::sync::Arc::clone(&queued(&input, later).context), ..late };
        input.flush().unwrap();
        input.t.freeze();
        let (env, env_lease) = input.env.snapshot_for_checking();
        let nat = env.name_map()["Nat"];
        let (base, lease) = input.t.fork_leased();
        let (_, _, r) = check_job(base.fork(), &env, Store::default(), &early);
        assert_eq!(r.map_err(|e| e.to_string()), Err(env.unknown_constant(nat).to_string()));
        let (_, _, r) = check_job(base.fork(), &env, Store::default(), &late);
        drop(env);
        input.env.retire_snapshot(env_lease);
        drop(base);
        input.t.retire(lease);
        assert!(!r.unwrap_err().to_string().contains("unknown constant"));
    }

    /// A store warmed by a job queued before `Nat` serves a job queued after it, which types a numeral at `Nat`, only
    /// fresh, and that job is accepted.
    #[test]
    fn a_store_from_before_a_builtin_serves_a_job_after_it_fresh() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let (mut input, _, d) = arithmetic_after_definition();
        let early = variant(queued(&input, d), queued(&input, d).value);
        input.read(include_str!("../tests/nat-init-4.35.0.ndjson").as_bytes(), None).unwrap();
        let nat = input.env.name_map()["Nat"];
        let natt = input.t.constant(nat, &[]);
        let five = input.t.node(Node::Nat(std::sync::Arc::new(5u32.into())));
        let n = input.env.name("five");
        input.declare(Declaration::Definition { signature: Signature { name: n, params: vec![], ty: natt }, value: five, hints: Hints::Abbrev, safety: Safety::Safe }).unwrap();
        let late = variant(queued(&input, n), Some(five));
        assert_eq!(early.context.get("Nat"), None);
        assert_eq!(late.context.get("Nat"), Some(nat));
        input.flush().unwrap();
        input.t.freeze();
        let (env, env_lease) = input.env.snapshot_for_checking();
        let (base, lease) = input.t.fork_leased();
        let (_, warm, r) = check_job(base.fork(), &env, Store::default(), &early);
        r.unwrap();
        let (_, store, r) = check_job(base.fork(), &env, warm, &late);
        drop(env);
        input.env.retire_snapshot(env_lease);
        drop(base);
        input.t.retire(lease);
        r.unwrap();
        assert_eq!(store.generation(), Some(late.context.generation));
    }

    /// A spelling installed while the declarations are saved and dropped when they are restored resolves no more after
    /// the restoration: the next context resolves the spellings anew, in a new generation, and the next store of
    /// inductive checks has that generation's values and that context's engine-known names.
    #[test]
    fn a_restored_map_is_resolved_anew() {
        use crate::declaration::Signature;
        let mut input = Input::new(NonZeroUsize::MIN);
        let prop = input.t.node(Node::Sort(0));
        let eager = input.env.name(crate::nbe::EAGER_REDUCE_NAME);
        let before = input.context();
        let saved = input
            .with_saved_decls(|input| {
                let d = Signature { name: eager, params: vec![], ty: prop }.into_decl(input, Kind::Axiom, false, false)?;
                input.env.insert(d)?;
                Ok(input.context())
            })
            .unwrap();
        assert_eq!(before.known().eager_reduce, None);
        assert_eq!(saved.known().eager_reduce, Some(eager));
        assert!(!input.env.contains_decl(eager));
        let after = input.context();
        assert_eq!(after.known().eager_reduce, None);
        assert!(after.generation > saved.generation);
        input.checks = Store::default().for_context(&saved);
        let store = input.package_store(&after);
        assert_eq!(store.generation(), Some(after.generation));
        assert_eq!(store.verdict_known(), after.known());
    }

    /// Native verdicts are kept only for a context that resolves every engine-known name as the one they were checked
    /// with. Two contexts that agree on the result heads (`Nat`, `Nat.zero`, `Nat.succ`, `Bool.true`, `Bool.false`)
    /// but not on `String` share none: not through a store's next generation, an engine, the pooled stores or the base.
    #[test]
    fn native_verdicts_need_every_engine_known_name_alike() {
        use crate::synthetic::{Context, Resolutions, SPELLINGS};
        let at = |text: &str| SPELLINGS.iter().position(|&s| s == text).unwrap();
        let mut names: Resolutions = [None; SPELLINGS.len()];
        for (k, text) in ["Nat", "Nat.zero", "Nat.succ", "Bool.true", "Bool.false"].into_iter().enumerate() {
            names[at(text)] = Some(k as Name + 1);
        }
        let without_string = Context::new(1, names);
        names[at("String")] = Some(10);
        let with_string = Context::new(2, names);
        let later = Context::new(3, names);
        let (old, new) = (without_string.known(), with_string.known());
        assert_ne!(old, new);
        let add: Name = 20;
        let recorded = |context: &Context| {
            let mut store = Store::default().for_context(context);
            store.verdicts().insert(add, true);
            store
        };
        // A store's next generation.
        let store = recorded(&without_string).for_context(&with_string);
        assert!(store.recorded_verdicts().is_empty());
        let store = recorded(&with_string).for_context(&later);
        assert_eq!(store.recorded_verdicts().get(&add), Some(&true));
        // An engine.
        let env = Environment::new();
        let engine = crate::nbe::Engine::new(Terms::new(), None, None, &env, &with_string, recorded(&without_string), vec![], false, false);
        let (_, store) = engine.into_parts();
        assert!(store.recorded_verdicts().is_empty());
        // The pooled stores and the base.
        let mut input = Input::new(NonZeroUsize::MIN);
        input.stores.push(recorded(&without_string));
        input.base_verdicts = (old, [(add, true)].into_iter().collect());
        assert!(input.pooled_verdicts(new).is_empty());
        assert_eq!(input.pooled_verdicts(old).get(&add), Some(&true));
        input.stores.clear();
        assert!(input.pooled_store().for_context(&with_string).recorded_verdicts().is_empty());
        assert_eq!(input.pooled_store().for_context(&without_string).recorded_verdicts().get(&add), Some(&true));
        // The store of inductive checks, under the view's context (here resolving none of the names).
        input.checks = recorded(&without_string);
        let context = input.context();
        assert!(input.package_store(&context).recorded_verdicts().is_empty());
    }

    /// A store serves the jobs of one context generation: a job of a later generation checks with a fresh store, which
    /// keeps the native verdicts a job of an earlier one recorded when the later context resolves every engine-known
    /// name alike (here it differs only on `semiOutParam`, which the engine does not know), and drops them when it does not
    /// (on `eagerReduce`).
    #[test]
    fn a_store_serves_one_context_generation() {
        use crate::declaration::{Declaration, Signature};
        let (mut input, a, _) = arithmetic_after_definition();
        input.read(include_str!("../tests/nat-init-4.35.0.ndjson").as_bytes(), None).unwrap();
        let names = |s: &str| input.env.name_map()[s];
        let (nat, div, eq, refl) = (names("Nat"), names("Nat.div"), names("Eq"), names("Eq.refl"));
        let one = input.t.succ(0);
        let natt = input.t.constant(nat, &[]);
        let [big, half, two] = [num_bigint::BigUint::from(1u32) << 70usize, num_bigint::BigUint::from(1u32) << 69usize, 2u32.into()]
            .map(|k| input.t.node(Node::Nat(std::sync::Arc::new(k))));
        let divf = input.t.constant(div, &[]);
        let quotient = input.t.apps(divf, &[big, two]);
        let eqf = input.t.constant(eq, &[one]);
        let ty = input.t.apps(eqf, &[natt, quotient, half]);
        let reflf = input.t.constant(refl, &[one]);
        let value = input.t.apps(reflf, &[natt, half]);
        let x = input.env.name("x");
        input.declare(Declaration::Theorem { signature: Signature { name: x, params: vec![], ty }, value }).unwrap();
        let at = input.t.constant(a, &[]);
        let same = axiom_named(&mut input, "same", at);
        let prop = input.t.node(Node::Sort(0));
        axiom_named(&mut input, "semiOutParam", prop);
        let other = axiom_named(&mut input, "other", at);
        axiom_named(&mut input, crate::nbe::EAGER_REDUCE_NAME, prop);
        let unknown = axiom_named(&mut input, "unknown", at);
        input.t.freeze();
        let (env, env_lease) = input.env.snapshot_for_checking();
        let (base, lease) = input.t.fork_leased();
        let (job, same, other, unknown) = (queued(&input, x), queued(&input, same), queued(&input, other), queued(&input, unknown));
        assert_eq!(same.context.generation, job.context.generation);
        assert!(other.context.generation > job.context.generation);
        assert!(unknown.context.generation > other.context.generation);
        let (_, warm, r) = check_job(base.fork(), &env, Store::default(), job);
        r.unwrap();
        // `Nat.div`'s verdict and those of `Nat.sub` and `Nat.ble`, which its schemas build on.
        assert_eq!(warm.authorizations(), 3);
        let (_, kept, r) = check_job(base.fork(), &env, warm, same);
        r.unwrap();
        assert_eq!(kept.authorizations(), 3);
        let (_, fresh, r) = check_job(base.fork(), &env, kept, other);
        r.unwrap();
        assert_eq!(fresh.authorizations(), 3);
        assert_eq!(fresh.generation(), Some(other.context.generation));
        let (_, dropped, r) = check_job(base.fork(), &env, fresh, unknown);
        r.unwrap();
        assert_eq!(dropped.authorizations(), 0);
        drop(base);
        input.t.retire(lease);
        drop(env);
        input.env.retire_snapshot(env_lease);
        input.flush().unwrap();
    }

    /// An export's `max u 0` and `imax u 0` stay as written, equivalent to `u` and `0` but not merged with them.
    #[test]
    fn imported_levels_keep_their_written_form() {
        use crate::ingest::LevelRecord;
        let mut input = input_with(1);
        let u = input.env.name("u");
        input.names.insert(Index::Small(1), u);
        input.level_record(Index::Small(1), LevelRecord::Param(Index::Small(1))).unwrap();
        input.level_record(Index::Small(2), LevelRecord::Max(Index::Small(1), Index::Small(0))).unwrap();
        input.level_record(Index::Small(3), LevelRecord::IMax(Index::Small(1), Index::Small(0))).unwrap();
        let [p, m, i] = [1, 2, 3].map(|k| input.level_index(&Index::Small(k)).unwrap());
        assert!(matches!(input.t.u.levels[m as usize], Univ::Max(a, 0) if a == p));
        assert!(matches!(input.t.u.levels[i as usize], Univ::IMax(a, 0) if a == p));
        assert!(input.t.level_eq(m, p) && input.t.level_eq(i, 0));
    }

    /// The name of a declaration whose check panics, and the checking threads
    /// it panicked on.
    const PANIC_PROBE: &str = "checking_thread_panic_probe";
    static PANICKED: std::sync::Mutex<Vec<std::thread::ThreadId>> = std::sync::Mutex::new(Vec::new());

    /// How often each declaration was checked, by name.
    static CHECKS: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());

    /// The stores checks got, by declaration name: the generation of the store handed in, and the native
    /// authorisations of the store the check ran with.
    static STORES: std::sync::Mutex<Vec<(String, Option<u64>, usize)>> = std::sync::Mutex::new(Vec::new());

    pub(super) fn store_probe(env: &Environment, job: &Job, before: Option<u64>, store: &Store) {
        STORES.lock().unwrap().push((env.names()[job.decl.name as usize].to_string(), before, store.authorizations()));
    }

    /// The generation of the store `name`'s one check was handed, and the authorisations it ran with.
    fn store_of(name: &str) -> (Option<u64>, usize) {
        let stores = STORES.lock().unwrap();
        let mut of = stores.iter().filter(|(n, _, _)| n == name);
        let &(_, before, authorizations) = of.next().unwrap();
        assert!(of.next().is_none(), "{name} checked twice");
        (before, authorizations)
    }

    fn checks_of(name: &str) -> usize {
        CHECKS.lock().unwrap().iter().filter(|n| *n == name).count()
    }

    pub(super) fn panic_probe(env: &Environment, job: &Job) {
        CHECKS.lock().unwrap().push(env.names()[job.decl.name as usize].to_string());
        if *env.names()[job.decl.name as usize] == *PANIC_PROBE {
            PANICKED.lock().unwrap().push(std::thread::current().id());
            panic!("checking thread panic probe");
        }
    }

    /// An accepted check that leaves the worker's terms above its base keeps no store: `check_one` rewinds the terms to
    /// the base and clears the store, within budget too, as after a retried check whose first attempt read back a
    /// diagnostic. At the base the same check keeps its store.
    #[test]
    fn an_accepted_check_above_the_base_rewinds_the_terms_and_clears_the_store() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let value = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        let name = input.env.name("above_base");
        input.declare(Declaration::Definition {
            signature: Signature { name, params: vec![], ty: arrow }, value,
            hints: Hints::Abbrev, safety: Safety::Safe,
        }).unwrap();
        input.t.freeze();
        let job = &input.jobs[0];
        // Ample, and `check_one`'s `2 * bytes` does not overflow.
        let unlimited = || CheckingBudget { bytes: usize::MAX / 2, large_release: false };
        let (t, at_base) = input.t.fork_leased();
        let base = t.checkpoint();
        let (t, store, r) = check_one(t, &input.env, Store::default(), job, base, &mut unlimited());
        r.unwrap();
        assert_eq!(t.checkpoint(), base);
        assert!(store.size() > 0, "an accepted check at the base keeps its store");
        drop(t);
        input.t.retire(at_base);
        let (mut t, above_base) = input.t.fork_leased();
        // Terms a read-back added during an earlier attempt of the check.
        t.node(Node::Pi(arrow, arrow));
        assert_ne!(t.checkpoint(), base);
        let (t, store, r) = check_one(t, &input.env, store, job, base, &mut unlimited());
        r.unwrap();
        assert_eq!(t.checkpoint(), base);
        assert_eq!(store.size(), Store::default().size());
        drop(t);
        input.t.retire(above_base);
    }

    /// Declare identity functions `names` on `Prop`, those marked `false` at
    /// the type `Prop`, and check them as one batch.
    fn identity_batch(input: &mut Input, names: &[(&str, bool)]) -> Result<()> {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let value = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        for &(name, accepted) in names {
            let name = input.env.name(name);
            let ty = if accepted { arrow } else { prop };
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value,
                hints: Hints::Abbrev, safety: Safety::Safe,
            })?;
        }
        input.flush()
    }

    #[test]
    fn a_batch_after_a_worker_panic_checks_as_on_new_threads() {
        let batch = [("before", true), ("wrong", false), ("after", true)];
        let fresh = identity_batch(&mut input_with(2), &batch).unwrap_err().to_string();
        let panic = identity_batch(&mut input_with(2), &[("first", true), (PANIC_PROBE, true)]).unwrap_err();
        assert!(panic.to_string().contains("worker panic"), "{panic}");
        assert_eq!(identity_batch(&mut input_with(2), &batch).unwrap_err().to_string(), fresh);
        identity_batch(&mut input_with(2), &[("before", true), ("after", true)]).unwrap();
        // The thread a check panicked on runs no later work.
        let panicked = PANICKED.lock().unwrap().clone();
        assert!(!panicked.is_empty());
        for _ in 0..64 {
            let id = checkers::run(|| (std::thread::current().id(), true)).unwrap().wait().unwrap();
            assert!(!panicked.contains(&id));
        }
    }

    /// A reordered batch reports its first failing declaration in submission order, also when the error of a later
    /// one, checked first, mentions a worker panic: `worker panic` uses `a`, so it is scheduled right after `a`,
    /// before the earlier `first_wrong`.
    #[test]
    fn a_diagnostic_mentioning_a_worker_panic_is_reported_in_submission_order() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let identity = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        let a = input.env.name("a");
        let uses_a = input.t.constant(a, &[]);
        let mut batch = vec![("first", arrow, identity), ("a", arrow, identity), ("first_wrong", prop, identity), ("worker panic", prop, uses_a)];
        let fillers: Vec<String> = (batch.len()..REORDER_MIN_JOBS).map(|i| format!("ok{i}")).collect();
        batch.extend(fillers.iter().map(|n| (n.as_str(), arrow, identity)));
        for (name, ty, value) in batch {
            let name = input.env.name(name);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
        }
        let error = input.flush().unwrap_err().to_string();
        assert!(error.contains("first_wrong"), "{error}");
    }

    /// A reordered batch whose check panics reports the panic without checking earlier declarations again on the
    /// calling thread: `panic` ends a chain of declarations longer than a chunk, so the range it panics in starts after
    /// the earlier `first_wrong`, which the schedule has not reached.
    #[test]
    fn a_caught_panic_is_reported_without_a_retry() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let identity = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        let mut declare = |input: &mut Input, name: &str, ty, value| {
            let name = input.env.name(name);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
            input.t.constant(name, &[])
        };
        declare(&mut input, "first", arrow, identity);
        let mut link = declare(&mut input, "a", arrow, identity);
        declare(&mut input, "first_wrong", prop, identity);
        for i in 0..=LOCAL_CHUNK {
            link = declare(&mut input, &format!("chain{i}"), arrow, link);
        }
        declare(&mut input, PANIC_PROBE, arrow, link);
        let mut i = 0;
        while input.jobs.len() < REORDER_MIN_JOBS {
            declare(&mut input, &format!("ok{i}"), arrow, identity);
            i += 1;
        }
        let error = input.flush().unwrap_err().to_string();
        assert!(error.contains("worker panic"), "{error}");
    }

    /// A batch's only worker takes the chunks a single shared queue would give it.
    #[test]
    fn a_single_workers_cursor_gives_the_ranges_of_a_single_queue() {
        for total in [0, 1, LOCAL_CHUNK - 1, LOCAL_CHUNK, LOCAL_CHUNK + 1, 5 * LOCAL_CHUNK + 3] {
            let mut cursor = Cursor { next: 0, end: total };
            let queues = [std::sync::Mutex::new((0, total))];
            let mut shared = Shared { queues: &queues, worker_id: 0 };
            let ranges = |r: &mut dyn FnMut() -> Option<(usize, usize)>| std::iter::from_fn(r).collect::<Vec<_>>();
            assert_eq!(ranges(&mut || cursor.next_range()), ranges(&mut || shared.next_range()), "{total}");
        }
    }

    /// Coverage records each position once, as intervals that grow while positions follow on.
    #[test]
    fn coverage_extends_its_last_interval() {
        let mut covered = Vec::new();
        for position in [0, 1, 2, 7, 8, 3] {
            cover(&mut covered, position);
        }
        assert_eq!(covered, [(0, 3), (7, 9), (3, 4)]);
    }

    /// A worker whose check panics returns no positions, though it checked one before the panic.
    #[test]
    fn a_panicking_worker_returns_no_positions() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let value = input.t.node(Node::Lam(prop, bound));
        let ty = input.t.node(Node::Pi(prop, prop));
        for name in ["before", PANIC_PROBE, "after"] {
            let name = input.env.name(name);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
        }
        input.t.freeze();
        let (env, env_lease) = input.env.snapshot_for_checking();
        let order = [0, 1, 2];
        let (base, lease) = input.t.fork_leased();
        let ((r, _, _, panicked, covered), reusable) =
            worker_entry(base.fork(), &env, Store::default(), &input.jobs, &order, Cursor { next: 0, end: 3 }, STORE_BYTES);
        drop(env);
        input.env.retire_snapshot(env_lease);
        drop(base);
        input.t.retire(lease);
        assert!(r.is_err() && panicked && !reusable);
        assert!(covered.is_empty());
    }

    /// The fold of workers' coverage marks the original index at each covered position of the schedule, and refuses an
    /// interval that leaves it.
    #[test]
    fn coverage_marks_the_indices_at_its_positions() {
        let order = [2, 0, 1];
        let mut seen = [false; 3];
        assert!(covered_indices(&order, &[(0, 1)], &mut seen));
        assert_eq!(seen, [false, false, true]);
        assert!(covered_indices(&order, &[(1, 3)], &mut seen));
        assert_eq!(seen, [true, true, true]);
        assert!(!covered_indices(&order, &[(2, 4)], &mut [false; 3]));
        assert!(!covered_indices(&order, &[(2, 1)], &mut [false; 3]));
    }

    /// Queue identity checks of `names` on `input` without checking them.
    fn queue_identities(input: &mut Input, names: &[&str]) {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let value = input.t.node(Node::Lam(prop, bound));
        let ty = input.t.node(Node::Pi(prop, prop));
        for name in names {
            let name = input.env.name(name);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
        }
    }

    /// `input`'s queued jobs as a pending batch whose only worker yields `outcome`, or dies when it is `None`.
    fn pend(input: &mut Input, outcome: Option<Outcome>) {
        let jobs = std::sync::Arc::new(std::mem::take(&mut input.jobs));
        let order = std::sync::Arc::new((0..jobs.len()).collect::<Vec<_>>());
        let (env, snapshot) = input.env.snapshot_for_checking();
        input.pending_batch = Some(PendingBatch { snapshot, jobs, env, order, reordered: false, store_budget: STORE_BYTES });
        // The worker needs no terms: its fork's family is gone at once.
        input.t.freeze();
        let (fork, lease) = input.t.fork_leased();
        drop(fork);
        let handle = checkers::run(move || match outcome {
            Some(outcome) => (outcome, true),
            None => panic!("a dead checking worker"),
        }).unwrap();
        input.pending.push(Dispatched { handle, lease });
    }

    /// A batch whose workers all return normally without a failure but leave a job uncovered is not accepted: the
    /// check of the coverage panics, and the input stands failed after it.
    #[test]
    fn a_batch_missing_a_position_leaves_the_input_failed() {
        let mut input = input_with(1);
        queue_identities(&mut input, &["first", "second"]);
        pend(&mut input, Some((Ok(()), Store::default(), false, false, vec![(0, 1)])));
        let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| input.flush()));
        assert!(unwound.is_err());
        assert!(input.flush().is_err());
    }

    /// A dead worker fails its batch as a worker panic.
    #[test]
    fn a_dead_worker_fails_its_batch() {
        let mut input = input_with(1);
        queue_identities(&mut input, &["first", "second"]);
        pend(&mut input, None);
        let error = input.flush().unwrap_err().to_string();
        assert!(error.contains("worker panic"), "{error}");
    }

    /// A panic in the cold re-check is caught and reported: the schedule checks `rc_first` and `rc_a` and fails on
    /// `rc_late`, which uses `rc_a`; the re-check then reaches the earlier probe, which panics on the calling thread.
    #[test]
    fn a_panic_in_the_cold_recheck_is_reported() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let identity = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        let a = input.env.name("rc_a");
        let uses_a = input.t.constant(a, &[]);
        let mut batch = vec![("rc_first", arrow, identity), ("rc_a", arrow, identity), (PANIC_PROBE, arrow, identity), ("rc_late", prop, uses_a)];
        let fillers: Vec<String> = (batch.len()..REORDER_MIN_JOBS).map(|i| format!("rc_ok{i}")).collect();
        batch.extend(fillers.iter().map(|n| (n.as_str(), arrow, identity)));
        for (name, ty, value) in batch {
            let name = input.env.name(name);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
        }
        let error = input.flush().unwrap_err().to_string();
        assert!(error.contains("worker panic"), "{error}");
        assert!(input.flush().is_err());
    }

    /// A worker whose own queue is empty steals from the back of another's until it is empty too, and returns every
    /// position it stole and checked.
    #[test]
    fn a_stealing_worker_returns_the_positions_it_stole() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let value = input.t.node(Node::Lam(prop, bound));
        let ty = input.t.node(Node::Pi(prop, prop));
        for i in 0..10 {
            let name = input.env.name(&format!("stolen{i}"));
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
        }
        input.t.freeze();
        let (env, env_lease) = input.env.snapshot_for_checking();
        let order: Vec<usize> = (0..10).collect();
        let queues = [std::sync::Mutex::new((0, 0)), std::sync::Mutex::new((0, 10))];
        let (base, lease) = input.t.fork_leased();
        let ((r, _, _, panicked, covered), _) = worker_entry(
            base.fork(), &env, Store::default(), &input.jobs, &order, Shared { queues: &queues, worker_id: 0 }, STORE_BYTES,
        );
        drop(env);
        input.env.retire_snapshot(env_lease);
        drop(base);
        input.t.retire(lease);
        assert!(r.is_ok() && !panicked);
        assert_eq!(covered, [(5, 10), (3, 5), (2, 3), (1, 2), (0, 1)]);
    }

    /// The cold re-check after a reordered batch fails checks again only the earlier declarations no worker covered:
    /// the schedule checks `cov_first` and `cov_a`, fails on `cov_late`, which uses `cov_a`, and so never reaches
    /// `cov_wrong`, which the re-check checks once and reports.
    #[test]
    fn the_cold_recheck_skips_what_the_workers_covered() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let identity = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        let a = input.env.name("cov_a");
        let uses_a = input.t.constant(a, &[]);
        let mut batch = vec![("cov_first", arrow, identity), ("cov_a", arrow, identity), ("cov_wrong", prop, identity), ("cov_late", prop, uses_a)];
        let fillers: Vec<String> = (batch.len()..REORDER_MIN_JOBS).map(|i| format!("cov_ok{i}")).collect();
        batch.extend(fillers.iter().map(|n| (n.as_str(), arrow, identity)));
        for (name, ty, value) in batch {
            let name = input.env.name(name);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
        }
        let error = input.flush().unwrap_err().to_string();
        assert!(error.contains("cov_wrong"), "{error}");
        assert_eq!([checks_of("cov_first"), checks_of("cov_a"), checks_of("cov_late"), checks_of("cov_wrong")], [1, 1, 1, 1]);
    }

    /// A reordered batch submitted while the stream goes on (`declare`'s submit at `BATCH` declarations) reports its
    /// earliest failure through the cold re-check, though the parser built terms after the submit: `cov2_wrong`, which
    /// the schedule never reaches.
    #[test]
    fn the_cold_recheck_follows_terms_built_after_the_submit() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let identity = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        let a = input.env.name("cov2_a");
        let uses_a = input.t.constant(a, &[]);
        let mut batch = vec![("cov2_first", arrow, identity), ("cov2_a", arrow, identity), ("cov2_wrong", prop, identity), ("cov2_late", prop, uses_a)];
        let fillers: Vec<String> = (batch.len()..REORDER_MIN_JOBS).map(|i| format!("cov2_ok{i}")).collect();
        batch.extend(fillers.iter().map(|n| (n.as_str(), arrow, identity)));
        for (name, ty, value) in batch {
            let name = input.env.name(name);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
        }
        input.submit(STORE_BYTES).unwrap();
        input.t.node(Node::Pi(arrow, arrow));
        let error = input.flush().unwrap_err().to_string();
        assert!(error.contains("cov2_wrong"), "{error}");
    }

    /// A reordered batch over context generations serves each check a store of its job's generation, in the worker
    /// and in the cold re-check. The worker walks `gens_x`, a theorem whose check records a native authorisation, to
    /// `gens_a_last` in its generation, crosses into the next at `gens_b0` (after `autoParam`) and the one after at
    /// `gens_y` (after `semiOutParam`), each with a fresh store keeping the verdicts, as no engine-known name resolves
    /// differently, and returns that store. The re-check of a later batch, which `settle_batch` hands the last store a
    /// worker returned, checks `gens_d0` (after `optParam`) with it.
    #[test]
    fn a_batch_over_context_generations_serves_each_check_its_generations_store() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        input.read(include_str!("../tests/nat-init-4.35.0.ndjson").as_bytes(), None).unwrap();
        let names = |s: &str| input.env.name_map()[s];
        let (nat, div, eq, refl) = (names("Nat"), names("Nat.div"), names("Eq"), names("Eq.refl"));
        let one = input.t.succ(0);
        let natt = input.t.constant(nat, &[]);
        let [big, halved, two] = [num_bigint::BigUint::from(1u32) << 70usize, num_bigint::BigUint::from(1u32) << 69usize, 2u32.into()]
            .map(|k| input.t.node(Node::Nat(std::sync::Arc::new(k))));
        let divf = input.t.constant(div, &[]);
        let quotient = input.t.apps(divf, &[big, two]);
        let eqf = input.t.constant(eq, &[one]);
        let division = input.t.apps(eqf, &[natt, quotient, halved]);
        let reflf = input.t.constant(refl, &[one]);
        let by_refl = input.t.apps(reflf, &[natt, halved]);
        let theorem = |input: &mut Input, name: &str| {
            let name = input.env.name(name);
            input.declare(Declaration::Theorem { signature: Signature { name, params: vec![], ty: division }, value: by_refl }).unwrap();
        };
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let identity = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        let define = |input: &mut Input, name: &str, ty, value| {
            let name = input.env.name(name);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
            name
        };
        let generation = |input: &Input, name: &str| queued(input, input.env.name_map()[name]).context.generation;
        theorem(&mut input, "gens_x");
        define(&mut input, "gens_a_last", arrow, identity);
        axiom_named(&mut input, "autoParam", prop);
        define(&mut input, "gens_b0", arrow, identity);
        axiom_named(&mut input, "semiOutParam", prop);
        theorem(&mut input, "gens_y");
        for i in input.jobs.len()..REORDER_MIN_JOBS {
            define(&mut input, &format!("gens_c{i}"), arrow, identity);
        }
        let (a, b, c) = (generation(&input, "gens_x"), generation(&input, "gens_b0"), generation(&input, "gens_y"));
        assert!(a < b && b < c && generation(&input, "semiOutParam") == b);
        input.flush().unwrap();
        let (before, kept) = store_of("gens_a_last");
        assert!(before == Some(a) && kept > 0, "{before:?} {kept}");
        assert_eq!(store_of("gens_b0"), (Some(a), kept));
        assert_eq!(store_of("gens_y").0, Some(b));
        let returned = input.stores.last().unwrap();
        assert!(returned.generation() == Some(c) && returned.authorizations() > 0);
        // A later batch, failing at `gens_late`, whose re-check gets that store.
        axiom_named(&mut input, "optParam", prop);
        let d0 = define(&mut input, "gens_d0", arrow, identity);
        let uses_d0 = input.t.constant(d0, &[]);
        define(&mut input, "gens_late", prop, uses_d0);
        let d = generation(&input, "gens_d0");
        assert!(d > c);
        input.t.freeze();
        let jobs = std::mem::take(&mut input.jobs);
        let (env, snapshot) = input.env.snapshot_for_checking();
        let batch = PendingBatch {
            snapshot,
            order: std::sync::Arc::new((0..jobs.len()).collect()),
            jobs: std::sync::Arc::new(jobs),
            env,
            reordered: true,
            store_budget: STORE_BYTES,
        };
        let seen = vec![false; batch.jobs.len()];
        let error = input.recheck(&batch, &seen, batch.jobs.len()).unwrap().to_string();
        assert!(error.contains("gens_late"), "{error}");
        input.release_batch(batch);
        assert_eq!(store_of("gens_d0").0, Some(c));
        assert!(store_of("gens_d0").1 > 0);
    }

    /// Declarations `fd_{tag}{i}` for `i < count`, each `Prop → Prop`.
    fn declare_identities(input: &mut Input, tag: &str, count: usize) {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let identity = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        for i in 0..count {
            let name = input.env.name(&format!("fd_{tag}{i}"));
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty: arrow }, value: identity, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
        }
    }

    /// A batch whose first or second checking thread cannot start fails with that error and leaves nothing pending:
    /// a rollback to the checkpoint before it succeeds, and so does a checkpoint after the rollback.
    #[test]
    fn a_failed_dispatch_leaves_the_input_to_roll_back() {
        for starts in [0, 1] {
            let mut input = input_with(2);
            let checkpoint = input.checkpoint().unwrap();
            declare_identities(&mut input, &format!("rb{starts}_"), 8);
            checkers::tests::plan_starts(starts);
            let error = input.flush().unwrap_err().to_string();
            checkers::tests::end_plan();
            assert!(error.contains("refused by the test"), "{error}");
            assert!(input.pending.is_empty() && input.pending_batch.is_none());
            input.rollback(checkpoint).unwrap();
            input.checkpoint().unwrap();
        }
    }

    /// An input whose batch could not be dispatched drops without settling anything.
    #[test]
    fn a_failed_dispatch_leaves_the_input_to_drop() {
        for starts in [0, 1] {
            let mut input = input_with(2);
            declare_identities(&mut input, &format!("dr{starts}_"), 8);
            checkers::tests::plan_starts(starts);
            assert!(input.flush().is_err());
            checkers::tests::end_plan();
            drop(input);
        }
    }

    /// The large-release flag of the workers a failed dispatch joined is delivered once, at the spawn error's return,
    /// as a settled batch's is once after its `finish`.
    #[test]
    fn the_large_release_flag_is_delivered_once() {
        let mut input = input_with(2);
        declare_identities(&mut input, "lr_", 8);
        checkers::tests::plan_starts(1);
        assert!(input.submit(1).is_err());
        checkers::tests::end_plan();
        assert!(input.take_large_checking_release());
        assert!(!input.take_large_checking_release());
        let mut settled = input_with(2);
        declare_identities(&mut settled, "ls_", 8);
        settled.submit(1).unwrap();
        settled.finish().unwrap();
        assert!(settled.take_large_checking_release());
        assert!(!settled.take_large_checking_release());
    }

    /// Every non-test call of an issue or release of a family, or of the exclusive borrow, is in the reviewed owners
    /// (the proposal's table of issuers and redeemers): a new caller fails this test until the table is reviewed.
    #[test]
    fn lease_operations_are_called_only_from_the_reviewed_owners() {
        const OPS: [&str; 9] = ["fork_leased", "retire", "retire_snapshot", "snapshot_for_checking", "save_decls",
            "restore_decls", "discard_decls", "shared_base", "arc_exclusive_mut"];
        const REVIEWED: [(&str, &str, &str, usize); 31] = [
            ("env.rs", "begin_transaction", "arc_exclusive_mut", 2), ("env.rs", "commit_transaction", "arc_exclusive_mut", 2),
            ("env.rs", "replace_view_declaration", "arc_exclusive_mut", 1), ("env.rs", "retire_snapshot", "retire", 2),
            ("env.rs", "rollback_transaction", "arc_exclusive_mut", 2), ("env.rs", "snapshot_for_checking", "fork_leased", 2),
            ("parse.rs", "dispatch", "fork_leased", 1), ("parse.rs", "dispatch", "retire", 1),
            ("parse.rs", "join_abandoned", "retire", 1), ("parse.rs", "recheck", "fork_leased", 1),
            ("parse.rs", "recheck", "retire", 1), ("parse.rs", "release_batch", "retire_snapshot", 1),
            ("parse.rs", "settle_batch", "retire", 1), ("parse.rs", "submit_jobs", "snapshot_for_checking", 1),
            ("parse.rs", "with_saved_decls", "discard_decls", 1), ("parse.rs", "with_saved_decls", "restore_decls", 1),
            ("parse.rs", "with_saved_decls", "save_decls", 1), ("scope_backend.rs", "fork_leased", "fork_leased", 5),
            ("scope_backend.rs", "retire", "retire", 5), ("term.rs", "fork_leased", "fork_leased", 4),
            ("term.rs", "frozen", "shared_base", 2), ("term.rs", "retire", "retire", 4),
            ("verified_arena.rs", "drain_from", "arc_exclusive_mut", 1), ("verified_arena.rs", "freeze", "arc_exclusive_mut", 1),
            ("verified_arena.rs", "reserve", "arc_exclusive_mut", 1), ("verified_arena.rs", "truncate", "arc_exclusive_mut", 1),
            // `snapshot::freeze` seals an unleased, unforked owner's base before sharing it: the sequence is unchanged.
            ("verified_arena.rs", "seal_shared", "arc_exclusive_mut", 1),
            ("verified_interner.rs", "freeze", "arc_exclusive_mut", 1), ("verified_interner.rs", "insert", "arc_exclusive_mut", 1),
            ("verified_interner.rs", "remove", "arc_exclusive_mut", 1), ("verified_interner.rs", "remove_exact", "arc_exclusive_mut", 1),
        ];
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let mut found = std::collections::BTreeMap::<(String, String, &str), usize>::new();
        let mut dirs = vec![root.clone()];
        while let Some(dir) = dirs.pop() {
            for entry in std::fs::read_dir(&dir).unwrap() {
                let path = entry.unwrap().path();
                let name = path.file_name().unwrap().to_string_lossy().to_string();
                if path.is_dir() {
                    dirs.push(path);
                    continue;
                }
                if !name.ends_with(".rs") || name.ends_with("tests.rs") {
                    continue;
                }
                let text = std::fs::read_to_string(&path).unwrap();
                // The non-test part: up to the first `#[cfg(test)]` item that is a module.
                let mut cut = text.len();
                for (at, _) in text.match_indices("#[cfg(test)]") {
                    let next = text[at + 12..].trim_start();
                    if next.starts_with("mod ") || next.starts_with("pub(super) mod ") || next.starts_with("pub(crate) mod ") {
                        cut = at;
                        break;
                    }
                }
                let file = path.strip_prefix(&root).unwrap().to_string_lossy().to_string();
                let mut function = String::new();
                for line in text[..cut].lines() {
                    if let Some(at) = line.find("fn ") {
                        let head = line[..at].trim();
                        if head.is_empty() || head.starts_with("pub") || head == "const" {
                            function = line[at + 3..].chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
                        }
                    }
                    for op in OPS {
                        for (at, _) in line.match_indices(&format!("{op}(")) {
                            let before = line[..at].chars().last();
                            if before.is_some_and(|c| c.is_alphanumeric() || c == '_') || line[..at].ends_with("fn ") {
                                continue;
                            }
                            *found.entry((file.clone(), function.clone(), op)).or_default() += 1;
                        }
                    }
                }
            }
        }
        let reviewed: std::collections::BTreeMap<_, _> =
            REVIEWED.iter().map(|&(f, g, op, n)| ((f.to_string(), g.to_string(), op), n)).collect();
        assert_eq!(found, reviewed);
    }

    /// A worker that dies fails its batch, and the input rolls back to the checkpoint before it with no lease left
    /// outstanding: a checkpoint after the rollback opens.
    #[test]
    fn a_dead_worker_leaves_the_input_to_roll_back() {
        let mut input = input_with(1);
        let checkpoint = input.checkpoint().unwrap();
        queue_identities(&mut input, &["dw_first", "dw_second"]);
        pend(&mut input, None);
        let error = input.flush().unwrap_err().to_string();
        assert!(error.contains("worker panic"), "{error}");
        input.rollback(checkpoint).unwrap();
        input.checkpoint().unwrap();
    }

    /// The declarations saved for a nested generation, with a batch pending, come back on `Ok` under their own label,
    /// and stay as the generation left them on `Err`; the batch then settles and a checkpoint opens.
    #[test]
    fn saved_declarations_return_on_ok_with_a_batch_pending() {
        let mut input = input_with(1);
        declare_identities(&mut input, "sv_", 4);
        input.submit(STORE_BYTES).unwrap();
        assert!(input.pending_batch.is_some());
        let label = input.env.decls_label();
        let first = input.env.name_map()["fd_sv_0"];
        let template = (**input.env.decls().get(&first).unwrap()).clone();
        let extra = input.env.name("sv_extra");
        let generated = Decl { name: extra, ..template };
        let with = generated.clone();
        input.with_saved_decls(|input| {
            input.env.decls_mut().insert(extra, std::sync::Arc::new(with));
            Ok(())
        }).unwrap();
        assert_eq!(input.env.decls_label(), label);
        assert!(input.env.decls().get(&extra).is_none());
        let refused: Result<()> = input.with_saved_decls(|input| {
            input.env.decls_mut().insert(extra, std::sync::Arc::new(generated));
            Err("refused".into())
        });
        assert!(refused.is_err());
        assert!(input.env.decls().get(&extra).is_some());
        input.flush().unwrap();
        input.checkpoint().unwrap();
    }

    /// An input dropped with its batch pending while its terms are a stand-in (an unwind between a take of the terms
    /// and their return leaves one) joins its workers and retires nothing.
    #[test]
    fn an_input_with_a_stand_in_for_its_terms_drops_quietly() {
        let mut input = input_with(1);
        declare_identities(&mut input, "si_", 4);
        input.submit(STORE_BYTES).unwrap();
        let terms = std::mem::take(&mut input.t);
        drop(input);
        drop(terms);
    }

    /// The incremental path with real overlap, for measurement: the export at `LEAP_BENCH_EXPORT` read record by record
    /// through the same per-line functions as `read`, without deferring submission, so a batch is dispatched at every
    /// `BATCH` declarations while the parser goes on interning; `KERNEL_THREADS` workers. With the `diagnostic` feature
    /// it reports two totals over all interners, sampled at each eligible insert into a leased one: those made while a
    /// worker still held the base and those made after it had let go; and the total of tail entries freezes merged.
    #[test]
    #[ignore]
    fn bench_incremental_overlap() {
        let path = std::env::var("LEAP_BENCH_EXPORT").expect("LEAP_BENCH_EXPORT names an export");
        let threads = std::env::var("KERNEL_THREADS").ok().and_then(|t| t.parse().ok()).unwrap_or(4);
        let mut input = input_with(threads);
        let file = std::fs::File::open(path).unwrap();
        let mut doc = crate::json::Document::default();
        input.recording_deps = true;
        crate::ingest::lines(std::io::BufReader::with_capacity(1 << 22, file), |line_no, rest| {
            if line_no > 1 {
                if let Some(len) = input.fast_line(rest) {
                    return Ok(len);
                }
                if input.clique.is_none() {
                    if let Some((d, value, theorem, len)) = input.fast_declaration(rest) {
                        return input.declaration(d, Some(value), theorem).map(|()| len);
                    }
                }
            }
            let len = memchr::memchr(b'\n', rest).unwrap_or(rest.len());
            input.general_line(&mut doc, line_no == 1, &rest[..len]).map(|()| len)
        })
        .unwrap();
        input.flush().unwrap();
        eprintln!("checked {} declarations", input.count);
        #[cfg(feature = "diagnostic")]
        {
            let (held, released, merged) = crate::diagnostic::lease_counts();
            eprintln!("leased inserts to the tail: {held} while held, {released} after release; merged entries {merged}");
        }
    }

    /// A caught panic and a dead worker are failures that stand for a panic, an ordinary diagnostic is not, whatever
    /// its text.
    #[test]
    fn worker_outcomes_carry_whether_they_stand_for_a_panic() {
        let failure = |message: &str, panicked| Some((Err((3, message.into())), Store::default(), false, panicked, Vec::new()));
        let (failure_of, _, _, panicked, _) = settle_worker_outcome(failure("worker panic", false));
        assert!(failure_of.is_some_and(|(at, _)| at == 3) && !panicked);
        let (failure_of, _, _, panicked, _) = settle_worker_outcome(failure("worker panic", true));
        assert!(failure_of.is_some_and(|(at, _)| at == 3) && panicked);
        let (failure_of, store, _, panicked, _) = settle_worker_outcome(None);
        assert!(failure_of.is_some_and(|(at, _)| at == 0) && panicked && store.is_none());
    }

    /// A panic is reported, and suppresses the retry, also when another worker's ordinary error has the smaller index:
    /// one worker panics on `panic`, at the end of its range, which starts after `wrong`; the other fails first on
    /// `wrong`, so `panic`, earlier than `wrong` but not checked, would be checked again on the calling thread.
    #[test]
    fn a_panic_suppresses_the_retry_of_another_workers_failure() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(2);
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let identity = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        let mut declare = |input: &mut Input, name: &str, ty, value| {
            let name = input.env.name(name);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
            input.t.constant(name, &[])
        };
        // The schedule: `first`, `a` and the chain below `a`, then `panic` closing the first worker's half, then `wrong`
        // opening the second's, then the fillers.
        let half = REORDER_MIN_JOBS / 2;
        declare(&mut input, "first", arrow, identity);
        let mut link = declare(&mut input, "a", arrow, identity);
        declare(&mut input, PANIC_PROBE, arrow, identity);
        declare(&mut input, "wrong", prop, identity);
        for i in 0..half - 3 {
            link = declare(&mut input, &format!("chain{i}"), arrow, link);
        }
        let mut i = 0;
        while input.jobs.len() < REORDER_MIN_JOBS {
            declare(&mut input, &format!("ok{i}"), arrow, identity);
            i += 1;
        }
        let error = input.flush().unwrap_err().to_string();
        assert!(error.contains("worker panic"), "{error}");
    }

    #[test]
    fn released_checking_memory_leaves_declarations_and_later_checks_working() {
        use crate::declaration::{Declaration, Signature};
        use crate::env::Hints;
        let mut input = input_with(2);
        let prop = input.t.node(Node::Sort(0));
        let ty = input.t.node(Node::Pi(prop, prop));
        let bound = input.t.node(Node::Bound(0));
        let value = input.t.node(Node::Lam(prop, bound));
        let first = input.env.name("first");
        input.declare(Declaration::Definition {
            signature: Signature { name: first, params: vec![], ty }, value,
            hints: Hints::Abbrev, safety: crate::declaration::Safety::Safe,
        }).unwrap();
        assert!(input.release_checking_memory().is_err());
        input.flush().unwrap();
        assert!(!input.stores.is_empty());
        let before: usize = input.stores.iter().map(Store::size).sum();
        input.release_checking_memory().unwrap();
        let after: usize = input.stores.iter().map(Store::size).sum();
        assert!(after < before && input.stores.iter().all(|s| s.size() == Store::default().size()), "{before} {after}");
        let second = input.env.name("second");
        let uses = input.t.constant(first, &[]);
        input.declare(Declaration::Definition {
            signature: Signature { name: second, params: vec![], ty }, value: uses,
            hints: Hints::Abbrev, safety: crate::declaration::Safety::Safe,
        }).unwrap();
        input.flush().unwrap();
        assert!(input.env.decls().contains_key(&first) && input.env.decls().contains_key(&second));
    }

    #[test]
    fn large_checking_release_is_taken_once_even_on_error() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;

        for accepted in [true, false] {
            let mut input = input_with(1);
            let prop = input.t.node(Node::Sort(0));
            let bound = input.t.node(Node::Bound(0));
            let value = input.t.node(Node::Lam(prop, bound));
            let ty = if accepted { input.t.node(Node::Pi(prop, prop)) } else { prop };
            let name = input.env.name("f");
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value,
                hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
            // A budget the size of an empty store exercises a real release with a small declaration.
            input.submit(Store::default().size()).unwrap();
            assert!(!input.take_large_checking_release());
            assert_eq!(input.flush().is_ok(), accepted);
            assert!(input.take_large_checking_release());
            assert!(!input.take_large_checking_release());
        }
    }

    #[test]
    fn pooled_worker_store_survives_two_flushes_with_reused_scratch_ids() {
        use crate::declaration::{Declaration, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let one = input.t.succ(0);
        let sort = input.t.node(Node::Sort(one));
        let bound = input.t.node(Node::Bound(0));
        let body = input.t.node(Node::Let(prop, bound, bound));
        let value = input.t.node(Node::Lam(prop, body));
        let ty = input.t.node(Node::Pi(prop, prop));
        let name = input.env.name("first");
        input.declare(Declaration::Definition {
            signature: Signature { name, params: vec![], ty }, value,
            hints: Hints::Abbrev, safety: crate::declaration::Safety::Safe,
        }).unwrap();
        input.flush().unwrap();
        assert_eq!(input.stores.len(), 1);
        let frozen_len = input.t.nodes.len();
        let (fork, lease) = input.t.fork_leased();
        let frozen = fork.frozen();
        let store = input.stores.pop().unwrap();
        let mut worker = crate::nbe::Engine::new(
            fork, Some(frozen.nodes()), Some(frozen.meta()),
            &input.env, &crate::synthetic::Context::LIVE, store, vec![], false, false,
        );
        // Diagnostic read-back creates scratch terms without caching their ids.
        let evaluated = worker.eval_term(value).unwrap();
        let scratch = worker.read_back(evaluated).unwrap();
        assert_eq!(scratch as usize, frozen_len);
        assert!(matches!(worker.t.nodes[scratch as usize], Node::Lam(d, b)
            if d == prop && b == bound));
        let (_, store) = worker.into_parts();
        input.stores.push(store);
        drop(frozen);
        input.t.retire(lease);

        let value = input.t.node(Node::Lam(sort, bound));
        assert_eq!(value, scratch);
        let ty = input.t.node(Node::Pi(sort, sort));
        let name = input.env.name("second");
        input.declare(Declaration::Definition {
            signature: Signature { name, params: vec![], ty }, value,
            hints: Hints::Abbrev, safety: crate::declaration::Safety::Safe,
        }).unwrap();
        input.flush().unwrap();
        assert_eq!(input.stores.len(), 1);
        assert!(input.env.get(name).is_ok());
    }

    /// A row a record wrote that names a term its rewind discards fails the check after the rewind.
    #[test]
    #[should_panic(expected = "the row of A holds a term or level its record's rewind discards")]
    fn a_written_row_naming_a_discarded_term_fails_the_kept_handle_check() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let (nodes, _) = input.t.checkpoint();
        let five = (0..5).fold(0, |l, _| input.t.succ(l));
        let ty = input.t.node(Node::Sort(five));
        let a = input.env.name("A");
        input.env.insert(Decl { name: a, params: vec![], ty, kind: Kind::Axiom, unsafe_: false, partial: false, identity: None }).unwrap();
        input.check_kept_handles(&[a], nodes);
    }

    #[test]
    fn export_indices_match_an_exact_map_under_sparse_and_dense_updates() {
        let mut table = IndexMap::default();
        let mut reference = FxHashMap::default();
        let mut keys = (0..300).map(Index::Small).collect::<Vec<_>>();
        keys.push(Index::Small(u64::MAX));
        keys.push(Index::Big(Box::new(BigUint::from(1u32) << 100usize)));
        let mut state = 0x9e3779b97f4a7c15u64;
        for step in 0..3000 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let key = keys[if step < 300 {
                step
            } else {
                state as usize % keys.len()
            }]
            .clone();
            let value = if step % 7 == 0 {
                u32::MAX
            } else {
                state as u32
            };
            reference.insert(key.clone(), value);
            table.insert(key, value);
            for key in &keys {
                assert_eq!(table.get(key), reference.get(key));
                assert_eq!(table.contains_key(key), reference.contains_key(key));
            }
        }
    }

    #[test]
    fn fast_lines_commit_what_the_general_reader_commits() {
        let lines = [
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"Linear é"}}"#,
            r#"{"in":3,"num":{"i":9999999999999999999,"pre":2}}"#,
            r#"{"il":1,"param":1}"#,
            r#"{"ie":0,"sort":1}"#,
            r#"{"bvar":0,"ie":1}"#,
            r#"{"const":{"name":1,"us":[]},"ie":2}"#,
            r#"{"const":{"name":2,"us":[1,0,1]},"ie":3}"#,
            r#"{"app":{"arg":1,"fn":3},"ie":4}"#,
            r#"{"forallE":{"binderInfo":"instImplicit","body":4,"name":3,"type":0},"ie":5}"#,
            r#"{"ie":6,"lam":{"binderInfo":"default","body":1,"name":2,"type":5}}"#,
            r#"{"ie":7,"lam":{"binderInfo":"strictImplicit","body":6,"name":1,"type":2}}"#,
            r#"{"app":{"arg":7,"fn":6},"ie":8}"#,
        ];
        let (mut fast, mut general) = (input_with(1), input_with(1));
        let mut doc = crate::json::Document::default();
        let mut fast_lines = 0;
        for line in lines {
            match fast.fast_line(line.as_bytes()) {
                Some(len) => {
                    assert_eq!(len, line.len());
                    fast_lines += 1;
                }
                None => fast
                    .commit(crate::ingest::decode(&mut doc, line).unwrap())
                    .unwrap(),
            }
            general
                .commit(crate::ingest::decode(&mut doc, line).unwrap())
                .unwrap();
        }
        assert_eq!(fast_lines, lines.len() - 3);
        let (f, g) = (&mut fast.t, &mut general.t);
        let n = g.nodes.len();
        assert_eq!(f.nodes.len(), n);
        for e in 0..n {
            assert_eq!(f.nodes[e], g.nodes[e]);
            assert_eq!(f.meta[e], g.meta[e]);
        }
        assert_eq!(fast.exprs.dense, general.exprs.dense);
        assert_eq!(fast.names.dense, general.names.dense);
        let names = |i: &Input| {
            (0..i.env.names().len())
                .map(|k| i.env.names()[k].clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(names(&fast), names(&general));
        for other in [
            r#"{"app":{"arg":1, "fn":3},"ie":9}"#,
            r#"{"app":{"arg":1,"fn":3},"ie":10}"#,
            r#"{"app":{"arg":1,"fn":3},"ie":8}"#,
            r#"{"app":{"arg":01,"fn":3},"ie":9}"#,
            r#"{"app":{"arg":99,"fn":3},"ie":9}"#,
            r#"{"in":4,"str":{"pre":1,"str":"a\"b"}}"#,
            r#"{"forallE":{"binderInfo":"other","body":4,"name":3,"type":0},"ie":9}"#,
        ] {
            assert!(fast.fast_line(other.as_bytes()).is_none(), "{other}");
        }
        assert_eq!(fast.t.nodes.len(), n);
    }

    #[test]
    fn fast_declarations_commit_what_the_general_reader_commits() {
        let setup = [
            r#"{"in":1,"str":{"pre":0,"str":"A"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"B"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"C"}}"#,
            r#"{"il":1,"param":3}"#,
            r#"{"ie":0,"sort":1}"#,
            r#"{"forallE":{"binderInfo":"default","body":0,"name":3,"type":0},"ie":1}"#,
            r#"{"ie":2,"lam":{"binderInfo":"default","body":0,"name":3,"type":0}}"#,
        ];
        let declarations = [
            r#"{"def":{"all":[1],"hints":{"regular":7},"levelParams":[3],"name":1,"safety":"safe","type":1,"value":2}}"#,
            r#"{"def":{"all":[2],"hints":"abbrev","levelParams":[3],"name":2,"safety":"safe","type":1,"value":2}}"#,
            r#"{"thm":{"all":[4],"levelParams":[3],"name":4,"type":1,"value":2}}"#,
        ];
        let (mut fast, mut general) = (input_with(1), input_with(1));
        let mut doc = crate::json::Document::default();
        for line in setup {
            for input in [&mut fast, &mut general] {
                input
                    .commit(crate::ingest::decode(&mut doc, line).unwrap())
                    .unwrap();
            }
        }
        for line in declarations {
            let (d, value, theorem, len) = fast.fast_declaration(line.as_bytes()).unwrap();
            assert_eq!(len, line.len());
            fast.declaration(d, Some(value), theorem).unwrap();
            general
                .commit(crate::ingest::decode(&mut doc, line).unwrap())
                .unwrap();
        }
        assert_eq!(general.env.decls().len(), declarations.len());
        for (n, d) in general.env.decls().iter() {
            assert_eq!(format!("{:?}", fast.env.decls()[n]), format!("{d:?}"));
        }
        for other in [
            r#"{"def":{"all":[1],"hints":{"regular":7},"levelParams":[3],"name":1,"safety":"partial","type":1,"value":2}}"#,
            r#"{"def":{"all":[1],"hints":"other","levelParams":[3],"name":1,"safety":"safe","type":1,"value":2}}"#,
            r#"{"thm":{"all":[4],"levelParams":[3,3],"name":4,"type":1,"value":2}}"#,
            r#"{"thm":{"all":[9],"levelParams":[3],"name":4,"type":1,"value":2}}"#,
            r#"{"thm":{"all":[4],"levelParams":[3],"name":4,"type":1,"value":2},"x":0}"#,
            r#"{"thm":{"all":[4],"isUnsafe":false,"levelParams":[3],"name":4,"type":1,"value":2}}"#,
        ] {
            assert!(fast.fast_declaration(other.as_bytes()).is_none(), "{other}");
        }
    }

    #[test]
    fn json_records_preserve_all_written_keys() {
        let metadata = "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n";
        let bad = [
            include_str!("../verification/driver-cases/duplicate-record.ndjson").to_owned(),
            include_str!("../verification/driver-cases/duplicate-escaped-record.ndjson").to_owned(),
            "{\"meta\":{\"format\":{\"version\":\"3.1.bad\",\"version\":\"3.1.0\"}}}\n".to_owned(),
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"},\"😀\":0,\"\\ud83d\\ude00\":1}}\n"
                .to_owned(),
            format!(
                "{metadata}{{\"in\":{{\"$serde_json::private::Number\":\"1\"}},\"str\":{{\"pre\":0,\"str\":\"A\"}}}}\n"
            ),
            format!(
                "{metadata}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"A\"}}}}\n{{\"il\":1,\"succ\":0}}\n{{\"ie\":0,\"sort\":1}}\n{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":{{\"$serde_json::private::Number\":\"1\"}},\"type\":0}}}}\n"
            ),
        ];
        for source in bad {
            assert!(input_with(16).read(source.as_bytes(), None).is_err());
        }
        for source in [
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"},\"left\":{\"shared\":0},\"right\":{\"shared\":1}}}\n".to_owned(),
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"},\"text\":\"{\\\"x\\\":1,\\\"x\\\":2}\"}}\n".to_owned(),
            format!("{metadata}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"$serde_json::private::Number\"}}}}\n"),
        ] {assert!(input_with(16).read(source.as_bytes(), None).is_ok());}
    }

    #[test]
    fn records_with_members_outside_the_format_are_malformed() {
        let prefix = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n",
            "{\"il\":1,\"succ\":0}\n",
            "{\"ie\":0,\"sort\":1}\n",
        );
        for (valid, extended) in [
            (
                r#"{"forallE":{"binderInfo":"default","body":0,"name":1,"type":0},"ie":1}"#,
                r#"{"forallE":{"binderInfo":"default","body":0,"name":1,"type":0,"pw":"never"},"ie":1}"#,
            ),
            (
                r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#,
                r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0,"value":0}}"#,
            ),
        ] {
            let read =
                |line: &str| input_with(1).read(format!("{prefix}{line}\n").as_bytes(), None);
            assert!(read(valid).is_ok(), "{valid}");
            assert!(read(extended).is_err(), "{extended}");
        }
    }

    #[test]
    fn let_annotations_are_checked_even_when_unused() {
        for (source, valid) in [
            (
                include_str!("../verification/typing-cases/bad-let-annotation.ndjson"),
                false,
            ),
            (
                include_str!("../verification/typing-cases/good-let-annotation.ndjson"),
                true,
            ),
        ] {
            for threads in [1, 16] {
                assert_eq!(
                    input_with(threads).read(source.as_bytes(), None).is_ok(),
                    valid
                );
            }
        }
    }

    #[test]
    fn counterexamples_have_no_accepted_set_theoretic_model() {
        for threads in [1, 2, 16, 256] {
            for source in [
                include_str!("../verification/counterexamples/arithmetic-false.ndjson"),
                include_str!("../verification/counterexamples/universe-membership.ndjson"),
                include_str!("../verification/counterexamples/nat-false.ndjson"),
                include_str!("../verification/counterexamples/false-constructor.ndjson"),
                include_str!("../verification/counterexamples/string-false.ndjson"),
                include_str!("../verification/counterexamples/string-wrong-constructor.ndjson"),
            ] {
                assert!(input_with(threads).read(source.as_bytes(), None).is_err());
            }
        }
    }

    #[test]
    fn string_literals_require_the_support_of_their_character_codes() {
        let source = include_str!(
            "../verification/counterexamples/string-literal-missing-nat-support.ndjson"
        );
        for threads in [1, 2, 4] {
            let error = input_with(threads)
                .read(source.as_bytes(), None)
                .unwrap_err();
            assert!(
                error.to_string().contains("missing literal support: Nat"),
                "{error}"
            );
        }
    }

    #[test]
    fn excluded_axioms_are_still_accepted() {
        for source in [
            include_str!("../verification/counterexamples/sorry-axiom.ndjson"),
            include_str!("../verification/counterexamples/excluded-axiom-use.ndjson"),
        ] {
            for threads in [1, 2, 16] {
                input_with(threads).read(source.as_bytes(), None).unwrap();
            }
        }
    }

    /// A safe definition `k : Type := (fun (_ : Prop) => Bool) ax` over an unapproved axiom `ax`, then a block
    /// that ignores `k`, one with a field of type `k`, and one whose constructor typechecks only by unfolding `k`.
    /// The control replaces `Bool` by `False` in `k`'s body, so the last block's constructor is ill-typed.
    #[test]
    fn excluded_definition_dependents_are_accepted() {
        for source in [
            include_str!("../verification/counterexamples/excluded-definition-plain-block.ndjson"),
            include_str!("../verification/counterexamples/excluded-definition-block-field.ndjson"),
            include_str!("../verification/counterexamples/excluded-definition-block-index.ndjson"),
        ] {
            for threads in [1, 2, 16] {
                input_with(threads).read(source.as_bytes(), None).unwrap();
            }
        }
        let control =
            include_str!("../verification/counterexamples/excluded-definition-control.ndjson");
        for threads in [1, 2, 16] {
            let error = input_with(threads)
                .read(control.as_bytes(), None)
                .unwrap_err();
            assert!(
                error.to_string().contains("application type mismatch"),
                "{error}"
            );
        }
    }

    #[test]
    fn custom_nat_definition_uses_its_supplied_computation_rules() {
        let source = include_str!("../verification/counterexamples/arithmetic-ordinary.ndjson");
        for threads in [1, 2, 16] {
            input_with(threads).read(source.as_bytes(), None).unwrap();
        }
    }
    #[test]
    fn literal_constructor_typing_accepts_valid_custom_string_definitions() {
        let source = include_str!("../verification/counterexamples/string-ordinary.ndjson");
        for threads in [1, 2, 16] {
            input_with(threads).read(source.as_bytes(), None).unwrap();
        }
    }
    #[test]
    fn proposition_valued_string_package_rejects_literals_and_does_not_expand() {
        let source = include_str!("../verification/counterexamples/string-ordinary.ndjson");
        let mut package = String::new();
        let mut literals = String::new();
        let mut doc = crate::json::Document::default();
        for line in source.lines() {
            let record = doc.parse(line).unwrap();
            if let Some(def) = record.get("def") {
                let name = def.field("name").unwrap().as_u64().unwrap();
                if name == 1_000_000_000_004 {
                    package.push_str(r#"{"ie":1000000000100,"sort":0}
{"axiom":{"name":1000000000004,"levelParams":[],"type":1000000000100,"isUnsafe":false}}
"#);
                    continue;
                }
                if name == 1_000_000_000_017 {
                    package.push_str(r#"{"axiom":{"name":1000000000017,"levelParams":[],"type":1000000000014,"isUnsafe":false}}
"#);
                    continue;
                }
                if [1_000_000_000_019, 1_000_000_000_021, 1_000_000_000_023].contains(&name) {
                    literals.push_str(line);
                    literals.push('\n');
                    continue;
                }
            }
            package.push_str(line);
            package.push('\n');
        }
        for threads in [1, 2, 4] {
            let error = input_with(threads)
                .read(format!("{package}{literals}").as_bytes(), None)
                .unwrap_err();
            assert!(
                error.to_string().contains("string literal requires the canonical String package"),
                "{error}"
            );
            let mut input = input_with(threads);
            input.read(package.as_bytes(), None).unwrap();
            let char_ = input.t.constant(input.env.name("Char"), &[]);
            let nil = input.t.constant(input.env.name("List.nil"), &[0]);
            let list = input.t.app(nil, char_);
            let of_list = input.t.constant(input.env.name("String.ofList"), &[]);
            let expansion = input.t.app(of_list, list);
            let literal = input.node(Node::Str(std::sync::Arc::new(String::new())));
            let string = input.t.constant(input.env.name("String"), &[]);
            let prop = input.node(Node::Sort(0));
            let closed = input.node(Node::Let(string, literal, prop));
            // Opening the binder or reducing the unused let would discard the literal.
            for error in [
                input.whnf_under(vec![], closed, 1).unwrap_err(),
                input.infer_under(vec![], literal, 0).unwrap_err(),
                input.is_def_eq_under(vec![], closed, prop, 0).unwrap_err(),
                input.is_def_eq_under(vec![], prop, closed, 0).unwrap_err(),
            ] {
                assert!(error.to_string().contains("string literal requires the canonical String package"), "{error}");
            }
            assert_eq!(input.whnf_under(vec![], prop, 0).unwrap(), prop);
            let mut checker = crate::check::Checker::new(
                std::mem::take(&mut input.t), &input.env, &crate::synthetic::Context::LIVE, Store::default(), vec![],
            );
            let error = checker.defeq(literal, expansion).unwrap_err();
            assert_eq!(error.to_string(), "string literal requires the canonical String package");
        }
    }

    #[test]
    fn string_literals_do_not_reduce_through_parameterized_list_constructors() {
        let source = include_str!("../verification/counterexamples/string-ordinary.ndjson");
        let string_decl = source.lines().find(|l| l.starts_with(r#"{"def":{"name":1000000000004,"#)).unwrap();
        let mut generated = source.replace(&format!("{string_decl}\n"), "");
        let list_type = r#"{"ie":1000000000013,"app":{"fn":1000000000012,"arg":1000000000006}}"#;
        let string_decl = string_decl.replace(r#""value":1000000000003"#, r#""value":1000000000013"#);
        generated = generated.replace(list_type, &format!("{list_type}\n{string_decl}"));
        // String.ofList data := List.cons Char (Char.ofNat Nat.zero) data, a constructor-headed spine.
        let of_list_body = r#"{"ie":1000000000210,"const":{"name":60,"us":[0]}}
{"ie":1000000000211,"const":{"name":1000000000011,"us":[]}}
{"ie":1000000000212,"app":{"fn":1000000000211,"arg":1000000000015}}
{"ie":1000000000213,"app":{"fn":1000000000210,"arg":1000000000006}}
{"ie":1000000000214,"app":{"fn":1000000000213,"arg":1000000000212}}
{"ie":1000000000215,"app":{"fn":1000000000214,"arg":1000000000009}}
"#;
        generated = generated.replace(r#"{"ie":1000000000016,"#, &format!(r#"{of_list_body}{{"ie":1000000000016,"#));
        generated = generated.replace(r#""body":1000000000015"#, r#""body":1000000000215"#);
        // The support signatures are exact; the recursor must remain stuck on the literal.
        generated.push_str(r#"{"ie":1000000000200,"const":{"name":63,"us":[2,0]}}
{"ie":1000000000201,"lam":{"name":0,"type":1000000000013,"body":336,"binderInfo":"default"}}
{"ie":1000000000202,"lam":{"name":0,"type":336,"body":1000000000015,"binderInfo":"default"}}
{"ie":1000000000203,"lam":{"name":0,"type":1000000000013,"body":1000000000202,"binderInfo":"default"}}
{"ie":1000000000204,"lam":{"name":0,"type":1000000000006,"body":1000000000203,"binderInfo":"default"}}
{"ie":1000000000205,"app":{"fn":1000000000200,"arg":1000000000006}}
{"ie":1000000000206,"app":{"fn":1000000000205,"arg":1000000000201}}
{"ie":1000000000207,"app":{"fn":1000000000206,"arg":1000000000015}}
{"ie":1000000000208,"app":{"fn":1000000000207,"arg":1000000000204}}
{"ie":1000000000209,"app":{"fn":1000000000208,"arg":1000000000020}}
{"in":1000000000300,"str":{"pre":0,"str":"Family"}}
{"ie":1000000000301,"forallE":{"name":0,"type":336,"body":138,"binderInfo":"default"}}
{"axiom":{"name":1000000000300,"levelParams":[],"type":1000000000301,"isUnsafe":false}}
{"ie":1000000000302,"const":{"name":1000000000300,"us":[]}}
{"ie":1000000000303,"app":{"fn":1000000000302,"arg":1000000000015}}
{"in":1000000000304,"str":{"pre":0,"str":"baseValue"}}
{"axiom":{"name":1000000000304,"levelParams":[],"type":1000000000303,"isUnsafe":false}}
{"ie":1000000000305,"const":{"name":1000000000304,"us":[]}}
{"ie":1000000000306,"app":{"fn":1000000000302,"arg":1000000000209}}
{"in":1000000000307,"str":{"pre":0,"str":"badReduction"}}
{"def":{"name":1000000000307,"levelParams":[],"type":1000000000306,"value":1000000000305,"all":[1000000000307],"hints":"abbrev","safety":"safe"}}
"#);
        for threads in [1, 2, 4] {
            let error = input_with(threads).read(generated.as_bytes(), None).unwrap_err();
            assert!(error.to_string().contains("badReduction"), "{error}");
            assert!(matches!(error.exception(), crate::error::KernelException::DeclTypeMismatch { .. }), "{error}");
        }
    }

    #[test]
    fn long_string_constructor_inference_uses_checked_tail_results() {
        let source = include_str!("../verification/counterexamples/string-ordinary.ndjson");
        let mut generated = String::new();
        let mut doc = crate::json::Document::default();
        for line in source.lines() {
            let record = doc.parse(line).unwrap();
            match record.get("strVal") {
                Some(_) => generated.push_str(&format!(
                    "{{\"ie\":{},\"strVal\":\"{}\"}}",
                    record.field("ie").unwrap().as_u64().unwrap(),
                    "a".repeat(20_000)
                )),
                None => generated.push_str(line),
            }
            generated.push('\n');
        }
        input_with(2).read(generated.as_bytes(), None).unwrap();
    }
    #[test]
    fn indices_and_numeric_name_components_are_unbounded_naturals() {
        let source = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":184467440737095516160,"str":{"pre":0,"str":"test"}}
{"in":2,"num":{"pre":184467440737095516160,"i":340282366920938463463374607431768211456}}
{"ie":184467440737095516161,"sort":0}
{"il":1,"succ":0}
{"ie":1,"sort":1}
{"def":{"name":2,"levelParams":[],"type":1,"value":184467440737095516161,"hints":"abbrev","safety":"safe","all":[2]}}
"#;
        let mut input = input_with(1);
        input.read(source.as_bytes(), None).unwrap();
        assert_eq!(input.count, 1);
    }

    #[test]
    fn batches_do_not_allow_forward_references() {
        let text = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"future"}}
{"in":2,"str":{"pre":0,"str":"bad"}}
{"ie":0,"sort":0}
{"ie":1,"const":{"name":1,"us":[]}}
{"def":{"name":2,"levelParams":[],"type":0,"value":1,"hints":"abbrev","safety":"safe","all":[2]}}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
"#;
        let mut input = input_with(2);
        assert!(
            input
                .read(text.as_bytes(), None)
                .unwrap_err()
                .to_string()
                .contains("unknown constant")
        );
    }

    #[test]
    fn the_first_failing_declaration_is_reported_whatever_the_schedule() {
        let mut text = String::from(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n{\"ie\":0,\"sort\":0}\n{\"il\":1,\"succ\":0}\n{\"ie\":1,\"sort\":1}\n",
        );
        // `Sort 0 : Sort 1` holds and `Sort 0 : Sort 0` fails, from the 1000th
        // declaration on at every 50th.
        for i in 1..4000 {
            let ty = if i >= 1000 && i % 50 == 0 { 0 } else { 1 };
            text.push_str(&format!(
                "{{\"in\":{i},\"str\":{{\"pre\":0,\"str\":\"D{i}\"}}}}\n{{\"def\":{{\"name\":{i},\"levelParams\":[],\"type\":{ty},\"value\":0,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[{i}]}}}}\n"
            ));
        }
        let first = input_with(1)
            .read(text.as_bytes(), None)
            .unwrap_err()
            .to_string();
        assert!(first.starts_with("D1000: "), "{first}");
        for threads in [2, 16, 256] {
            for _ in 0..4 {
                let error = input_with(threads).read(text.as_bytes(), None).unwrap_err();
                assert_eq!(error.to_string(), first);
            }
        }
    }

    #[test]
    fn later_ingest_or_duplicate_error_does_not_preempt_earlier_queued_type_error() {
        let mut prefix = String::from(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n{\"ie\":0,\"sort\":0}\n{\"il\":1,\"succ\":0}\n{\"ie\":1,\"sort\":1}\n",
        );
        // Job 0 is ill-typed (`Sort 0 : Sort 0`), followed by BATCH valid definitions.
        prefix.push_str(
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Bad\"}}\n{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[1]}}\n",
        );
        for i in 2..=(BATCH + 1) {
            prefix.push_str(&format!(
                "{{\"in\":{i},\"str\":{{\"pre\":0,\"str\":\"D{i}\"}}}}\n{{\"def\":{{\"name\":{i},\"levelParams\":[],\"type\":1,\"value\":0,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[{i}]}}}}\n"
            ));
        }
        let mut with_dup = prefix.clone();
        with_dup.push_str(
            "{\"def\":{\"name\":1,\"levelParams\":[],\"type\":1,\"value\":0,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[1]}}\n",
        );
        let err = input_with(1).read(with_dup.as_bytes(), None).unwrap_err();
        assert_eq!(crate::verified_driver::status(Some(&err)), 1);
        let error = err.to_string();
        assert!(error.starts_with("Bad: "), "expected earlier type error for Bad, got: {error}");

        let mut with_parse = prefix.clone();
        with_parse.push_str("{not valid json\n");
        let err = input_with(1).read(with_parse.as_bytes(), None).unwrap_err();
        assert_eq!(crate::verified_driver::status(Some(&err)), 1);
        let error = err.to_string();
        assert!(error.starts_with("Bad: "), "expected earlier type error for Bad, got: {error}");

        // Exit code preservation: earlier exit-code-1 type error beats a later exit-code-2 decline.
        // An inductive whose type reduces `Nat.pow 2 (2^32)` declines with exit code 2 on its own.
        let nat_ref = include_str!("../tests/nat-init-4.35.0.ndjson");
        let decline_inductive = concat!(
            "{\"il\":1000001,\"succ\":0}\n",
            "{\"il\":1000002,\"succ\":1000001}\n",
            "{\"ie\":1000000,\"sort\":0}\n",
            "{\"ie\":1000001,\"sort\":1000001}\n",
            "{\"ie\":1000002,\"const\":{\"name\":71,\"us\":[]}}\n",
            "{\"ie\":1000003,\"const\":{\"name\":75,\"us\":[1000002]}}\n",
            "{\"ie\":1000004,\"const\":{\"name\":164,\"us\":[]}}\n",
            "{\"ie\":1000005,\"natVal\":\"2\"}\n",
            "{\"ie\":1000006,\"natVal\":\"4294967296\"}\n",
            "{\"ie\":1000007,\"app\":{\"fn\":1000004,\"arg\":1000005}}\n",
            "{\"ie\":1000008,\"app\":{\"fn\":1000007,\"arg\":1000006}}\n",
            "{\"ie\":1000009,\"lam\":{\"name\":0,\"type\":1000002,\"body\":1000001,\"binderInfo\":\"default\"}}\n",
            "{\"ie\":1000010,\"lam\":{\"name\":0,\"type\":1000001,\"body\":1000000,\"binderInfo\":\"default\"}}\n",
            "{\"ie\":1000011,\"lam\":{\"name\":0,\"type\":1000002,\"body\":1000010,\"binderInfo\":\"default\"}}\n",
            "{\"ie\":1000012,\"app\":{\"fn\":1000003,\"arg\":1000009}}\n",
            "{\"ie\":1000013,\"app\":{\"fn\":1000012,\"arg\":1000000}}\n",
            "{\"ie\":1000014,\"app\":{\"fn\":1000013,\"arg\":1000011}}\n",
            "{\"ie\":1000015,\"app\":{\"fn\":1000014,\"arg\":1000008}}\n",
            "{\"in\":1000001,\"str\":{\"pre\":0,\"str\":\"DeclineInd\"}}\n",
            "{\"inductive\":{\"types\":[{\"name\":1000001,\"levelParams\":[],\"type\":1000015,\"numParams\":0,\"numIndices\":0,\"all\":[1000001],\"ctors\":[],\"numNested\":0,\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false}],\"ctors\":[],\"recs\":[]}}\n",
        );
        let mut control = String::from(nat_ref);
        control.push_str(decline_inductive);
        let control_err = input_with(1).read(control.as_bytes(), None).unwrap_err();
        assert_eq!(
            crate::verified_driver::status(Some(&control_err)),
            2,
            "expected exit-code-2 decline for control, got: {control_err}"
        );

        let mut with_decline = String::from(nat_ref);
        with_decline.push_str("{\"il\":1000001,\"succ\":0}\n{\"il\":1000002,\"succ\":1000001}\n{\"ie\":1000000,\"sort\":0}\n{\"ie\":1000001,\"sort\":1000001}\n");
        with_decline.push_str(
            "{\"in\":1000002,\"str\":{\"pre\":0,\"str\":\"Bad\"}}\n{\"def\":{\"name\":1000002,\"levelParams\":[],\"type\":1000000,\"value\":1000000,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[1000002]}}\n",
        );
        for i in 0..BATCH {
            let id = 1000003 + i;
            with_decline.push_str(&format!(
                "{{\"in\":{id},\"str\":{{\"pre\":0,\"str\":\"D{id}\"}}}}\n{{\"def\":{{\"name\":{id},\"levelParams\":[],\"type\":1000001,\"value\":1000000,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[{id}]}}}}\n"
            ));
        }
        // Skip the duplicate il/ie header lines from `decline_inductive` (reusing 1000000/1000001).
        for line in decline_inductive.lines().skip(4) {
            with_decline.push_str(line);
            with_decline.push('\n');
        }
        let err = input_with(1).read(with_decline.as_bytes(), None).unwrap_err();
        assert_eq!(crate::verified_driver::status(Some(&err)), 1);
        let error = err.to_string();
        assert!(error.starts_with("Bad: "), "expected earlier type error for Bad, got: {error}");
    }
}

pub mod trusted;
#[path = "parse/transaction.rs"]
mod transaction;
#[path = "artifact/mod.rs"]
pub mod artifact;
#[path = "parse/views.rs"]
mod views;
#[path = "parse/query.rs"]
mod query;
#[path = "parse/pages.rs"]
pub(crate) mod pages;
#[path = "parse/checkers.rs"]
mod checkers;
pub use checkers::{bind as bind_checkers, pool as checker_pool, Pool as CheckerPool};
pub use transaction::Checkpoint;
pub(crate) use views::COPY;
#[cfg(test)]
#[path = "parse/closed_tests.rs"]
mod closed_tests;
#[cfg(test)]
#[path = "parse/mutual_tests.rs"]
mod mutual_tests;

#[cfg(test)]
mod redeclaration_tests {
    use super::*;
    use crate::declaration::{Declaration, Signature};
    #[test]
    fn identical_typed_declaration_does_not_queue_or_copy_the_environment() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let name = input.env.name("A");
        let ty = input.t.node(Node::Sort(0));
        let declaration = Declaration::Axiom {
            signature: Signature { name, params: vec![], ty }, unsafe_: false,
        };
        input.declare(declaration.clone()).unwrap();
        let label = input.env.decls_label();
        let count = input.count;
        let jobs = input.jobs.len();
        input.declare(declaration).unwrap();
        // The declarations were neither written nor copied.
        assert_eq!(input.env.decls_label(), label);
        assert_eq!(input.count, count);
        assert_eq!(input.jobs.len(), jobs);
        input.flush().unwrap();
    }
}
