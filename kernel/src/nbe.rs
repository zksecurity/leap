//! The checking engine: normalization by evaluation.
//!
//! Terms are evaluated into values: closures over environments, neutral terms
//! (a head with a spine of eliminations), sorts and literals. Beta reduction
//! extends an environment instead of substituting, and a definition stays
//! folded in a neutral's head until conversion or a recursor needs it unfolded
//! (lazy delta). Reduction results are memoised on the values themselves.
//!
//! A bound variable entering scope is a de Bruijn *level* together with its
//! type, so a value's meaning never depends on the context it is used in. This
//! lets every cache live for a whole [`Store`], across many declarations.
//!
//! Beyond the official kernel's algorithm the engine checks the premises the
//! semantic soundness argument needs (`resources/soundness-sketch.md`): at the
//! innermost level of a lambda comparison (and for eta) the two bodies' types
//! are fully inferred and compared, and iota and quotient reduction on families
//! that may be propositions check that the constructor application really
//! inhabits the major premise.
use crate::table::{Lossy, Probe, Table, pack};
use crate::native::Op;
use crate::{
    env::*,
    error::{Error, KernelException, LocalContext, LocalDeclaration, Presentation},
    term::*,
};
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use std::sync::Arc;

pub(crate) type Result<T> = std::result::Result<T, Failure>;

mod diagnostic;
mod env_index;
mod reduction;
use diagnostic::{DiagnosticExpr, DiagnosticKind};
use env_index::{EnvIndex, NeuIndex};

/// A verdict failure or immutable codes retained for boundary readback.
pub(crate) enum Failure {
    Error(Error),
    Diagnostic(Box<diagnostic::PendingDiagnostic>),
}

/// Application syntax and value codes retained for an argument mismatch.
struct Mismatch {
    e: Expr,
    a: Expr,
    dom: V,
    at: V,
    fn_type: Ty,
    env: EnvId,
    remaining: usize,
}

impl From<Error> for Failure {
    fn from(e: Error) -> Self {
        Self::Error(e)
    }
}
impl From<String> for Failure {
    fn from(message: String) -> Self {
        Self::Error(message.into())
    }
}
impl From<&str> for Failure {
    fn from(message: &str) -> Self {
        Self::Error(message.into())
    }
}

const NONE: u32 = u32::MAX;
/// High bit on `EnvNode::frame_start` marking a flat dense frame holding all
/// `node.len` values contiguously (distinct from `NONE = u32::MAX` and from
/// pruned/sparse frames whose `frame_start < DENSE_FRAME`).
const DENSE_FRAME: u32 = 1u32 << 31;

#[inline(always)]
fn is_dense_frame(frame_start: u32) -> bool {
    frame_start != NONE && (frame_start & DENSE_FRAME) != 0
}

/// The next index into `Store::frame_values`, kept strictly below `DENSE_FRAME`
/// so a pruned/sparse `frame_start` can never collide with the dense-frame tag.
#[inline(always)]
fn frame_id(len: usize) -> u32 {
    match u32::try_from(len) {
        Ok(i) if i < DENSE_FRAME => i,
        _ => panic!("frame store exhausted"),
    }
}

/// The next index of a store table of `len` entries. Indices stay below the
/// sentinels; a store that outgrows them is exhausted.
fn id(len: usize) -> u32 {
    match u32::try_from(len) {
        Ok(i) if i < STUCK => i,
        _ => panic!("value store exhausted"),
    }
}
const STUCK: u32 = u32::MAX - 1;
/// The sum of two counts of a declaration's arguments (parameters, motives, minors, indices, fields).
fn add_arity(a: usize, b: usize) -> usize {
    a.checked_add(b).expect("declaration arity overflow")
}
/// Nesting limit of the engine's recursion; deeper inputs are declined. A
/// level takes about 800 bytes of stack, so the limit stays well within
/// `parse::STACK_BYTES`; real exports reach about 100,000 levels.
const DEPTH_LIMIT: u32 = 500_000;
/// Conversion steps an argument-by-argument comparison may take before the
/// heads are unfolded instead.
const PROBE_BUDGET: u32 = 2048;

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
pub(crate) struct V(u32);
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub(crate) struct EnvId(u32);
/// A type along a Π telescope: a value, or a term under an environment
/// that is evaluated only when needed.
#[derive(Clone, Copy)]
enum Ty {
    Value(V),
    Term(EnvId, Expr),
}

/// The Π at the front of a type: a Π term under an environment, a Π value
/// with its environment and body, or a lambda's type.
#[derive(Clone, Copy)]
enum Pi {
    Term(EnvId, Expr, Expr),
    Closure(V, EnvId, Expr),
    Value(V),
}

/// An interned universe argument list.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub(crate) struct List(u32);

const ROOT: EnvId = EnvId(0);
/// The number of arguments an application is taken apart into on the stack.
const SPINE: usize = 16;
/// The checking scope of terms whose checks no declaration context affects.
const ANY_SCOPE: u32 = u32::MAX;
/// The `Val::Unused` value.
const UNUSED: V = V(0);

/// Union sorted distinct indices with those of a term under `bound` binders.
fn union_vars(vars: &mut Vec<u32>, body: &[u32], bound: u32) {
    let mut merged = Vec::with_capacity(vars.len() + body.len());
    let (mut i, mut j) = (0, 0);
    while j < body.len() && body[j] < bound {
        j += 1;
    }
    while i < vars.len() || j < body.len() {
        let next;
        if j == body.len() || (i < vars.len() && vars[i] < body[j] - bound) {
            next = vars[i];
            i += 1;
        } else {
            next = body[j] - bound;
            j += 1;
            if i < vars.len() && vars[i] == next {
                i += 1;
            }
        }
        merged.push(next);
    }
    *vars = merged;
}

/// What a constant is, as far as evaluation is concerned.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Class {
    Definition,
    Recursor,
    QuotLift,
    QuotInd,
    QuotMk,
    Constructor,
    Inductive,
    Opaque,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Head {
    /// A bound variable that entered scope at binder depth `.0`, of type `.1`.
    Var(u32, V),
    /// A local of the term-level interface; an index into `Store::locals`.
    Local(u32),
    /// A stuck projection `s.i` out of structure `n` (whose receiver `s` may be
    /// a neutral or a string literal).
    Proj(Name, u32, V),
    Const(Name, List, Class),
}

#[derive(Clone, Copy, Debug)]
enum Val {
    /// A head and a contiguous argument spine (index into `Store::spines`, 0 for empty).
    Neutral(Head, u32),
    Lam(Expr, EnvId, Expr),
    Pi(Expr, EnvId, Expr),
    /// The type of a lambda: a domain value, and the lambda's body term whose
    /// type, inferred on instantiation, is the codomain.
    LamType(V, EnvId, Expr),
    Sort(Level),
    /// A natural number literal; an index into `Store::nats`.
    Nat(u32),
    /// A string literal: its literal term.
    Str(Expr),
    /// Stands for an argument the term it is bound in never mentions; never
    /// looked up, since term masks are exact.
    Unused,
}

/// A value and its cached observations. Only a neutral can reduce, and only
/// a binder has a domain. Its immutable kind determines which cache is in use.
#[derive(Clone, Copy)]
struct Slot {
    val: Val,
    whnf_or_domain: u32,
    /// A neutral's head reduct, `STUCK` if none and `NONE` until known.
    red: u32,
}

impl Slot {
    fn new(val: Val) -> Self {
        Slot {
            val,
            whnf_or_domain: NONE,
            red: NONE,
        }
    }
}

/// Contiguous range in `Store::spine_args` for a neutral's arguments.
#[derive(Clone, Copy)]
struct Spine {
    start: u32,
    len: u32,
}

impl Spine {
    /// One past the spine's last argument in `Store::spine_args`.
    #[inline(always)]
    fn end(self) -> usize {
        self.start.checked_add(self.len).expect("spine end overflow") as usize
    }
}

#[inline]
fn head_hash(head: Head) -> u64 {
    const K: u64 = 0x517c_c1b7_2722_0a95;
    let (a, b) = match head {
        Head::Var(lvl, ty) => (pack(1, lvl), u64::from(ty.0)),
        Head::Local(id) => (pack(2, id), 0),
        Head::Proj(n, i, s) => (pack(3, n), pack(i, s.0)),
        Head::Const(n, l, _) => (pack(4, n), u64::from(l.0)),
    };
    (a.wrapping_mul(K) ^ b).wrapping_mul(K)
}

#[inline]
fn neu_hash_parts(head: Head, prefix: &[V], extra: &[V]) -> u32 {
    const K: u64 = 0x517c_c1b7_2722_0a95;
    let mut h = head_hash(head) ^ u64::from((prefix.len() + extra.len()) as u32);
    for &v in prefix {
        h = (h.rotate_left(5) ^ u64::from(v.0)).wrapping_mul(K);
    }
    for &v in extra {
        h = (h.rotate_left(5) ^ u64::from(v.0)).wrapping_mul(K);
    }
    (h >> 32) as u32
}

#[inline]
fn neu_hash_of(vals: &[Slot], spines: &[Spine], spine_args: &[V], v: V) -> u32 {
    let val = vals[v.0 as usize].val;
    let (head, sp) = match val {
        Val::Neutral(head, sp) => (head, sp),
        _ => unreachable!("neu_hash_of on non-neutral"),
    };
    let s = spines[sp as usize];
    let args = &spine_args[s.start as usize..s.end()];
    neu_hash_parts(head, args, &[])
}

#[derive(Clone, Copy)]
struct EnvNode {
    parent: EnvId,
    value: V,
    len: u32,
    /// The universe substitution in force, an index into `Store::substs`.
    subst: u32,
    /// For a pruned environment, the start of its values in `Store::frame_values`;
    /// `NONE` for a root or a single binding.
    frame_start: u32,
    /// Nearest ancestor frame (or root) under a run of single bindings, or
    /// `self` for a frame or root. Fits in the 4-byte padding before `presence`.
    base: EnvId,
    /// The variables below 64 that have values here.
    presence: u64,
    /// The last pruning of this environment; its presence is the cached mask.
    pruned: EnvId,
    /// The pruning before the last.
    pruned_before: EnvId,
}

const _: () = assert!(std::mem::size_of::<EnvNode>() == 40);

#[inline]
fn binding_hash(parent: EnvId, value: V) -> u32 {
    (pack(parent.0, value.0).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as u32
}

fn frame_hash(subst: u32, mask: u64, values: &[V]) -> u32 {
    const K: u64 = 0x517c_c1b7_2722_0a95;
    let mut hash = (u64::from(subst) ^ mask.rotate_left(32)).wrapping_mul(K);
    for v in values {
        hash = (hash.rotate_left(5) ^ u64::from(v.0)).wrapping_mul(K);
    }
    (hash >> 32) as u32
}

struct Subst {
    params: Arc<[Name]>,
    levels: List,
    root: EnvId,
}

/// What a constant's type and value say about its applications: bit `i` of
/// `argument_props` when argument `i` is a proof; bit `i` of `absent` when
/// the constant is a definition that unfolds to a function whose value and
/// type never mention argument `i`; bit `k` of `known` when whether an
/// application to `k` arguments is a proof is known, and then bit `k` of
/// `proofs` when it is.
#[derive(Clone, Copy, Default)]
struct Signature {
    argument_props: u64,
    absent: u64,
    known: u64,
    proofs: u64,
}

impl Signature {
    /// The arguments two equally headed applications need not agree on:
    /// proofs are equal by irrelevance, absent arguments by unfolding.
    fn ignorable(&self) -> u64 {
        self.argument_props | self.absent
    }
}

struct LocalInfo {
    index: u32,
    ty: V,
    value: Option<Expr>,
    /// The local as a value.
    head: V,
}

/// Values and every cache over them. A store serves many declarations, also
/// across environment snapshots: its values refer only to terms of the
/// frozen (shared, append-only) term storage, never to terms an engine
/// creates, and to the store's own universe levels. Read-back, which creates
/// terms, is only used by the term-level interface with stores of its own.
pub(crate) struct Store {
    /// The universe levels of values; independent of any term storage, so
    /// that a store can outlive the term snapshots it evaluated.
    u: Universes,
    /// Whether two levels are equivalent, by ordered pair.
    level_eqs: FxHashMap<(Level, Level), bool>,
    /// Levels imported from frozen term storage.
    imported: Table<Level>,
    vals: Vec<Slot>,
    spines: Vec<Spine>,
    spine_args: Vec<V>,
    envs: Vec<EnvNode>,
    /// Captured values in increasing variable order within each pruned frame.
    /// A frame starts at its environment's `frame_start` and has one value per
    /// set bit in that environment's `presence` mask.
    frame_values: Vec<V>,
    /// Frames by a hash of their substitution, mask and values.
    frame_ids: EnvIndex,
    /// Sorted exact loose-variable sets, including indices beyond 63.
    exact_vars: FxHashMap<Expr, Vec<u32>>,
    /// Representatives agreeing on the universe substitution and listed variables.
    sparse_envs: FxHashMap<(u32, Vec<(u32, V)>), EnvId>,
    sparse_keys: Table<EnvId>,
    /// Environments in which every index below the length is present.
    complete_envs: Table<()>,
    /// Variable and value vector payloads owned by the sparse-key caches.
    sparse_bytes: usize,
    lists: Vec<Box<[Level]>>,
    list1: Table<List>,
    list2: Table<List>,
    list_ids: FxHashMap<Box<[Level]>, List>,
    nats: Vec<Arc<BigUint>>,
    nat_ids: FxHashMap<Arc<BigUint>, V>,
    substs: Vec<Subst>,
    locals: Vec<LocalInfo>,
    /// Interned neutrals (N-ary applications and stuck projections).
    neus: NeuIndex,
    heads: Table<V>,
    vars: Table<V>,
    /// Direct-mapped Pi instantiation cache `(pi_v, arg_v) -> codomain_v`.
    insts: Lossy<V, 16>,
    sorts: Table<V>,
    /// Cached `Val::Sort(0)` (`Prop`) value ID, or `UNUSED` until created.
    prop_val: V,
    extended: EnvIndex,
    subst_ids: Table<u32>,
    /// Locals by local context, index, type and value.
    local_ids: FxHashMap<(u32, u32, Expr, Option<Expr>), V>,
    /// The local context in force: locals of different contexts are
    /// different values, whatever their indices.
    context: u32,
    literals: FxHashMap<Expr, V>,
    subst_levels: Table<Level>,
    subst_lists: Table<List>,
    eval: Table<V>,
    /// The value of each constant or sort term under each universe
    /// substitution.
    consts: Table<V>,
    /// The type and universe arguments of each constant term under each
    /// universe substitution, and the scope it was last checked in (0 for
    /// none).
    const_infer: Table<(V, List, u32)>,
    /// The universe argument list of each constant term.
    const_lists: Table<List>,
    /// The substituted universe argument list of each constant term under each
    /// universe substitution.
    const_subst_lists: Table<List>,
    const_types: FxHashMap<(Name, List), V>,
    unfolded: FxHashMap<(Name, List), V>,
    /// Evaluated recursor rule right-hand sides, by recursor, rule and
    /// universe arguments: the rule's universe parameters are its recursor's.
    rules: FxHashMap<(Name, Expr, u32), V>,
    infer: Table<(V, u32)>,
    types: FxHashMap<V, V>,
    checked: Table<V>,
    props: FxHashMap<V, bool>,
    /// Closedness of immutable value graphs, computed only when queried.
    closed: Vec<Option<bool>>,
    /// Conversion verdicts by ordered pair, for lazy and eager comparison.
    equal: [Table<()>; 2],
    unequal: [Table<()>; 2],
    /// Pairs found structurally different by `congruent`.
    incongruent: [Table<()>; 2],
    scopes: FxHashMap<(Vec<Name>, bool, bool), u32>,
    last_scope: (Vec<Name>, bool, bool, u32),
    native: FxHashMap<Name, bool>,
    signatures: FxHashMap<Name, Signature>,
    /// The context generation of the jobs whose values it holds (`synthetic`).
    generation: Option<u64>,
    /// The engine-known names its native verdicts were checked with (`synthetic::Context::known`).
    verdict_known: Known,
}

impl Default for Store {
    fn default() -> Self {
        let mut store = Self {
            u: Universes::default(),
            level_eqs: Default::default(),
            imported: Default::default(),
            vals: Default::default(),
            spines: Default::default(),
            spine_args: Default::default(),
            envs: Default::default(),
            frame_values: Default::default(),
            frame_ids: Default::default(),
            exact_vars: Default::default(),
            sparse_envs: Default::default(),
            sparse_keys: Default::default(),
            complete_envs: Default::default(),
            sparse_bytes: 0,
            lists: Default::default(),
            list1: Default::default(),
            list2: Default::default(),
            list_ids: Default::default(),
            nats: Default::default(),
            nat_ids: Default::default(),
            substs: Default::default(),
            locals: Default::default(),
            neus: Default::default(),
            heads: Default::default(),
            vars: Default::default(),
            insts: Default::default(),
            sorts: Default::default(),
            prop_val: UNUSED,
            extended: Default::default(),
            subst_ids: Default::default(),
            local_ids: Default::default(),
            context: 0,
            literals: Default::default(),
            subst_levels: Default::default(),
            subst_lists: Default::default(),
            eval: Default::default(),
            consts: Default::default(),
            const_infer: Default::default(),
            const_lists: Default::default(),
            const_subst_lists: Default::default(),
            const_types: Default::default(),
            unfolded: Default::default(),
            rules: Default::default(),
            infer: Default::default(),
            types: Default::default(),
            checked: Default::default(),
            props: Default::default(),
            closed: Default::default(),
            equal: Default::default(),
            unequal: Default::default(),
            incongruent: Default::default(),
            scopes: Default::default(),
            last_scope: (Vec::new(), false, false, 0),
            native: Default::default(),
            signatures: Default::default(),
            generation: None,
            verdict_known: Known::NONE,
        };
        store.init();
        store
    }
}

impl Store {
    /// Start afresh, keeping what is known about constants independently of
    /// any value (relevance signatures and arithmetic authorizations) and the
    /// tables' allocations.
    pub(crate) fn clear(&mut self) {
        let Store {
            u,
            level_eqs,
            imported,
            vals,
            spines,
            spine_args,
            envs,
            frame_values,
            frame_ids,
            exact_vars,
            sparse_envs,
            sparse_keys,
            complete_envs,
            sparse_bytes,
            lists,
            list1,
            list2,
            list_ids,
            nats,
            nat_ids,
            substs,
            locals,
            neus,
            heads,
            vars,
            insts,
            sorts,
            prop_val,
            extended,
            subst_ids,
            local_ids,
            context,
            literals,
            subst_levels,
            subst_lists,
            eval,
            consts,
            const_infer,
            const_lists,
            const_subst_lists,
            const_types,
            unfolded,
            rules,
            infer,
            types,
            checked,
            props,
            closed,
            equal,
            unequal,
            incongruent,
            scopes,
            last_scope,
            native: _,
            signatures: _,
            generation: _,
            verdict_known: _,
        } = self;
        *u = Universes::default();
        level_eqs.clear();
        imported.clear();
        vals.clear();
        spines.clear();
        spine_args.clear();
        envs.clear();
        frame_values.clear();
        frame_ids.clear();
        exact_vars.clear();
        sparse_envs.clear();
        sparse_keys.clear();
        complete_envs.clear();
        *sparse_bytes = 0;
        lists.clear();
        list1.clear();
        list2.clear();
        list_ids.clear();
        nats.clear();
        nat_ids.clear();
        substs.clear();
        locals.clear();
        neus.clear();
        heads.clear();
        vars.clear();
        insts.clear();
        sorts.clear();
        *prop_val = UNUSED;
        extended.clear();
        subst_ids.clear();
        local_ids.clear();
        *context = 0;
        literals.clear();
        subst_levels.clear();
        subst_lists.clear();
        eval.clear();
        consts.clear();
        const_infer.clear();
        const_lists.clear();
        const_subst_lists.clear();
        const_types.clear();
        unfolded.clear();
        rules.clear();
        infer.clear();
        types.clear();
        checked.clear();
        props.clear();
        closed.clear();
        equal[0].clear();
        equal[1].clear();
        unequal[0].clear();
        unequal[1].clear();
        incongruent[0].clear();
        incongruent[1].clear();
        scopes.clear();
        last_scope.3 = 0;
        self.init();
    }

    /// After a successful declaration check, only the store holds NbE IDs.
    /// Release their arenas and dependent caches together before IDs are reused.
    /// Signatures and native authorizations refer only to declaration names.
    pub(crate) fn release_values(&mut self) {
        *self = Self {
            native: std::mem::take(&mut self.native),
            signatures: std::mem::take(&mut self.signatures),
            generation: self.generation,
            verdict_known: self.verdict_known,
            ..Self::default()
        };
    }

    /// This store afresh, keeping its native verdicts, which depend only on declarations installed before them: for a
    /// store that serves the checks of the next package.
    pub(crate) fn reset_keeping_verdicts(&mut self) {
        *self = Self { native: std::mem::take(&mut self.native), verdict_known: self.verdict_known, ..Self::default() };
    }

    /// A fresh store holding `verdicts`, checked with the engine-known names `known`.
    pub(crate) fn with_verdicts(known: Known, verdicts: FxHashMap<Name, bool>) -> Self {
        Self { native: verdicts, verdict_known: known, ..Self::default() }
    }
    /// The engine-known names its native verdicts were checked with.
    pub(crate) fn verdict_known(&self) -> Known {
        self.verdict_known
    }
    /// Keep its native verdicts for checks that resolve the engine-known names as `known`: only when they were
    /// checked with the same resolution of every one of them, which a verdict's schema check read (`native`).
    pub(crate) fn keep_verdicts_for(&mut self, known: Known) {
        if self.verdict_known != known {
            self.native.clear();
            self.verdict_known = known;
        }
    }
    /// The native verdicts it holds.
    pub(crate) fn recorded_verdicts(&self) -> &FxHashMap<Name, bool> {
        &self.native
    }

    /// The native verdicts, by operation (`native::authorized`).
    pub(crate) fn verdicts(&mut self) -> &mut FxHashMap<Name, bool> {
        &mut self.native
    }

    /// The operations it holds a native authorisation decision for.
    #[cfg(test)]
    pub(crate) fn authorizations(&self) -> usize {
        self.native.len()
    }
    #[cfg(test)]
    pub(crate) fn generation(&self) -> Option<u64> {
        self.generation
    }
    /// This store for a job of `context`: a fresh store unless its values are of that context generation's jobs. A
    /// fresh store keeps the native verdicts when `context` resolves every engine-known name alike
    /// ([`Store::keep_verdicts_for`]): a verdict depends only on the operations' definitions, which a later generation
    /// keeps (only a rollback, which drops every store, removes declarations, and a mask swaps only partial
    /// definitions, which no check unfolds), and on those names.
    pub(crate) fn for_context(mut self, context: &crate::synthetic::Context) -> Self {
        if self.generation.is_some_and(|g| g != context.generation) {
            self = Self { native: std::mem::take(&mut self.native), verdict_known: self.verdict_known, ..Self::default() };
        }
        self.keep_verdicts_for(context.known());
        self.generation = Some(context.generation);
        self
    }

    /// The entries every store starts with: the unused value, the empty
    /// spine, the root environment and the empty level list.
    fn init(&mut self) {
        self.vals.push(Slot::new(Val::Unused));
        self.spines.push(Spine { start: 0, len: 0 });
        self.envs.push(EnvNode {
            parent: ROOT,
            value: V(0),
            len: 0,
            subst: NONE,
            frame_start: NONE,
            base: ROOT,
            presence: 0,
            pruned: ROOT,
            pruned_before: ROOT,
        });
        self.lists.push(Box::new([]));
        self.list_ids.insert(Box::new([]), List(0));
    }

    /// Record what `congruent` found for the pair `key`: equal structure is
    /// conversion; a difference found with budget to spare (`decided`) is
    /// found again.
    fn record_congruence(&mut self, eager: usize, key: u64, equal: bool, decided: bool) {
        if equal {
            self.equal[eager].insert(key, ());
        } else if decided {
            self.incongruent[eager].insert(key, ());
        }
    }

    /// The bytes the store's table entries occupy.
    /// Start a local context whose locals are new values.
    pub(crate) fn new_local_context(&mut self) {
        self.context = self.context.checked_add(1).expect("local context overflow");
        self.insts.clear();
    }

    pub(crate) fn size(&self) -> usize {
        fn vec<T>(v: &Vec<T>) -> usize {
            v.len() * std::mem::size_of::<T>()
        }
        fn map<K, T>(m: &FxHashMap<K, T>) -> usize {
            m.len() * (std::mem::size_of::<(K, T)>() + 1)
        }
        fn table<T: Copy + Default>(t: &Table<T>) -> usize {
            t.size()
        }
        vec(&self.vals)
            + vec(&self.spines)
            + vec(&self.spine_args)
            + vec(&self.envs)
            + vec(&self.frame_values)
            + self.frame_ids.size()
            + map(&self.exact_vars)
            + map(&self.sparse_envs)
            + table(&self.sparse_keys)
            + table(&self.complete_envs)
            + self.sparse_bytes
            + self.neus.size()
            + self.extended.size()
            + table(&self.eval)
            + table(&self.consts)
            + table(&self.const_infer)
            + table(&self.infer)
            + map(&self.types)
            + table(&self.checked)
            + map(&self.props)
            + vec(&self.closed)
            + map(&self.const_types)
            + map(&self.unfolded)
            + self
                .equal
                .iter()
                .chain(&self.unequal)
                .chain(&self.incongruent)
                .map(table)
                .sum::<usize>()
    }
}

mod string_schema;

/// Whether the string literal support names, as `known` resolves them, are declared in `env` with the
/// signatures string literal expansion requires.
pub(crate) fn canonical_string_package(t: &Terms, env: &Environment, known: Known) -> bool {
    string_schema::supported(t, env, known)
}

pub(crate) const EAGER_REDUCE_NAME: &str = "eagerReduce";

/// Names the engine treats specially, resolved once per engine or snapshot.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Known {
    pub(crate) nat: Option<Name>,
    pub(crate) nat_zero: Option<Name>,
    pub(crate) nat_succ: Option<Name>,
    pub(crate) string: Option<Name>,
    pub(crate) string_of_list: Option<Name>,
    pub(crate) char_: Option<Name>,
    pub(crate) char_of_nat: Option<Name>,
    pub(crate) list: Option<Name>,
    pub(crate) list_nil: Option<Name>,
    pub(crate) list_cons: Option<Name>,
    pub(crate) bool_true: Option<Name>,
    pub(crate) bool_false: Option<Name>,
    pub(crate) eager_reduce: Option<Name>,
    pub(crate) and: Option<Name>,
}

impl Known {
    /// No builtin resolved.
    pub(crate) const NONE: Known = Known {
        nat: None, nat_zero: None, nat_succ: None, string: None, string_of_list: None, char_: None, char_of_nat: None,
        list: None, list_nil: None, list_cons: None, bool_true: None, bool_false: None, eager_reduce: None, and: None,
    };
    /// The builtins as a check in `context` resolves them (`synthetic::known`).
    pub(crate) fn new(env: &Environment, context: &crate::synthetic::Context) -> Self {
        crate::synthetic::known(env, context)
    }
    /// The builtins as `name` resolves their spellings.
    pub(crate) fn resolved(name: impl Fn(&str) -> Option<Name>) -> Self {
        Self {
            nat: name("Nat"),
            nat_zero: name("Nat.zero"),
            nat_succ: name("Nat.succ"),
            string: name("String"),
            string_of_list: name("String.ofList"),
            char_: name("Char"),
            char_of_nat: name("Char.ofNat"),
            list: name("List"),
            list_nil: name("List.nil"),
            list_cons: name("List.cons"),
            bool_true: name("Bool.true"),
            bool_false: name("Bool.false"),
            eager_reduce: name(EAGER_REDUCE_NAME),
            and: name("And"),
        }
    }
}

/// Names introduced by native arithmetic and numeral expansion, and the
/// constant occurrences in the expansion of a string literal, as `known` names them.
pub(crate) fn recursor_dependency_names(known: Known) -> (
    [Option<Name>; 5], [Option<Name>; 3], [Option<Name>; 2],
) {
    (
        [known.nat, known.nat_zero, known.nat_succ, known.bool_true, known.bool_false],
        [known.string_of_list, known.list_nil, known.char_],
        [known.list_cons, known.char_of_nat],
    )
}

/// Resolve the dependency slots for natural and string literals.
pub(crate) fn literal_dependency_names(env: &Environment) -> ([Option<Name>; 3], [Option<Name>; 10]) {
    let known = Known::new(env, &crate::synthetic::Context::LIVE);
    (
        [known.nat, known.nat_zero, known.nat_succ],
        [known.string, known.string_of_list, known.char_, known.char_of_nat,
            known.list, known.list_nil, known.list_cons, known.nat, known.nat_zero, known.nat_succ],
    )
}

/// When an engine computes binary Nat operations natively. The verdicts are its store's (`Store::verdicts`), which
/// only the engine's owner records: an engine never checks equation schemas itself, so the engine that checks them
/// is not part of the evaluation it authorizes.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Native {
    /// Never: the engine checking equation schemas (`native`).
    Off,
    /// For the operations the store has a positive verdict for: the checks of inductive types and quotients, whose
    /// owner records the verdicts first (`Input::record_package_verdicts`) or records none.
    Recorded,
    /// As `Recorded`, and an operation without a verdict stops the check, recording it as wanted.
    OnDemand,
}

pub(crate) fn named_reduction(name: &str) -> bool {
    name == EAGER_REDUCE_NAME || Op::of(name).is_some()
}

/// Lean's default bound, in bytes, on the numerals its kernel computes by
/// `Nat.pow` and `Nat.shiftLeft` (`LEAN_NAT_MAX_SIZE`).
const NUMERAL_MAX_BYTES: u64 = 128 * 1024 * 1024;

fn numeral_bytes(n: &BigUint) -> u64 {
    n.bits().div_ceil(8)
}

/// The exponent or shift amount of `op`, which Lean's kernel requires to fit
/// in 32 bits.
fn native_count(n: &BigUint, op: &str) -> Result<u32> {
    n.to_u32().ok_or_else(|| {
        Error::Unsupported(format!("`{op}` count does not fit in 32 bits").as_str().into()).into()
    })
}

/// One step of conversion: a verdict, or an equivalent pair to compare next.
enum Step {
    Done(bool),
    Next(V, V),
}

pub(crate) struct Engine<'a> {
    pub t: Terms,
    /// The frozen terms, indexed directly; later terms are read through `t`.
    nodes: &'a [Node],
    meta: &'a [Meta],
    #[cfg(debug_assertions)]
    frozen_len: usize,
    pub env: &'a Environment,
    /// How spellings resolve for this check: the context of its job or of its package's stage (`Input::context`), or
    /// [`crate::synthetic::Context::LIVE`], which resolves them in `env`, for a query or a quotient.
    pub(crate) context: &'a crate::synthetic::Context,
    s: Store,
    pub(crate) params: Vec<Name>,
    /// The locals of the term-level interface, which `Node::Free` refers to.
    /// Initialized before checking and only extended while checking.
    locals: Vec<(Expr, Option<Expr>)>,
    pub(crate) local_binders: Vec<(u32, Expr)>,
    /// Full inferences without loose binders, keyed by universe root and term.
    local_infer: Table<V>,
    /// Evaluations under the same local-context prefix and universe root.
    local_eval: Table<V>,
    /// The values already assigned to this engine's term-level locals.
    local_values: Vec<Option<V>>,
    scope: u32,
    unsafe_: bool,
    known: Known,
    /// The schema verdict for this engine's environment and terms.
    string_expansion_supported: Option<bool>,
    /// Conversion may compute Nat arithmetic on terms with variables
    /// (an `eagerReduce` argument is being checked).
    eager: bool,
    /// When binary Nat operations compute natively.
    native: Native,
    /// The operation whose missing verdict stopped this check ([`Native::OnDemand`]).
    wanted: Option<Name>,
    /// Binder depth: every variable in scope has a smaller level.
    d: u32,
    depth: u32,
    depth_limit: u32,
    /// The heartbeats this engine's check may still take (`limits`).
    pub(crate) budget: crate::limits::Budget,
    admission: reduction::Admission,
    in_whnf: bool,
    first_trial_env: u32,
    trial_evals: Vec<reduction::Evaluation>,
    /// Remaining conversion and reduction steps of the current argument
    /// probe.
    probe: Option<u32>,
    /// Whether the current probe ran out of steps inside a reduction, which
    /// it then abandons with an error.
    aborted: bool,
}

/// Shared access to an engine's state, for its read-only operations. The
/// term storage, the store and the locals are borrowed for `'v`; the frozen
/// terms and the environment keep the engine's lifetime `'a`.
#[derive(Clone, Copy)]
struct View<'v, 'a: 'v> {
    t: &'v Terms,
    s: &'v Store,
    nodes: &'a [Node],
    meta: &'a [Meta],
    env: &'a Environment,
    context: &'a crate::synthetic::Context,
    known: &'v Known,
}

impl<'v, 'a> View<'v, 'a> {
    #[inline(always)]
    fn val(self, v: V) -> Val {
        self.s.vals[v.0 as usize].val
    }

    fn levels(self, l: List) -> &'v [Level] {
        &self.s.lists[l.0 as usize]
    }

    fn decl(self, n: Name) -> Result<&'a Decl> {
        Ok(self.env.get(n)?)
    }

    /// The quotient type former quotient primitive `n`'s signature is over: the head constant of its type under
    /// `binders` binders (`Quot.mk`'s result, under three), or, with `domain`, of the next binder's domain (an
    /// eliminator's major premise).
    fn quot_family(self, n: Name, binders: usize, domain: bool) -> Option<Name> {
        let mut e = self.decl(n).ok()?.ty;
        for _ in 0..binders {
            let Node::Pi(_, body) = self.node(e) else { return None };
            e = *body;
        }
        if domain {
            let Node::Pi(dom, _) = self.node(e) else { return None };
            e = *dom;
        }
        while let Node::App(f, _) = self.node(e) {
            e = *f;
        }
        match self.node(e) {
            Node::Const(c, _) => Some(*c),
            _ => None,
        }
    }

    fn name(self, n: Name) -> &'a str {
        &self.env.names()[n as usize]
    }

    fn known(self, n: Option<Name>, what: &str) -> Result<Name> {
        let n = match n {
            Some(n) => n,
            None => crate::synthetic::require(self.env, self.context, what)?,
        };
        self.decl(n)?;
        Ok(n)
    }

    fn nat_value(self, v: V) -> Option<&'v BigUint> {
        match self.val(v) {
            Val::Nat(i) => Some(&self.s.nats[i as usize]),
            _ => None,
        }
    }

    #[inline(always)]
    fn class(self, n: Name) -> Class {
        if let Some(meta) = self.env.checking_cache().and_then(|c| c.decl_meta.as_deref()) {
            return match meta.get(n as usize).map_or(0, |m| m.class) {
                1 => Class::Definition,
                2 => Class::Recursor,
                3 => Class::Constructor,
                4 => Class::Inductive,
                5 => Class::QuotLift,
                6 => Class::QuotInd,
                7 => Class::QuotMk,
                _ => Class::Opaque,
            };
        }
        match self.env.decls().get(&n).map(|d| &d.kind) {
            Some(Kind::Definition { .. }) => Class::Definition,
            Some(Kind::Recursor { .. }) => Class::Recursor,
            Some(Kind::Constructor { .. }) => Class::Constructor,
            Some(Kind::Inductive { .. }) => Class::Inductive,
            Some(Kind::Quot(kind)) => match kind.as_str() {
                "lift" => Class::QuotLift,
                "ind" => Class::QuotInd,
                "ctor" => Class::QuotMk,
                _ => Class::Opaque,
            },
            _ => Class::Opaque,
        }
    }

    fn spine(self, v: V) -> (Head, u32) {
        match self.val(v) {
            Val::Neutral(h, sp) => (h, sp),
            _ => unreachable!("spine of a non-neutral value"),
        }
    }

    #[inline(always)]
    fn spine_len(self, sp: u32) -> u32 {
        self.s.spines[sp as usize].len
    }

    fn identity_levels(self, params: &[Name], levels: List) -> bool {
        let levels = self.levels(levels);
        if params.len() != levels.len() {
            return false;
        }
        for (&p, &l) in params.iter().zip(levels) {
            if !matches!(self.s.u.levels[l as usize], Univ::Param(q) if q == p) {
                return false;
            }
        }
        true
    }

    #[inline(always)]
    fn args(self, sp: u32) -> &'v [V] {
        let s = self.s.spines[sp as usize];
        &self.s.spine_args[s.start as usize..s.end()]
    }

    #[inline(always)]
    fn lookup(self, env: EnvId, mut i: u32) -> Result<V> {
        let envs = &self.s.envs;
        let mut node = envs[env.0 as usize];
        if i >= node.len {
            return Err("loose bound variable".into());
        }
        if i == 0 && node.frame_start == NONE {
            return Ok(node.value);
        }
        if i >= 4 && node.frame_start == NONE {
            let base = envs[node.base.0 as usize];
            let run = node.len - base.len;
            if i >= run {
                i -= run;
                node = base;
            }
        }
        loop {
            if node.frame_start != NONE {
                if is_dense_frame(node.frame_start) {
                    let start = node.frame_start & !DENSE_FRAME;
                    return Ok(self.s.frame_values[(start + i) as usize]);
                }
                if i >= 64 {
                    let width = node.len - envs[node.parent.0 as usize].len;
                    if i < width {
                        return Err("variable outside its pruned environment".into());
                    }
                    i -= width;
                    node = envs[node.parent.0 as usize];
                    continue;
                }
                if node.presence & (1 << i) == 0 {
                    return Err("variable outside its pruned environment".into());
                }
                let below = node.presence & ((1u64 << i) - 1);
                return Ok(self.s.frame_values[(node.frame_start + below.count_ones()) as usize]);
            }
            if i == 0 {
                return Ok(node.value);
            }
            i -= 1;
            node = envs[node.parent.0 as usize];
        }
    }

    /// Whether environments `e1` and `e2` (already known to share `subst`)
    /// assign identical values to all variables in `bits`, preserving `lookup`
    /// errors on out-of-bounds or pruned indices.
    #[inline]
    fn env_agree(self, mut e1: EnvId, mut e2: EnvId, mut bits: u64) -> Result<bool> {
        if e1 == e2 {
            return Ok(true);
        }
        let envs = &self.s.envs;
        let n1 = envs[e1.0 as usize];
        let n2 = envs[e2.0 as usize];
        let needed = 64 - bits.leading_zeros();
        if needed <= n1.len && needed <= n2.len && n1.frame_start == NONE && n2.frame_start == NONE
        {
            let mut c1 = n1;
            let mut c2 = n2;
            while bits != 0 {
                if bits & 1 != 0 && c1.value != c2.value {
                    return Ok(false);
                }
                bits >>= 1;
                if bits == 0 {
                    return Ok(true);
                }
                e1 = c1.parent;
                e2 = c2.parent;
                if e1 == e2 {
                    return Ok(true);
                }
                c1 = envs[e1.0 as usize];
                c2 = envs[e2.0 as usize];
                if c1.frame_start != NONE || c2.frame_start != NONE {
                    break;
                }
            }
            if bits == 0 {
                return Ok(true);
            }
        }
        while bits != 0 {
            let i = bits.trailing_zeros();
            if self.lookup(e1, i)? != self.lookup(e2, i)? {
                return Ok(false);
            }
            bits &= bits - 1;
        }
        Ok(true)
    }

    #[inline(always)]
    fn meta(self, e: Expr) -> Meta {
        match self.meta.get(e as usize) {
            Some(&m) => m,
            None => self.t.meta[e as usize],
        }
    }

    /// The loose bound variables of `e`, as a bit set (or `ALL_VARIABLES`).
    #[inline]
    fn mask(self, e: Expr) -> u64 {
        self.meta(e).mask()
    }

    #[inline(always)]
    fn node(self, e: Expr) -> &'v Node {
        match self.nodes.get(e as usize) {
            Some(n) => n,
            None => &self.t.nodes[e as usize],
        }
    }

    /// The universe arguments of constant `e`.
    fn universe_args(self, e: Expr) -> SmallVec<[Level; 4]> {
        let Node::Const(_, us) = self.node(e) else {
            unreachable!("universe arguments of a non-constant")
        };
        SmallVec::from_slice(us)
    }

    /// Whether `e` mentions a local.
    #[inline]
    fn has_free(self, e: Expr) -> bool {
        self.free(e) > 0
    }

    #[inline]
    fn free(self, e: Expr) -> u32 {
        self.meta(e).free
    }

    #[inline]
    fn polymorphic(self, e: Expr) -> bool {
        self.meta(e).polymorphic
    }

    /// The head of an application and its arguments, last to first: in
    /// `buf` when there are at most `SPINE`, otherwise in `spill`.
    #[inline(always)]
    fn peel_apps<'b>(
        self,
        mut e: Expr,
        buf: &'b mut [Expr; SPINE],
        spill: &'b mut Vec<Expr>,
    ) -> (Expr, &'b [Expr]) {
        let mut n = 0;
        while let Node::App(f, a) = *self.node(e) {
            if n == SPINE {
                spill.extend_from_slice(buf);
                while let Node::App(f, a) = *self.node(e) {
                    spill.push(a);
                    e = f;
                }
                return (e, spill);
            }
            buf[n] = a;
            n += 1;
            e = f;
        }
        (e, &buf[..n])
    }

    fn root_of(self, env: EnvId) -> EnvId {
        match self.s.envs[env.0 as usize].subst {
            NONE => ROOT,
            s => self.s.substs[s as usize].root,
        }
    }

    fn is_pi(self, v: V) -> bool {
        matches!(self.val(v), Val::Pi(..) | Val::LamType(..))
    }

    fn reducible(self, mut v: V) -> bool {
        loop {
            match self.val(v) {
                Val::Neutral(Head::Const(_, _, c), _) => {
                    return matches!(
                        c,
                        Class::Definition | Class::Recursor | Class::QuotLift | Class::QuotInd
                    );
                }
                Val::Neutral(Head::Local(id), _) => {
                    return self.s.locals[id as usize].value.is_some();
                }
                Val::Neutral(Head::Proj(_, _, s), _) => v = s,
                _ => return false,
            }
        }
    }

    fn is_constructor(self, v: V) -> bool {
        matches!(
            self.val(v),
            Val::Neutral(Head::Const(_, _, Class::Constructor), _)
        )
    }

    fn is_definition(self, v: V) -> bool {
        matches!(
            self.val(v),
            Val::Neutral(Head::Const(_, _, Class::Definition), _)
        )
    }

    /// Whether `v` is an application of a recursor or a quotient eliminator.
    fn is_eliminator(self, v: V) -> bool {
        matches!(
            self.val(v),
            Val::Neutral(
                Head::Const(_, _, Class::Recursor | Class::QuotLift | Class::QuotInd),
                _
            )
        )
    }

    /// Whether `v` is a let-bound local or a projection out of a reducible term,
    /// which reduce before any comparison of heads.
    fn reduces_first(self, v: V) -> bool {
        match self.val(v) {
            Val::Neutral(Head::Local(_), _) => self.reducible(v),
            Val::Neutral(Head::Proj(_, _, s), _) => self.reducible(s),
            _ => false,
        }
    }

    /// Whether `v` is a sort or a function type.
    fn is_type(self, v: V) -> bool {
        matches!(self.val(v), Val::Sort(_) | Val::Pi(..) | Val::LamType(..))
    }

    /// Whether `v` is a sort, a function type or a literal, none of which
    /// is a proof.
    fn is_type_or_literal(self, v: V) -> bool {
        matches!(
            self.val(v),
            Val::Sort(_) | Val::Pi(..) | Val::LamType(..) | Val::Nat(_) | Val::Str(_)
        )
    }

    /// Pushes the arguments of spine `sp`.
    fn push_spine_args(self, sp: u32, todo: &mut Vec<(V, bool)>) {
        for &a in self.args(sp) {
            todo.push((a, false));
        }
    }

    /// Pushes the values `env` holds.
    fn push_env_values(self, mut e: EnvId, todo: &mut Vec<(V, bool)>) {
        while self.s.envs[e.0 as usize].len > 0 {
            let node = self.s.envs[e.0 as usize];
            if node.frame_start != NONE {
                if is_dense_frame(node.frame_start) {
                    let start = (node.frame_start & !DENSE_FRAME) as usize;
                    let len = node.len as usize;
                    for &value in &self.s.frame_values[start..start + len] {
                        todo.push((value, false));
                    }
                    break;
                }
                self.push_closed_frame(node.frame_start, node.presence, todo);
            } else {
                todo.push((node.value, false));
            }
            e = node.parent;
        }
    }

    /// Pushes the captured values of one compact environment frame.
    fn push_closed_frame(self, start: u32, mask: u64, todo: &mut Vec<(V, bool)>) {
        let start = start as usize;
        let len = mask.count_ones() as usize;
        for value in &self.s.frame_values[start..start + len] {
            todo.push((*value, false));
        }
    }

    #[inline(always)]
    fn nonrec_structure(self, n: Name) -> bool {
        if let Some(meta) = self.env.checking_cache().and_then(|c| c.decl_meta.as_deref()) {
            return meta.get(n as usize).is_some_and(|m| m.flags & 2 != 0);
        }
        matches!(&self.env.decls().get(&n).map(|d| &d.kind),
            Some(Kind::Inductive { indices: 0, ctors, recursive: false, .. }) if ctors.len() == 1)
    }

    #[inline(always)]
    fn delta_rank(self, v: V) -> (u8, u32) {
        let Val::Neutral(Head::Const(n, _, Class::Definition), _) = self.val(v) else {
            return (0, 0);
        };
        if let Some(meta) = self.env.checking_cache().and_then(|c| c.decl_meta.as_deref()) {
            let m = meta[n as usize];
            return ((m.flags >> 2) & 3, m.height);
        }
        match self.env.decls().get(&n).map(|d| &d.kind) {
            Some(Kind::Definition { hints, .. }) => match hints {
                Hints::Abbrev => (2, 0),
                Hints::Opaque => (0, 0),
                Hints::Regular(h) => (1, *h),
            },
            _ => (0, 0),
        }
    }

    /// Whether `a` is `eagerReduce _ x`.
    fn is_eager_argument(self, a: Expr) -> bool {
        let Node::App(f, _) = *self.node(a) else {
            return false;
        };
        let Node::App(head, _) = *self.node(f) else {
            return false;
        };
        matches!(*self.node(head), Node::Const(n, _) if Some(n) == self.known.eager_reduce)
    }

    /// Whether `v` is a nonzero literal or `Nat.succ` applied to one argument.
    fn has_nat_predecessor(self, v: V) -> bool {
        match self.val(v) {
            Val::Nat(i) => !self.s.nats[i as usize].is_zero(),
            Val::Neutral(Head::Const(c, _, Class::Constructor), sp) => {
                Some(c) == self.known.nat_succ && self.spine_len(sp) == 1
            }
            _ => false,
        }
    }

    fn nat_zero(self, v: V) -> bool {
        match self.val(v) {
            Val::Nat(i) => self.s.nats[i as usize].is_zero(),
            Val::Neutral(Head::Const(c, _, Class::Constructor), 0) => {
                Some(c) == self.known.nat_zero
            }
            _ => false,
        }
    }
}

impl<'a> Engine<'a> {
    /// An engine owning the term storage `t` and the store `s`, checking
    /// under universe parameters `params`, with no locals, resolving spellings
    /// in `context` (in `env` without one). `nodes` and `meta` are the frozen
    /// prefix of `t`, read directly.
    pub(crate) fn new(
        t: Terms,
        nodes: Option<&'a crate::storage::Base<Node>>,
        meta: Option<&'a crate::storage::Base<Meta>>,
        env: &'a Environment,
        context: &'a crate::synthetic::Context,
        mut s: Store,
        params: Vec<Name>,
        unsafe_: bool,
        partial: bool,
    ) -> Self {
        let scope = if s.last_scope.3 != 0
            && s.last_scope.1 == unsafe_
            && s.last_scope.2 == partial
            && s.last_scope.0 == params
        {
            s.last_scope.3
        } else {
            let next = id(s.scopes.len()) + 1;
            let scope = *s
                .scopes
                .entry((params.clone(), unsafe_, partial))
                .or_insert(next);
            s.last_scope.0.clear();
            s.last_scope.0.extend_from_slice(&params);
            s.last_scope.1 = unsafe_;
            s.last_scope.2 = partial;
            s.last_scope.3 = scope;
            scope
        };
        let known = Known::new(env, context);
        // A native verdict holds only for the resolution of the engine-known names it was checked with.
        s.keep_verdicts_for(known);
        Self {
            #[cfg(debug_assertions)]
            frozen_len: nodes.map_or(usize::MAX, |b| b.len()),
            nodes: nodes.map_or(&[], |b| b.contiguous()),
            meta: meta.map_or(&[], |b| b.contiguous()),
            t,
            env,
            context,
            admission: reduction::Admission::new(s.vals.len()),
            s,
            params,
            locals: Vec::new(),
            local_binders: Vec::new(),
            local_infer: Table::default(),
            local_eval: Table::default(),
            local_values: Vec::new(),
            scope,
            unsafe_,
            known,
            string_expansion_supported: None,
            eager: false,
            native: Native::Recorded,
            wanted: None,
            d: 0,
            depth: 0,
            depth_limit: DEPTH_LIMIT,
            budget: crate::limits::Budget::unlimited(),
            in_whnf: false,
            first_trial_env: NONE,
            trial_evals: Vec::new(),
            probe: None,
            aborted: false,
        }
    }

    /// An engine owning the term storage `t` with a fresh store, checking closed terms without universe parameters
    /// and with binary Nat operations never computing natively, within `heartbeats` and nesting depth `depth`: the
    /// engine that checks the schemas authorizing native arithmetic (`native`).
    pub(crate) fn without_native(
        t: Terms,
        env: &'a Environment,
        context: &'a crate::synthetic::Context,
        heartbeats: u64,
        depth: u32,
    ) -> Self {
        let mut en = Self::new(t, None, None, env, context, Store::default(), Vec::new(), false, false);
        en.native = Native::Off;
        en.budget = crate::limits::Budget::fixed(heartbeats);
        en.depth_limit = depth;
        en
    }

    /// Make a missing native verdict stop the check ([`Native::OnDemand`]).
    pub(crate) fn native_on_demand(&mut self) {
        self.native = Native::OnDemand;
    }

    /// The operation whose missing verdict stopped the check, which its owner authorizes (`native::authorized`)
    /// before checking again.
    pub(crate) fn wanted(&self) -> Option<Name> {
        self.wanted
    }

    pub(crate) fn limit_recursion(&mut self, max_rec_depth: u32) {
        self.depth_limit = crate::limits::recursion_limit(max_rec_depth, DEPTH_LIMIT);
    }

    pub(crate) fn locals(&self) -> &[(Expr, Option<Expr>)] {
        &self.locals
    }

    pub(crate) fn initialize_locals(&mut self, locals: Vec<(Expr, Option<Expr>)>) {
        assert!(self.locals.is_empty());
        self.locals = locals;
    }

    pub(crate) fn push_local(&mut self, ty: Expr, value: Option<Expr>) -> u32 {
        let index =
            u32::try_from(self.locals.len()).expect("local context exhausted its index type");
        self.locals.push((ty, value));
        index
    }

    /// The term storage and the store, handed back to their owner.
    pub(crate) fn into_parts(self) -> (Terms, Store) {
        (self.t, self.s)
    }

    // ------------------------------------------------------------ plumbing

    #[inline(always)]
    fn view(&self) -> View<'_, 'a> {
        View {
            t: &self.t,
            s: &self.s,
            nodes: self.nodes,
            meta: self.meta,
            env: self.env,
            context: self.context,
            known: &self.known,
        }
    }

    fn guarded<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        self.depth += 1;
        if self.depth > self.depth_limit {
            self.depth -= 1;
            return Err(Error::Unsupported(crate::error::Diagnostic::resource(
                KernelException::DeepRecursion,
                "recursion depth limit exceeded",
            ))
            .into());
        }
        let r = f(self);
        self.depth -= 1;
        r
    }

    /// Run `f` under a binder of type `dom`, with a fresh variable for it.
    fn under<T>(&mut self, dom: V, f: impl FnOnce(&mut Self, V) -> Result<T>) -> Result<T> {
        let x = self.fresh(self.d, dom);
        self.d += 1;
        let r = f(self, x);
        self.d -= 1;
        match r {
            Ok(value) => Ok(value),
            Err(failure) => Err(self.binder_failure(failure, dom)),
        }
    }

    fn push(&mut self, val: Val) -> V {
        let v = V(id(self.s.vals.len()));
        self.s.vals.push(Slot::new(val));
        v
    }

    fn list(&mut self, levels: &[Level]) -> List {
        let len = levels.len();
        if len == 0 {
            return List(0);
        }
        if len == 1 {
            let a = levels[0];
            let key = u64::from(a);
            if let Some(l) = self.s.list1.get(key) {
                return l;
            }
            let l = List(id(self.s.lists.len()));
            self.s.lists.push(levels.into());
            self.s.list1.insert(key, l);
            return l;
        }
        if len == 2 {
            let key = pack(levels[0], levels[1]);
            // `u64::MAX` is the table's empty marker: that pair goes through `list_ids`.
            if key != u64::MAX {
                if let Some(l) = self.s.list2.get(key) {
                    return l;
                }
                let l = List(id(self.s.lists.len()));
                self.s.lists.push(levels.into());
                self.s.list2.insert(key, l);
                return l;
            }
        }
        if let Some(&l) = self.s.list_ids.get(levels) {
            return l;
        }
        let l = List(id(self.s.lists.len()));
        self.s.lists.push(levels.into());
        self.s.list_ids.insert(levels.into(), l);
        l
    }

    // ------------------------------------------------------------ values

    fn sort(&mut self, l: Level) -> V {
        let key = u64::from(l);
        if let Some(v) = self.s.sorts.get(key) {
            return v;
        }
        let v = self.push(Val::Sort(l));
        self.s.sorts.insert(key, v);
        v
    }

    fn nat(&mut self, n: BigUint) -> V {
        if let Some(&v) = self.s.nat_ids.get(&n) {
            return v;
        }
        let i = id(self.s.nats.len());
        let n = Arc::new(n);
        self.s.nats.push(Arc::clone(&n));
        let v = self.push(Val::Nat(i));
        self.s.nat_ids.insert(n, v);
        v
    }

    fn fresh(&mut self, level: u32, ty: V) -> V {
        assert!(level < u32::MAX, "binder depth overflow");
        let key = pack(level, ty.0);
        match self.s.vars.probe(key) {
            Probe::Found(v) => v,
            Probe::Vacant(slot) => {
                let v = self.push(Val::Neutral(Head::Var(level, ty), 0));
                self.s.vars.insert_at(slot, key, v);
                v
            }
        }
    }

    /// A constant as a value: a neutral with an empty spine. A constant not
    /// (yet) declared is an opaque atom; inferring its type fails.
    fn constant(&mut self, n: Name, levels: List) -> V {
        let key = pack(n, levels.0);
        if let Some(v) = self.s.heads.get(key) {
            return v;
        }
        let declared = self.env.contains_decl(n);
        let v = self.push(Val::Neutral(
            Head::Const(n, levels, self.view().class(n)),
            0,
        ));
        if declared {
            self.s.heads.insert(key, v);
        }
        v
    }

    fn named(&mut self, n: Name, levels: &[Level]) -> V {
        let l = self.list(levels);
        self.constant(n, l)
    }

    fn neutral_apply_slice(&mut self, head: Head, prefix_sp: u32, extra: &[V]) -> V {
        let ps = self.s.spines[prefix_sp as usize];
        let pstart = ps.start as usize;
        let plen = ps.len as usize;
        let total = plen.checked_add(extra.len()).expect("spine length overflow");
        let hash = neu_hash_parts(head, &self.s.spine_args[pstart..pstart + plen], extra);
        let vals = &self.s.vals;
        let spines = &self.s.spines;
        let spine_args = &self.s.spine_args;
        let slot = match self.s.neus.probe(
            hash,
            |id| {
                let Val::Neutral(h, sp) = vals[id.0 as usize].val else {
                    return false;
                };
                if h != head {
                    return false;
                }
                let s = spines[sp as usize];
                if s.len as usize != total {
                    return false;
                }
                let stored = &spine_args[s.start as usize..s.end()];
                let prefix = &spine_args[pstart..pstart + plen];
                stored[..plen] == *prefix && stored[plen..] == *extra
            },
            |id| neu_hash_of(vals, spines, spine_args, id),
        ) {
            Probe::Found(v) => return v,
            Probe::Vacant(slot) => slot,
        };
        let sp = if total == 0 {
            0
        } else {
            let start = id(self.s.spine_args.len());
            let len = id(total);
            assert!(start.checked_add(len).is_some(), "spine argument store exhausted");
            if plen > 0 {
                self.s.spine_args.extend_from_within(pstart..pstart + plen);
            }
            self.s.spine_args.extend_from_slice(extra);
            let sp = id(self.s.spines.len());
            self.s.spines.push(Spine { start, len });
            sp
        };
        let v = self.push(Val::Neutral(head, sp));
        self.s.neus.insert_at(slot, hash, v);
        v
    }

    #[inline(always)]
    fn neutral_apply(&mut self, f: V, a: V) -> V {
        let (head, sp) = self.view().spine(f);
        self.neutral_apply_slice(head, sp, &[a])
    }

    #[inline(always)]
    fn neutral_proj(&mut self, s: V, n: Name, i: u32) -> V {
        self.neutral_apply_slice(Head::Proj(n, i, s), 0, &[])
    }

    /// The value at the head of a spine.
    #[allow(dead_code)]
    fn head_value(&mut self, h: Head) -> V {
        match h {
            Head::Var(level, ty) => self.fresh(level, ty),
            Head::Local(id) => self.s.locals[id as usize].head,
            Head::Proj(n, i, s) => self.neutral_proj(s, n, i),
            Head::Const(n, l, _) => self.constant(n, l),
        }
    }

    // ------------------------------------------------------------ environments

    fn extend(&mut self, parent: EnvId, value: V) -> EnvId {
        let hash = binding_hash(parent, value);
        let envs = &self.s.envs;
        let slot = match self.s.extended.probe(
            hash,
            |id| {
                let n = &envs[id.0 as usize];
                n.parent == parent && n.value == value
            },
            |id| {
                let n = &envs[id.0 as usize];
                binding_hash(n.parent, n.value)
            },
        ) {
            Probe::Found(e) => return e,
            Probe::Vacant(slot) => slot,
        };
        let p = self.s.envs[parent.0 as usize];
        let len = p.len.checked_add(1).expect("environment length overflow");
        let base_id = if p.frame_start != NONE || p.len == 0 {
            parent
        } else {
            p.base
        };
        let base_node = self.s.envs[base_id.0 as usize];
        let run = p.len - base_node.len;
        let e = EnvId(id(self.s.envs.len()));
        if run >= 63
            && (base_node.len == 0 || is_dense_frame(base_node.frame_start))
            && self
                .s
                .frame_values
                .len()
                .saturating_add(p.len as usize + 1)
                < DENSE_FRAME as usize
        {
            // Collapse a 64-deep cons run into a flat dense frame so deep lookups stay O(1).
            let start = frame_id(self.s.frame_values.len());
            self.s.frame_values.reserve(p.len as usize + 1);
            self.s.frame_values.push(value);
            let mut cur = parent;
            for _ in 0..run {
                let n = self.s.envs[cur.0 as usize];
                self.s.frame_values.push(n.value);
                cur = n.parent;
            }
            if base_node.len > 0 {
                let bstart = (base_node.frame_start & !DENSE_FRAME) as usize;
                let blen = base_node.len as usize;
                self.s.frame_values.extend_from_within(bstart..bstart + blen);
            }
            self.s.envs.push(EnvNode {
                parent,
                value,
                len,
                subst: p.subst,
                frame_start: start | DENSE_FRAME,
                base: e,
                presence: ALL_VARIABLES,
                pruned: ROOT,
                pruned_before: ROOT,
            });
        } else {
            self.s.envs.push(EnvNode {
                parent,
                value,
                len,
                subst: p.subst,
                frame_start: NONE,
                base: base_id,
                presence: (p.presence << 1) | 1,
                pruned: ROOT,
                pruned_before: ROOT,
            });
        }
        self.s.extended.insert_at(slot, hash, e);
        e
    }

    /// An evaluation environment canonicalized by the variables `e` mentions,
    /// with the same universe substitution and values at those indices.
    #[cfg(test)]
    #[inline]
    fn key_env(&mut self, env: EnvId, e: Expr) -> Result<EnvId> {
        use crate::scope_backend::KeySupport;
        let (support, mask) = self.view().meta(e).key_support();
        match support {
            KeySupport::Closed => Ok(self.view().root_of(env)),
            KeySupport::Masked => self.masked_key(env, mask),
            KeySupport::Sparse => self.sparse_key(env, e),
        }
    }

    /// Canonicalize an environment on an exact set of indices below 64.
    #[inline]
    fn masked_key(&mut self, env: EnvId, m: u64) -> Result<EnvId> {
        let node = self.s.envs[env.0 as usize];
        if m == node.presence && node.len <= 64 && !is_dense_frame(node.frame_start) {
            return Ok(env);
        }
        if node.pruned != ROOT && self.s.envs[node.pruned.0 as usize].presence == m {
            return Ok(node.pruned);
        }
        if node.pruned_before != ROOT && self.s.envs[node.pruned_before.0 as usize].presence == m {
            return Ok(node.pruned_before);
        }
        self.prune(env, m)
    }

    /// Cache exact loose-variable sets by postorder traversal of the term DAG.
    fn exact_vars(&mut self, e: Expr) {
        if self.s.exact_vars.contains_key(&e) {
            return;
        }
        let mut todo = vec![(e, false)];
        while let Some((e, ready)) = todo.pop() {
            if self.s.exact_vars.contains_key(&e) {
                continue;
            }
            let mut bits = self.view().mask(e);
            let mut vars = Vec::new();
            if bits != ALL_VARIABLES {
                while bits != 0 {
                    vars.push(bits.trailing_zeros());
                    bits &= bits - 1;
                }
            } else if !ready {
                todo.push((e, true));
                match *self.view().node(e) {
                    Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => {
                        todo.push((b, false));
                        todo.push((a, false));
                    }
                    Node::Let(a, v, b) => {
                        todo.push((b, false));
                        todo.push((v, false));
                        todo.push((a, false));
                    }
                    Node::Proj(_, _, a) => todo.push((a, false)),
                    _ => {}
                }
                continue;
            } else {
                match *self.view().node(e) {
                    Node::Bound(i) => vars.push(i),
                    Node::App(a, b) => {
                        let a = self.s.exact_vars.get(&a).expect("cached variable set");
                        let b = self.s.exact_vars.get(&b).expect("cached variable set");
                        vars = a.clone();
                        union_vars(&mut vars, b, 0);
                    }
                    Node::Lam(a, b) | Node::Pi(a, b) => {
                        let a = self.s.exact_vars.get(&a).expect("cached variable set");
                        let b = self.s.exact_vars.get(&b).expect("cached variable set");
                        vars = a.clone();
                        union_vars(&mut vars, b, 1);
                    }
                    Node::Let(a, v, b) => {
                        let a = self.s.exact_vars.get(&a).expect("cached variable set");
                        let v = self.s.exact_vars.get(&v).expect("cached variable set");
                        let b = self.s.exact_vars.get(&b).expect("cached variable set");
                        vars = a.clone();
                        union_vars(&mut vars, v, 0);
                        union_vars(&mut vars, b, 1);
                    }
                    Node::Proj(_, _, a) => {
                        vars = self
                            .s
                            .exact_vars
                            .get(&a)
                            .expect("cached variable set")
                            .clone()
                    }
                    _ => {}
                }
            }
            self.s.sparse_bytes += vars.len() * std::mem::size_of::<u32>();
            self.s.exact_vars.insert(e, vars);
        }
    }

    /// Canonicalize environments by the exact support of a term's saturated mask.
    #[inline(never)]
    fn sparse_key(&mut self, env: EnvId, e: Expr) -> Result<EnvId> {
        let cache_key = pack(env.0, e);
        if let Some(key) = self.s.sparse_keys.get(cache_key) {
            return Ok(key);
        }
        self.exact_vars(e);
        let vars = self.s.exact_vars.get(&e).expect("cached variable set");
        if self.view().meta(e).short_bound() <= 64 {
            let mut mask = 0;
            let mut i = 0;
            while i < vars.len() {
                mask |= 1u64 << vars[i];
                i += 1;
            }
            let canonical = self.masked_key(env, mask)?;
            self.s.sparse_keys.insert(cache_key, canonical);
            return Ok(canonical);
        }
        if !vars.is_empty() && vars[vars.len() - 1] >= self.s.envs[env.0 as usize].len {
            return Err("loose bound variable".into());
        }
        if vars.len() == self.s.envs[env.0 as usize].len as usize {
            self.complete_env(env)?;
            self.s.sparse_keys.insert(cache_key, env);
            return Ok(env);
        }
        let mut values = Vec::with_capacity(vars.len());
        let (mut i, mut offset, mut cursor) = (0, 0, env);
        while i < vars.len() {
            let index = vars[i];
            let mut node = self.s.envs[cursor.0 as usize];
            while offset < index {
                let width = if node.frame_start == NONE {
                    1
                } else if is_dense_frame(node.frame_start) {
                    node.len
                } else {
                    node.len - self.s.envs[node.parent.0 as usize].len
                };
                if index - offset < width {
                    break;
                }
                cursor = node.parent;
                node = self.s.envs[cursor.0 as usize];
                offset += width;
            }
            let value = if node.frame_start == NONE {
                node.value
            } else if is_dense_frame(node.frame_start) {
                let relative = index - offset;
                if relative >= node.len {
                    return Err("loose bound variable".into());
                }
                let start = node.frame_start & !DENSE_FRAME;
                self.s.frame_values[(start + relative) as usize]
            } else {
                let relative = index - offset;
                if relative >= 64 || node.presence & (1 << relative) == 0 {
                    return Err("variable outside its pruned environment".into());
                }
                let below = node.presence & ((1u64 << relative) - 1);
                self.s.frame_values[(node.frame_start + below.count_ones()) as usize]
            };
            values.push((index, value));
            i += 1;
        }
        let subst = self.s.envs[env.0 as usize].subst;
        let key = (subst, values);
        let canonical = match self.s.sparse_envs.get(&key) {
            Some(&canonical) => canonical,
            None => {
                self.s.sparse_bytes += key.1.len() * std::mem::size_of::<(u32, V)>();
                let canonical = self.prune_sparse(env, &key.1);
                self.s.sparse_envs.insert(key, canonical);
                canonical
            }
        };
        self.s.sparse_keys.insert(cache_key, canonical);
        Ok(canonical)
    }

    /// Retain exactly the sparse key's cells, in chained 64-index frames.
    /// Empty ranges occupy one frame regardless of their length.
    fn prune_sparse(&mut self, env: EnvId, values: &[(u32, V)]) -> EnvId {
        let len = values.last().expect("nonempty sparse support").0 + 1;
        let subst = self.s.envs[env.0 as usize].subst;
        let mut parent = self.view().root_of(env);
        let mut end = values.len();
        let mut base = len;
        while end > 0 {
            base = values[end - 1].0 & !63;
            let mut first = end - 1;
            while first > 0 && values[first - 1].0 >= base {
                first -= 1;
            }
            let start = frame_id(self.s.frame_values.len());
            let mut mask = 0;
            let mut i = first;
            while i < end {
                mask |= 1u64 << (values[i].0 - base);
                self.s.frame_values.push(values[i].1);
                i += 1;
            }
            parent = self.sparse_frame(parent, len - base, subst, mask, start);
            end = first;
        }
        if base > 0 {
            parent = self.sparse_frame(parent, len, subst, 0, frame_id(self.s.frame_values.len()));
        }
        parent
    }

    /// A frame's parent starts after the difference in environment lengths.
    fn sparse_frame(
        &mut self,
        parent: EnvId,
        len: u32,
        subst: u32,
        mask: u64,
        start: u32,
    ) -> EnvId {
        let env = EnvId(id(self.s.envs.len()));
        self.s.envs.push(EnvNode {
            parent,
            value: V(0),
            len,
            subst,
            frame_start: start,
            base: env,
            presence: mask,
            pruned: ROOT,
            pruned_before: ROOT,
        });
        env
    }

    /// Validate and memoize that an environment has no missing variables.
    fn complete_env(&mut self, mut env: EnvId) -> Result<()> {
        let mut todo = Vec::new();
        while self.s.complete_envs.get(u64::from(env.0)).is_none() {
            let node = self.s.envs[env.0 as usize];
            todo.push(env);
            if node.len == 0 {
                break;
            }
            if node.frame_start != NONE {
                if is_dense_frame(node.frame_start) {
                    break;
                }
                let width = node.len - self.s.envs[node.parent.0 as usize].len;
                if width > 64 {
                    return Err("variable outside its pruned environment".into());
                }
                let mask = if width == 64 {
                    u64::MAX
                } else {
                    (1u64 << width) - 1
                };
                if node.presence != mask {
                    return Err("variable outside its pruned environment".into());
                }
            }
            env = node.parent;
        }
        while let Some(env) = todo.pop() {
            self.s.complete_envs.insert(u64::from(env.0), ());
        }
        Ok(())
    }

    /// Intern a pruned frame holding `captured` values for `(subst, m)`.
    #[inline]
    fn intern_frame(&mut self, subst: u32, m: u64, captured: &[V]) -> EnvId {
        let hash = frame_hash(subst, m, captured);
        let envs = &self.s.envs;
        let values = &self.s.frame_values;
        match self.s.frame_ids.probe(
            hash,
            |id| {
                let f = &envs[id.0 as usize];
                let old = f.frame_start as usize;
                f.subst == subst
                    && f.presence == m
                    && values[old..old + captured.len()] == *captured
            },
            |id| {
                let f = &envs[id.0 as usize];
                let old = f.frame_start as usize;
                let end = old + f.presence.count_ones() as usize;
                frame_hash(f.subst, f.presence, &values[old..end])
            },
        ) {
            Probe::Found(f) => f,
            Probe::Vacant(slot) => {
                let start = frame_id(self.s.frame_values.len());
                self.s.frame_values.extend_from_slice(captured);
                let f = EnvId(id(self.s.envs.len()));
                self.s.envs.push(EnvNode {
                    parent: ROOT,
                    value: V(0),
                    len: 64 - m.leading_zeros(),
                    subst,
                    frame_start: start,
                    base: f,
                    presence: m,
                    pruned: ROOT,
                    pruned_before: ROOT,
                });
                self.s.frame_ids.insert_at(slot, hash, f);
                f
            }
        }
    }

    /// The environment of just the variables of `m` in `env`, shared by
    /// every environment that gives them the same values.
    #[inline(never)]
    fn prune(&mut self, env: EnvId, m: u64) -> Result<EnvId> {
        let node = self.s.envs[env.0 as usize];
        if 64 - m.leading_zeros() > node.len {
            return Err("loose bound variable".into());
        }
        let f = if m == 0 {
            self.intern_frame(node.subst, 0, &[])
        } else {
            let m1 = m & (m - 1);
            if m1 == 0 {
                let v = self.view().lookup(env, m.trailing_zeros())?;
                self.intern_frame(node.subst, m, &[v])
            } else if m1 & (m1 - 1) == 0 {
                let v0 = self.view().lookup(env, m.trailing_zeros())?;
                let v1 = self.view().lookup(env, m1.trailing_zeros())?;
                self.intern_frame(node.subst, m, &[v0, v1])
            } else {
                let mut stack = [UNUSED; 64];
                let n = self.collect_values_slice(env, m, &mut stack)?;
                self.intern_frame(node.subst, m, &stack[..n])
            }
        };
        let node = &mut self.s.envs[env.0 as usize];
        node.pruned_before = node.pruned;
        node.pruned = f;
        Ok(f)
    }

    /// Collect the values of the variables of `m` in `env` into `out`,
    /// in increasing order, skipping cons-runs directly to their base frame.
    fn collect_values_slice(&self, env: EnvId, m: u64, out: &mut [V; 64]) -> Result<usize> {
        let envs = &self.s.envs;
        let frame_values = &self.s.frame_values;
        let mut bits = m;
        let mut node = envs[env.0 as usize];
        let mut count = 0usize;
        while bits != 0 {
            if node.frame_start != NONE {
                if is_dense_frame(node.frame_start) {
                    let start = (node.frame_start & !DENSE_FRAME) as usize;
                    while bits != 0 {
                        let idx = bits.trailing_zeros();
                        if idx >= node.len {
                            return Err("loose bound variable".into());
                        }
                        out[count] = frame_values[start + idx as usize];
                        count += 1;
                        bits &= bits - 1;
                    }
                    break;
                }
                let start = node.frame_start as usize;
                if bits & !node.presence != 0 {
                    return Err("variable outside its pruned environment".into());
                }
                if bits == node.presence {
                    let n = node.presence.count_ones() as usize;
                    out[count..count + n].copy_from_slice(&frame_values[start..start + n]);
                    count += n;
                } else {
                    let mask = node.presence;
                    while bits != 0 {
                        let below = mask & ((1u64 << bits.trailing_zeros()) - 1);
                        out[count] = frame_values[start + below.count_ones() as usize];
                        count += 1;
                        bits &= bits - 1;
                    }
                }
                break;
            }
            if bits & 1 != 0 {
                out[count] = node.value;
                count += 1;
                bits >>= 1;
                node = envs[node.parent.0 as usize];
                continue;
            }
            let run = node.len - envs[node.base.0 as usize].len;
            let tz = bits.trailing_zeros();
            if tz >= run {
                bits >>= run;
                node = envs[node.base.0 as usize];
            } else {
                bits >>= 1;
                node = envs[node.parent.0 as usize];
            }
        }
        Ok(count)
    }

    /// The root environment of constant `n`'s universe substitution.
    fn subst_root(&mut self, n: Name, levels: List) -> Result<EnvId> {
        let d = self.view().decl(n)?;
        if self.view().identity_levels(&d.params, levels) {
            return Ok(ROOT);
        }
        let key = pack(n, levels.0);
        if let Some(s) = self.s.subst_ids.get(key) {
            return Ok(self.s.substs[s as usize].root);
        }
        let s = id(self.s.substs.len());
        let root = EnvId(id(self.s.envs.len()));
        self.s.envs.push(EnvNode {
            parent: root,
            value: V(0),
            len: 0,
            subst: s,
            frame_start: NONE,
            base: root,
            presence: 0,
            pruned: ROOT,
            pruned_before: ROOT,
        });
        self.s.substs.push(Subst {
            params: d.params.clone().into(),
            levels,
            root,
        });
        self.s.subst_ids.insert(key, s);
        Ok(root)
    }

    fn subst_level(&mut self, env: EnvId, l: Level) -> Level {
        let s = self.s.envs[env.0 as usize].subst;
        if s == NONE {
            return l;
        }
        let key = pack(s, l);
        if let Some(r) = self.s.subst_levels.get(key) {
            return r;
        }
        let subst = &self.s.substs[s as usize];
        let levels = &self.s.lists[subst.levels.0 as usize];
        let r = if subst.params.len() == levels.len() {
            self.s.u.subst_level(l, &subst.params, levels)
        } else {
            l
        };
        self.s.subst_levels.insert(key, r);
        r
    }

    fn subst_list(&mut self, env: EnvId, list: List) -> List {
        let s = self.s.envs[env.0 as usize].subst;
        if s == NONE || list.0 == 0 {
            return list;
        }
        let key = pack(s, list.0);
        if let Some(r) = self.s.subst_lists.get(key) {
            return r;
        }
        let len = self.s.lists[list.0 as usize].len();
        let mut substituted = SmallVec::<[Level; 4]>::with_capacity(len);
        for i in 0..len {
            let l = self.s.lists[list.0 as usize][i];
            substituted.push(self.subst_level(env, l));
        }
        let r = self.list(&substituted);
        self.s.subst_lists.insert(key, r);
        r
    }

    /// A level of the term storage as a level of the store.
    fn import_level(&mut self, l: Level) -> Level {
        let key = u64::from(l);
        if let Some(r) = self.s.imported.get(key) {
            return r;
        }
        let node = match self.t.u.levels[l as usize] {
            Univ::Zero => Univ::Zero,
            Univ::Param(p) => Univ::Param(p),
            Univ::Succ(a) => Univ::Succ(self.import_level(a)),
            Univ::Max(a, b) => Univ::Max(self.import_level(a), self.import_level(b)),
            Univ::IMax(a, b) => Univ::IMax(self.import_level(a), self.import_level(b)),
        };
        let r = self.s.u.level(node);
        // Only the frozen levels keep their meaning in later term snapshots.
        if (l as usize) < self.t.u.levels.base_len() {
            self.s.imported.insert(key, r);
        }
        r
    }

    /// A level of the store as a level of the term storage.
    pub(crate) fn export_level(&mut self, l: Level) -> Level {
        let node = match self.s.u.levels[l as usize] {
            Univ::Zero => Univ::Zero,
            Univ::Param(p) => Univ::Param(p),
            Univ::Succ(a) => Univ::Succ(self.export_level(a)),
            Univ::Max(a, b) => Univ::Max(self.export_level(a), self.export_level(b)),
            Univ::IMax(a, b) => Univ::IMax(self.export_level(a), self.export_level(b)),
        };
        self.t.level(node)
    }

    fn const_levels(&mut self, e: Expr) -> List {
        let key = u64::from(e);
        if let Some(l) = self.s.const_lists.get(key) {
            return l;
        }
        let us = self.view().universe_args(e);
        if us.is_empty() {
            return List(0);
        }
        let mut levels = SmallVec::<[Level; 4]>::with_capacity(us.len());
        for &l in &us {
            levels.push(self.import_level(l));
        }
        let l = self.list(&levels);
        if (e as usize) < self.t.nodes.base_len() {
            self.s.const_lists.insert(key, l);
        }
        l
    }

    // ------------------------------------------------------------ evaluation

    #[inline(always)]
    fn eval(&mut self, env: EnvId, e: Expr) -> Result<V> {
        match *self.view().node(e) {
            Node::Bound(i) => self.view().lookup(env, i),
            Node::App(..) | Node::Lam(..) | Node::Pi(..) | Node::Let(..) | Node::Proj(..) => {
                self.eval_memo(env, e)
            }
            _ => self.eval_leaf(env, e),
        }
    }

    #[inline(never)]
    fn eval_leaf(&mut self, env: EnvId, e: Expr) -> Result<V> {
        match *self.view().node(e) {
            Node::Free(i) => self.local(i),
            Node::Sort(0) => {
                if self.s.prop_val != UNUSED {
                    return Ok(self.s.prop_val);
                }
                let v = self.sort(0);
                self.s.prop_val = v;
                Ok(v)
            }
            Node::Sort(l) => {
                let key = pack(self.s.envs[env.0 as usize].subst, e);
                if let Some(v) = self.s.consts.get(key) {
                    return Ok(v);
                }
                let l = self.import_level(l);
                let l = self.subst_level(env, l);
                let v = self.sort(l);
                if (e as usize) < self.t.nodes.base_len() {
                    self.s.consts.insert(key, v);
                }
                Ok(v)
            }
            Node::Const(n, ref us) => {
                if us.is_empty() {
                    return Ok(self.constant(n, List(0)));
                }
                let key = pack(self.s.envs[env.0 as usize].subst, e);
                if let Some(v) = self.s.consts.get(key) {
                    return Ok(v);
                }
                let levels = self.const_levels(e);
                let levels = self.subst_list(env, levels);
                let v = self.constant(n, levels);
                // Like `constant`, only declared constants of frozen terms
                // keep their value.
                if (e as usize) < self.t.nodes.base_len() && self.env.contains_decl(n) {
                    self.s.consts.insert(key, v);
                }
                Ok(v)
            }
            Node::Nat(_) | Node::Str(_) => Ok(self.literal(e)),
            _ => unreachable!("eval_leaf of a compound term"),
        }
    }

    /// Fast key environment for `eval_memo` / `infer`: preserves sparse pruning
    /// for closures (`Lam`/`Pi`) at moderate depths so unmentioned rigid captures
    /// are discarded, and for any non-complete (already pruned) environment so
    /// absent-variable checks remain exact; bypasses quadratic sparse-frame
    /// construction on complete deep `App`/`Let`/`Proj` ladders once loose-variable
    /// bounds are verified.
    #[cfg(test)]
    #[inline]
    fn fast_key_env(&mut self, env: EnvId, e: Expr) -> Result<EnvId> {
        let meta = self.view().meta(e);
        self.fast_key_env_with_meta(env, e, meta)
    }

    #[inline]
    fn fast_key_env_with_meta(&mut self, env: EnvId, e: Expr, meta: Meta) -> Result<EnvId> {
        use crate::scope_backend::KeySupport;
        let (support, mask) = meta.key_support();
        match support {
            KeySupport::Closed => Ok(self.view().root_of(env)),
            KeySupport::Masked => self.masked_key(env, mask),
            KeySupport::Sparse => {
                let node = self.s.envs[env.0 as usize];
                if meta.loose() > u64::from(node.len) {
                    return Err("loose bound variable".into());
                }
                let complete = is_dense_frame(node.frame_start)
                    || (node.frame_start == NONE && {
                        let base = self.s.envs[node.base.0 as usize];
                        base.len == 0 || is_dense_frame(base.frame_start)
                    });
                if !complete
                    || (node.len <= 128
                        && matches!(*self.view().node(e), Node::Lam(..) | Node::Pi(..)))
                {
                    self.sparse_key(env, e)
                } else {
                    Ok(env)
                }
            }
        }
    }

    /// Evaluate a compound term, memoized under the environment of just the
    /// variables it mentions.
    #[inline(never)]
    fn eval_memo(&mut self, env: EnvId, e: Expr) -> Result<V> {
        #[cfg(debug_assertions)]
        debug_assert!((e as usize) < self.frozen_len);
        let meta = self.view().meta(e);
        if meta.free > 0 {
            if meta.short_bound() != 0 {
                return self.guarded(|en| en.eval_compound(env, e));
            }
            let root = self.view().root_of(env);
            let key = pack(root.0, e);
            if let Some(v) = self.local_eval.get(key) {
                return Ok(v);
            }
            let v = self.guarded(|en| en.eval_compound(root, e))?;
            self.local_eval.insert(key, v);
            return Ok(v);
        }
        let key = self.fast_key_env_with_meta(env, e, meta)?;
        if key.0 >= self.first_trial_env {
            return self.scoped_eval(key, e);
        }
        if let Some(v) = self.s.eval.get(pack(key.0, e)) {
            return Ok(v);
        }
        let v = self.guarded(|en| en.eval_compound(key, e))?;
        self.s.eval.insert(pack(key.0, e), v);
        Ok(v)
    }

    fn literal(&mut self, e: Expr) -> V {
        #[cfg(debug_assertions)]
        debug_assert!((e as usize) < self.frozen_len);
        if let Some(&v) = self.s.literals.get(&e) {
            return v;
        }
        let v = match self.view().node(e) {
            Node::Nat(n) => {
                let n = (**n).clone();
                self.nat(n)
            }
            _ => self.push(Val::Str(e)),
        };
        self.s.literals.insert(e, v);
        v
    }

    fn local(&mut self, i: u32) -> Result<V> {
        let index = i as usize;
        if let Some(Some(v)) = self.local_values.get(index) {
            return Ok(*v);
        }
        let v = self.make_local(i)?;
        if self.local_values.len() <= index {
            self.local_values.resize(index + 1, None);
        }
        self.local_values[index] = Some(v);
        Ok(v)
    }

    fn make_local(&mut self, i: u32) -> Result<V> {
        let &(ty, value) = self
            .locals
            .get(i as usize)
            .ok_or_else(|| Error::from("unknown free variable"))?;
        let key = (self.s.context, i, ty, value);
        if let Some(&v) = self.s.local_ids.get(&key) {
            return Ok(v);
        }
        let ty = self.eval(ROOT, ty)?;
        let id = id(self.s.locals.len());
        let v = self.push(Val::Neutral(Head::Local(id), 0));
        self.s.locals.push(LocalInfo {
            index: i,
            ty,
            value,
            head: v,
        });
        self.s.local_ids.insert(key, v);
        Ok(v)
    }

    fn eval_compound(&mut self, env: EnvId, e: Expr) -> Result<V> {
        match *self.view().node(e) {
            Node::App(..) => self.eval_app(env, e),
            Node::Lam(d, b) => Ok(self.push(Val::Lam(d, env, b))),
            Node::Pi(d, b) => Ok(self.push(Val::Pi(d, env, b))),
            Node::Let(_, value, body) => self.eval_let(env, value, body),
            Node::Proj(n, i, s) => {
                let s = self.eval(env, s)?;
                self.project(s, n, i)
            }
            _ => unreachable!("eval_compound of a leaf"),
        }
    }

    fn apply(&mut self, f: V, a: V) -> Result<V> {
        match self.view().val(f) {
            Val::Lam(_, env, body) => {
                let env = self.extend(env, a);
                self.eval(env, body)
            }
            Val::Neutral(Head::Const(n, _, Class::Constructor), 0)
                if Some(n) == self.known.nat_succ && self.view().nat_value(a).is_some() =>
            {
                let n = self.view().nat_value(a).unwrap() + BigUint::one();
                Ok(self.nat(n))
            }
            Val::Neutral(head, sp) => Ok(self.neutral_apply_slice(head, sp, &[a])),
            _ => Err(self.diagnostic(DiagnosticKind::FunExpected {
                expr: DiagnosticExpr::Application(f, a),
                error: "application of a non-function".into(),
            })),
        }
    }

    #[inline]
    fn eval_app(&mut self, env: EnvId, e: Expr) -> Result<V> {
        let (mut buf, mut spill) = ([0; SPINE], Vec::new());
        let (head, args) = self.view().peel_apps(e, &mut buf, &mut spill);
        if let Node::Const(n, ref us) = *self.view().node(head) {
            let levels = if us.is_empty() {
                List(0)
            } else {
                let s = self.s.envs[env.0 as usize].subst;
                if s == NONE {
                    self.const_levels(head)
                } else {
                    let key = pack(s, head);
                    if let Some(l) = self.s.const_subst_lists.get(key) {
                        l
                    } else {
                        let base = self.const_levels(head);
                        let l = self.subst_list(env, base);
                        if (head as usize) < self.t.nodes.base_len() {
                            self.s.const_subst_lists.insert(key, l);
                        }
                        l
                    }
                }
            };
            let class = self.view().class(n);
            let h = Head::Const(n, levels, class);
            let mut i = args.len();
            if class == Class::Constructor && Some(n) == self.known.nat_succ && i > 0 {
                i -= 1;
                let a = self.eval(env, args[i])?;
                let next_num = self.view().nat_value(a).map(|num| num + BigUint::one());
                if let Some(next_num) = next_num {
                    let mut f = self.nat(next_num);
                    while i > 0 {
                        i -= 1;
                        let a = self.eval(env, args[i])?;
                        f = self.apply(f, a)?;
                    }
                    return Ok(f);
                }
                let mut vals = SmallVec::<[V; SPINE]>::with_capacity(i + 1);
                vals.push(a);
                while i > 0 {
                    i -= 1;
                    vals.push(self.eval(env, args[i])?);
                }
                return Ok(self.neutral_apply_slice(h, 0, &vals));
            }
            if i <= SPINE {
                let mut vals = [UNUSED; SPINE];
                let mut k = 0;
                while i > 0 {
                    i -= 1;
                    vals[k] = self.eval(env, args[i])?;
                    k += 1;
                }
                return Ok(self.neutral_apply_slice(h, 0, &vals[..k]));
            }
            let mut vals = Vec::with_capacity(i);
            while i > 0 {
                i -= 1;
                vals.push(self.eval(env, args[i])?);
            }
            return Ok(self.neutral_apply_slice(h, 0, &vals));
        }
        let mut f = self.eval(env, head)?;
        // The arguments are last to first.
        let mut i = args.len();
        while i > 0 {
            match self.view().val(f) {
                Val::Lam(_, lenv, body) => {
                    i -= 1;
                    let a = self.eval(env, args[i])?;
                    let lenv = self.extend(lenv, a);
                    let (lenv, body, next) = self.eval_lam_args(env, args, i, lenv, body)?;
                    i = next;
                    f = self.eval(lenv, body)?;
                }
                Val::Neutral(h, sp) => {
                    if sp == 0
                        && let Head::Const(n, _, Class::Constructor) = h
                        && Some(n) == self.known.nat_succ
                    {
                        i -= 1;
                        let a = self.eval(env, args[i])?;
                        if let Some(num) = self.view().nat_value(a) {
                            let n = num + BigUint::one();
                            f = self.nat(n);
                            continue;
                        }
                        let mut vals = SmallVec::<[V; SPINE]>::with_capacity(i + 1);
                        vals.push(a);
                        while i > 0 {
                            i -= 1;
                            vals.push(self.eval(env, args[i])?);
                        }
                        return Ok(self.neutral_apply_slice(h, 0, &vals));
                    }
                    if i <= SPINE {
                        let mut vals = [UNUSED; SPINE];
                        let mut k = 0;
                        while i > 0 {
                            i -= 1;
                            vals[k] = self.eval(env, args[i])?;
                            k += 1;
                        }
                        return Ok(self.neutral_apply_slice(h, sp, &vals[..k]));
                    }
                    let mut vals = Vec::with_capacity(i);
                    while i > 0 {
                        i -= 1;
                        vals.push(self.eval(env, args[i])?);
                    }
                    return Ok(self.neutral_apply_slice(h, sp, &vals));
                }
                _ => {
                    i -= 1;
                    let a = self.eval(env, args[i])?;
                    f = self.apply(f, a)?;
                }
            }
        }
        Ok(f)
    }
    /// Extends `lenv` by the arguments before `args[i]`, last to first,
    /// while `body` is a λ, as consecutive λs take their arguments at once.
    /// Returns the environment, the remaining body and the number of
    /// arguments left.
    #[inline]
    fn eval_lam_args(
        &mut self,
        env: EnvId,
        args: &[Expr],
        mut i: usize,
        mut lenv: EnvId,
        mut body: Expr,
    ) -> Result<(EnvId, Expr, usize)> {
        while i > 0
            && let Node::Lam(_, b) = *self.view().node(body)
        {
            i -= 1;
            let a = self.eval(env, args[i])?;
            lenv = self.extend(lenv, a);
            body = b;
        }
        Ok((lenv, body, i))
    }
    /// Evaluates a chain of `let`s, the first binding `value` in `body`.
    #[inline]
    fn eval_let(&mut self, mut env: EnvId, mut value: Expr, mut body: Expr) -> Result<V> {
        loop {
            let v = self.eval(env, value)?;
            env = self.extend(env, v);
            match *self.view().node(body) {
                Node::Let(_, v, b) => (value, body) = (v, b),
                _ => return self.eval(env, body),
            }
        }
    }
    fn apply_many(&mut self, mut f: V, args: &[V]) -> Result<V> {
        let mut i = 0;
        while i < args.len() {
            match self.view().val(f) {
                Val::Lam(_, env, body) => {
                    let (env, body, next) = self.enter_lams(env, body, args, i);
                    i = next;
                    f = self.eval(env, body)?;
                }
                Val::Neutral(head, sp) => {
                    if sp == 0
                        && let Head::Const(n, _, Class::Constructor) = head
                        && Some(n) == self.known.nat_succ
                        && self.view().nat_value(args[i]).is_some()
                    {
                        let n = self.view().nat_value(args[i]).unwrap() + BigUint::one();
                        f = self.nat(n);
                        i += 1;
                        continue;
                    }
                    return Ok(self.neutral_apply_slice(head, sp, &args[i..]));
                }
                _ => {
                    f = self.apply(f, args[i])?;
                    i += 1;
                }
            }
        }
        Ok(f)
    }
    /// Apply the arguments of spine `sp` to `f`.
    fn apply_spine(&mut self, f: V, sp: u32) -> Result<V> {
        if sp == 0 {
            return Ok(f);
        }
        let args: SmallVec<[V; 16]> = SmallVec::from_slice(self.view().args(sp));
        self.apply_many(f, &args)
    }
    /// Extends `env` by `args[i]` and the following arguments while `body`
    /// is a λ, as consecutive λs take their arguments at once. Returns the
    /// environment, the remaining body and the index of the next argument.
    #[inline]
    fn enter_lams(
        &mut self,
        env: EnvId,
        mut body: Expr,
        args: &[V],
        mut i: usize,
    ) -> (EnvId, Expr, usize) {
        let mut env = self.extend(env, args[i]);
        i += 1;
        while i < args.len()
            && let Node::Lam(_, b) = *self.view().node(body)
        {
            env = self.extend(env, args[i]);
            body = b;
            i += 1;
        }
        (env, body, i)
    }

    fn project(&mut self, s: V, n: Name, i: u32) -> Result<V> {
        let s = match self.view().val(s) {
            Val::Str(_) => {
                let Some(c) = self.string_constructor(s)? else {
                    return Ok(self.neutral_proj(s, n, i));
                };
                self.whnf(c)?
            }
            _ => s,
        };
        let Val::Neutral(head, sp) = self.view().val(s) else {
            return Err(self.projection_error(s, n, i, "projection of a non-structure value"));
        };
        if let Head::Const(c, _, Class::Constructor) = head
            && let Kind::Constructor { induct, params, fields } = self.view().decl(c)?.kind
            && induct == n
            && (i as usize) < fields
            && self.view().spine_len(sp) as usize == add_arity(params, fields)
        {
            // A proposition's proofs all denote the same element, so a
            // constructor application in a structure that can be a proposition
            // is projected only at its own checked type, as ι checks its major.
            if !self.never_zero(n)? {
                let ty = self.checked_type(s)?;
                self.projection_type(s, ty, n, i, true)?;
            }
            return Ok(self.view().args(sp)[params + i as usize]);
        }
        Ok(self.neutral_proj(s, n, i))
    }

    /// Whether inductive `n`'s declared result level is positive at every
    /// instantiation of its universe parameters.
    fn never_zero(&mut self, n: Name) -> Result<bool> {
        match self.view().decl(n)?.kind {
            Kind::Inductive { result, .. } => Ok(self.t.positive(result)),
            _ => Ok(false),
        }
    }

    fn lam_domain(&mut self, v: V) -> Result<V> {
        let slot = &self.s.vals[v.0 as usize];
        let (d, env) = match slot.val {
            Val::Lam(d, env, _) | Val::Pi(d, env, _) => (d, env),
            Val::LamType(d, ..) => return Ok(d),
            _ => unreachable!("domain of a non-binder"),
        };
        if slot.whnf_or_domain != NONE {
            return Ok(V(slot.whnf_or_domain));
        }
        let d = self.eval(env, d)?;
        self.s.vals[v.0 as usize].whnf_or_domain = d.0;
        Ok(d)
    }

    /// A type as a value, evaluating it if it is still a term.
    fn ty_value(&mut self, t: Ty) -> Result<V> {
        match t {
            Ty::Value(v) => Ok(v),
            Ty::Term(env, e) => self.eval(env, e),
        }
    }

    /// The Π at the front of a type: syntactically when the type is a Π
    /// term, otherwise its weak head normal form.
    fn ty_pi(&mut self, t: Ty) -> Result<Pi> {
        if let Ty::Term(env, e) = t
            && let Node::Pi(d, b) = *self.view().node(e)
        {
            return Ok(Pi::Term(env, d, b));
        }
        let v = self.ty_value(t)?;
        let p = self.whnf(v)?;
        match self.view().val(p) {
            Val::Pi(_, env, b) => Ok(Pi::Closure(p, env, b)),
            Val::LamType(..) => Ok(Pi::Value(p)),
            _ => Err("function type expected".into()),
        }
    }

    fn pi_domain(&mut self, pi: Pi) -> Result<V> {
        match pi {
            Pi::Term(env, d, _) => self.eval(env, d),
            Pi::Closure(p, ..) | Pi::Value(p) => self.lam_domain(p),
        }
    }

    /// Whether the codomain mentions the bound variable.
    fn pi_uses_binder(&mut self, pi: Pi) -> bool {
        match pi {
            Pi::Term(_, _, b) | Pi::Closure(_, _, b) => self.view().mask(b) & 1 != 0,
            Pi::Value(p) => !self.binds_unused(p),
        }
    }

    /// The codomain at argument `a`.
    fn pi_apply(&mut self, pi: Pi, a: V) -> Result<Ty> {
        match pi {
            Pi::Term(env, _, b) | Pi::Closure(_, env, b) => Ok(Ty::Term(self.extend(env, a), b)),
            Pi::Value(p) => self.instantiate(p, a).map(Ty::Value),
        }
    }

    /// Instantiate a Pi (or a lambda's type) with argument `a`.
    fn instantiate(&mut self, p: V, a: V) -> Result<V> {
        match self.view().val(p) {
            Val::Pi(_, env, body) => {
                let key = pack(p.0, a.0);
                if let Some(v) = self.s.insts.get(key) {
                    return Ok(v);
                }
                let env = self.extend(env, a);
                let v = self.eval(env, body)?;
                self.s.insts.insert(key, v);
                Ok(v)
            }
            Val::LamType(_, env, body) => {
                let env = self.extend(env, a);
                self.infer(false, env, body)
            }
            _ => unreachable!("instantiate a non-Pi"),
        }
    }

    // ------------------------------------------------------------ literals

    fn string_parts(&mut self) -> Result<(Name, Name, Name, Name, Name)> {
        Ok((
            self.view().known(self.known.char_, "Char")?,
            self.view().known(self.known.list_nil, "List.nil")?,
            self.view().known(self.known.list_cons, "List.cons")?,
            self.view().known(self.known.char_of_nat, "Char.ofNat")?,
            self.view().known(self.known.string_of_list, "String.ofList")?,
        ))
    }

    /// The list of characters of a string literal, built from the tail.
    fn string_list(&mut self, s: V) -> Result<V> {
        let Val::Str(e) = self.view().val(s) else {
            unreachable!("string_list of a non-string")
        };
        let Node::Str(text) = self.view().node(e).clone() else {
            unreachable!("string literal term")
        };
        let (char_, nil, cons, of_nat, _) = self.string_parts()?;
        let char_ty = self.named(char_, &[]);
        let nil = self.named(nil, &[0]);
        let cons = self.named(cons, &[0]);
        let of_nat = self.named(of_nat, &[]);
        let mut list = self.apply(nil, char_ty)?;
        let cons = self.apply(cons, char_ty)?;
        for c in text.chars().rev() {
            let code = self.nat(BigUint::from(c as u32));
            let ch = self.apply(of_nat, code)?;
            let partial = self.apply(cons, ch)?;
            list = self.apply(partial, list)?;
        }
        Ok(list)
    }

    /// A string literal's constructor form `String.ofList [c₁, …]`, when
    /// the resolved constants have the signatures required for expansion.
    fn string_constructor(&mut self, s: V) -> Result<Option<V>> {
        if !self.string_expansion_supported() {
            return Ok(None);
        }
        let list = self.string_list(s)?;
        let (.., of_list) = self.string_parts()?;
        let of_list = self.named(of_list, &[]);
        self.apply(of_list, list).map(Some)
    }

    /// Whether the resolved literal constants have the signatures
    /// `string_schema` requires, decided once per engine.
    fn string_expansion_supported(&mut self) -> bool {
        match self.string_expansion_supported {
            Some(supported) => supported,
            None => {
                let supported = string_schema::supported(&self.t, self.env, self.known);
                self.string_expansion_supported = Some(supported);
                supported
            }
        }
    }

    /// The type of a string literal in the canonical package.
    fn string_type(&mut self) -> Result<V> {
        if !self.string_expansion_supported() {
            return Err("string literal requires the canonical String package".into());
        }
        let name = self.view().known(self.known.string, "String")?;
        Ok(self.named(name, &[]))
    }

    /// A natural number as a constructor application, for iota reduction.
    fn nat_constructor(&mut self, v: V) -> Result<V> {
        let n = self.view().nat_value(v).unwrap().clone();
        if n.is_zero() {
            let zero = self.view().known(self.known.nat_zero, "Nat.zero")?;
            Ok(self.named(zero, &[]))
        } else {
            let succ = self.view().known(self.known.nat_succ, "Nat.succ")?;
            let succ = self.named(succ, &[]);
            let pred = self.nat(n - BigUint::one());
            Ok(self.neutral_apply(succ, pred))
        }
    }

    /// `v` as a numeral after reduction: a literal, `Nat.zero` or `Nat.succ` of one.
    fn as_nat(&mut self, v: V) -> Result<Option<BigUint>> {
        let w = self.whnf(v)?;
        self.nat_from_whnf(w)
    }

    fn nat_from_whnf(&mut self, mut v: V) -> Result<Option<BigUint>> {
        let mut succs = 0u64;
        loop {
            if let Some(n) = self.view().nat_value(v) {
                return Ok(Some(n + succs));
            }
            let Val::Neutral(Head::Const(c, _, Class::Constructor), sp) = self.view().val(v) else {
                return Ok(None);
            };
            if Some(c) == self.known.nat_zero && sp == 0 {
                return Ok(Some(BigUint::from(succs)));
            }
            if Some(c) == self.known.nat_succ && self.view().spine_len(sp) == 1 {
                succs = succs.checked_add(1).expect("nat successor count overflow");
                let pred = self.view().args(sp)[0];
                v = self.whnf(pred)?;
                continue;
            }
            return Ok(None);
        }
    }

    // ------------------------------------------------------------ reduction

    fn whnf(&mut self, v: V) -> Result<V> {
        if !matches!(self.view().val(v), Val::Neutral(..)) {
            return Ok(v);
        }
        if self.s.vals[v.0 as usize].whnf_or_domain != NONE {
            return Ok(V(self.s.vals[v.0 as usize].whnf_or_domain));
        }
        if self.in_whnf {
            return self.whnf_walk(v);
        }
        self.in_whnf = true;
        let start = self.s.vals.len();
        let result = if start >= self.admission.observe_at && self.probe.is_none()
            && let Val::Neutral(Head::Const(name, _, Class::Definition), _) = self.view().val(v)
        {
            self.observe_whnf(v, name, start)
        } else {
            self.whnf_walk(v)
        };
        self.in_whnf = false;
        result
    }

    /// A useful checkpoint saves a substantial suffix and returns into its
    /// prefix. A large reduction returning a fresh value cannot predict that.
    #[cold]
    fn observe_whnf(&mut self, v: V, name: Name, start: usize) -> Result<V> {
        if self.admission.head == Some(name)
            && start >= self.admission.observe_at.saturating_add(128 * 1024)
            && start < 1024 * 1024 && self.s.size() < 160 * 1024 * 1024
        {
            return self.scoped_whnf(v);
        }
        let result = self.whnf_walk(v);
        if self.can_reclaim(start, &result) {
            self.admission.head = Some(name);
        }
        result
    }

    fn can_reclaim(&self, start: usize, result: &Result<V>) -> bool {
        result.as_ref().is_ok_and(|v| (v.0 as usize) < start)
            && self.s.vals.len() - start >= (start / 16).max(16 * 1024)
    }

    fn whnf_walk(&mut self, v: V) -> Result<V> {
        let mut cur = v;
        let mut trail = SmallVec::<[V; 8]>::new();
        loop {
            if self.s.vals[cur.0 as usize].whnf_or_domain != NONE {
                cur = V(self.s.vals[cur.0 as usize].whnf_or_domain);
                break;
            }
            match self.step(cur, true)? {
                Some(r) if matches!(self.view().val(r), Val::Neutral(..)) => {
                    trail.push(cur);
                    cur = r;
                }
                Some(r) => {
                    trail.push(cur);
                    cur = r;
                    break;
                }
                None => {
                    trail.push(cur);
                    break;
                }
            }
        }
        for node in trail {
            self.s.vals[node.0 as usize].whnf_or_domain = cur.0;
        }
        Ok(cur)
    }

    /// One head reduction step (delta, iota, quotient, let-local), if any.
    fn step(&mut self, v: V, whnf: bool) -> Result<Option<V>> {
        let Val::Neutral(head, sp) = self.view().val(v) else {
            return Ok(None);
        };
        match self.s.vals[v.0 as usize].red {
            NONE => {}
            STUCK => return Ok(None),
            r => return Ok(Some(V(r))),
        }
        self.charge_probe()?;
        let r = self.guarded(|en| match head {
            Head::Local(id) => match en.s.locals[id as usize].value {
                Some(value) => {
                    let h = en.eval(ROOT, value)?;
                    en.apply_spine(h, sp).map(Some)
                }
                None => Ok(None),
            },
            Head::Proj(n, i, s) => {
                let s_red = en.whnf(s)?;
                if s_red == s && !matches!(en.view().val(s_red), Val::Str(_)) {
                    return Ok(None);
                }
                let p = en.project(s_red, n, i)?;
                if sp == 0 && p == v {
                    return Ok(None);
                }
                let r = en.apply_spine(p, sp)?;
                Ok((r != v).then_some(r))
            }
            Head::Const(n, levels, Class::Definition) => en.unfold(n, levels, sp, whnf),
            Head::Const(n, levels, Class::Recursor) => en.iota(n, levels, sp),
            Head::Const(n, levels, Class::QuotLift | Class::QuotInd) => en.quot(n, levels, sp),
            _ => Ok(None),
        })?;
        self.s.vals[v.0 as usize].red = r.map_or(STUCK, |r| r.0);
        Ok(r)
    }

    /// Comparisons and head reductions take a heartbeat, and share the
    /// enclosing argument probe's budget. Exhaustion unwinds to that probe
    /// before a result is cached.
    fn charge_probe(&mut self) -> Result<()> {
        self.heartbeat()?;
        if let Some(left) = self.probe {
            if left == 0 {
                self.aborted = true;
                return Err(Error::Unsupported("argument probe exhausted".into()).into());
            }
            self.probe = Some(left - 1);
        }
        Ok(())
    }

    /// A heartbeat (`limits`): once the check's budget is spent or it is
    /// cancelled, every heartbeat fails, and so does the check.
    #[inline]
    fn heartbeat(&mut self) -> Result<()> {
        self.budget.beat().map_err(Into::into)
    }

    /// One lazy delta step of a definition application `v` in conversion.
    /// As in Lean's lazy delta reduction, Nat literal arithmetic applies here
    /// only to arguments without variables, or under `eagerReduce`: on open
    /// arguments it could normalize a long open chain down a large literal.
    /// Such an operation unfolds to its definition instead, and the result is
    /// not recorded as `v`'s reduct, so that weak head normalization, which
    /// computes the arithmetic regardless, still does.
    fn delta_step(&mut self, v: V) -> Result<Option<V>> {
        if let Val::Neutral(Head::Const(n, levels, Class::Definition), sp) = self.view().val(v)
            && self.s.vals[v.0 as usize].red == NONE
            && !self.eager
            && self.view().spine_len(sp) == 2
            && Op::of(self.view().name(n)).is_some()
        {
            let (a0, a1) = {
                let args = self.view().args(sp);
                (args[0], args[1])
            };
            if !(self.closed(a0) && self.closed(a1)) {
                self.charge_probe()?;
                return self.guarded(|en| {
                    let Some(h) = en.definition(n, levels)? else {
                        return Ok(None);
                    };
                    en.apply_spine(h, sp).map(Some)
                });
            }
        }
        self.step(v, false)
    }

    /// The value of definition `n` at `levels`, evaluated once per store.
    fn definition(&mut self, n: Name, levels: List) -> Result<Option<V>> {
        if let Some(&v) = self.s.unfolded.get(&(n, levels)) {
            return Ok(Some(v));
        }
        let d = self.view().decl(n)?;
        let Kind::Definition { value, .. } = d.kind else {
            return Ok(None);
        };
        if d.unsafe_ || d.partial || d.params.len() != self.view().levels(levels).len() {
            return Ok(None);
        }
        let root = self.subst_root(n, levels)?;
        let v = self.eval(root, value)?;
        self.s.unfolded.insert((n, levels), v);
        Ok(Some(v))
    }

    fn unfold(&mut self, n: Name, levels: List, sp: u32, whnf: bool) -> Result<Option<V>> {
        if let Some(r) = self.native_arithmetic(n, sp, whnf)? {
            return Ok(Some(r));
        }
        self.unfold_body(n, levels, sp)
    }

    fn unfold_body(&mut self, n: Name, levels: List, sp: u32) -> Result<Option<V>> {
        let Some(h) = self.definition(n, levels)? else {
            return Ok(None);
        };
        self.apply_spine(h, sp).map(Some)
    }

    /// Whether an immutable value graph contains no bound variable.
    fn closed(&mut self, root: V) -> bool {
        if let Some(&Some(closed)) = self.s.closed.get(root.0 as usize) {
            return closed;
        }
        self.s.closed.resize(self.s.vals.len(), None);
        self.closed_loop(root)
    }

    /// Computes dependencies before committing a closed value; stored values only reference earlier values.
    fn closed_loop(&mut self, root: V) -> bool {
        let mut todo = vec![(root, false)];
        while let Some((v, done)) = todo.pop() {
            if let Some(closed) = self.s.closed[v.0 as usize] {
                if !closed {
                    self.s.closed[root.0 as usize] = Some(false);
                    return false;
                }
                continue;
            }
            if done {
                self.s.closed[v.0 as usize] = Some(true);
                continue;
            }
            match self.view().val(v) {
                Val::Neutral(Head::Var(..), _) => {
                    self.s.closed[v.0 as usize] = Some(false);
                    self.s.closed[root.0 as usize] = Some(false);
                    return false;
                }
                Val::Neutral(head, sp) => {
                    todo.push((v, true));
                    if let Head::Proj(_, _, s) = head {
                        todo.push((s, false));
                    }
                    self.view().push_spine_args(sp, &mut todo);
                }
                Val::Lam(_, env, _) | Val::Pi(_, env, _) | Val::LamType(_, env, _) => {
                    todo.push((v, true));
                    self.view().push_env_values(env, &mut todo);
                    if let Val::LamType(domain, ..) = self.view().val(v) {
                        todo.push((domain, false));
                    }
                }
                _ => self.s.closed[v.0 as usize] = Some(true),
            }
        }
        true
    }

    /// Binary Nat operations on numerals, computed with big integers when the
    /// store records that the operation's definition satisfies its equation
    /// schemas (`native::authorized`),
    /// whenever both arguments reduce to numerals (as in Lean's weak head
    /// normalization; conversion's lazy delta step restricts it, see
    /// `delta_step`).
    fn native_arithmetic(&mut self, n: Name, sp: u32, whnf: bool) -> Result<Option<V>> {
        if self.native == Native::Off || self.view().spine_len(sp) != 2 {
            return Ok(None);
        }
        let Some(op) = Op::of(self.view().name(n)) else {
            return Ok(None);
        };
        match self.s.native.get(&n) {
            Some(&true) => {}
            Some(&false) => return Ok(None),
            None => {
                if self.native == Native::OnDemand {
                    self.wanted = Some(n);
                    self.budget.stop();
                    self.heartbeat()?;
                }
                return Ok(None);
            }
        }
        let (arg0, arg1) = {
            let args = self.view().args(sp);
            (args[0], args[1])
        };
        // The second argument first: it is the recursion argument of the
        // structurally defined operations, whose unfolding needs its normal
        // form anyway, and a stuck one fails fast without normalizing the
        // first, which may be a long chain of the same operation.
        let Some(b) = self.as_nat(arg1)? else {
            return Ok(None);
        };
        let left = if op == Op::Add && b.is_one() && whnf && self.probe.is_none()
            && matches!(self.view().val(arg0), Val::Neutral(Head::Const(_, _, Class::Recursor), _))
        {
            self.increment_operand(arg0, n, arg1)?
        } else {
            self.as_nat(arg0)?
        };
        let Some(a) = left else {
            return Ok(None);
        };
        let result = match op {
            Op::Beq | Op::Ble => {
                let yes = if op == Op::Beq { a == b } else { a <= b };
                let k = if yes {
                    self.view().known(self.known.bool_true, "Bool.true")?
                } else {
                    self.view().known(self.known.bool_false, "Bool.false")?
                };
                return Ok(Some(self.named(k, &[])));
            }
            Op::Add => a + b,
            Op::Sub => {
                if a >= b {
                    a - b
                } else {
                    BigUint::zero()
                }
            }
            Op::Mul => a * b,
            Op::Div => {
                if b.is_zero() {
                    BigUint::zero()
                } else {
                    a / b
                }
            }
            Op::Mod => {
                if b.is_zero() {
                    a
                } else {
                    a % b
                }
            }
            Op::Gcd => a.gcd(&b),
            Op::Land => a & b,
            Op::Lor => a | b,
            Op::Xor => a ^ b,
            Op::Pow => {
                let e = native_count(&b, "Nat.pow")?;
                // `a^e` has at most `bytes(a) * e` bytes; `a <= 1` gives 0 or 1.
                if a > BigUint::one() && e != 0 && numeral_bytes(&a) > NUMERAL_MAX_BYTES / u64::from(e) {
                    return Err(Error::Unsupported(
                        "`Nat.pow` result exceeds the maximum numeral size".into(),
                    )
                    .into());
                }
                a.pow(e)
            }
            Op::ShiftLeft => {
                if a.is_zero() {
                    a
                } else {
                    let e = native_count(&b, "Nat.shiftLeft")?;
                    if numeral_bytes(&a) + u64::from(e) / 8 + 1 > NUMERAL_MAX_BYTES {
                        return Err(Error::Unsupported(
                            "`Nat.shiftLeft` result exceeds the maximum numeral size".into(),
                        )
                        .into());
                    }
                    a << e
                }
            }
            Op::ShiftRight => crate::native::shift_right(a, &b),
        };
        Ok(Some(self.nat(result)))
    }

    /// Force a recursor operand of an authorized addition whose right operand
    /// has normalized to one. Each entry owes one addition step and the WHNF
    /// stamp of the operand whose reduction exposed it.
    fn increment_operand(&mut self, mut root: V, add: Name, one: V) -> Result<Option<BigUint>> {
        let mut cur = root;
        let mut pending = Vec::new();
        let mut stamp_root = self.s.vals[root.0 as usize].whnf_or_domain == NONE;
        loop {
            while let Val::Neutral(head, sp) = self.view().val(cur) {
                let slot = &self.s.vals[cur.0 as usize];
                if slot.whnf_or_domain != NONE {
                    cur = V(slot.whnf_or_domain);
                    break;
                }
                if slot.red == NONE
                    && matches!(head, Head::Const(n, _, Class::Definition) if n == add)
                    && self.view().spine_len(sp) == 2
                {
                    let args = self.view().args(sp);
                    let (a0, a1) = (args[0], args[1]);
                    // The same right operand has a completed numeral reduction.
                    if a1 == one
                        && matches!(self.view().val(a0), Val::Neutral(Head::Const(_, _, Class::Recursor), _))
                    {
                        pending.push((root, cur));
                        root = a0;
                        cur = root;
                        stamp_root = self.s.vals[root.0 as usize].whnf_or_domain == NONE;
                        continue;
                    }
                }
                match self.step(cur, true)? {
                    Some(next) => cur = next,
                    None => break,
                }
            }
            if stamp_root {
                self.s.vals[root.0 as usize].whnf_or_domain = cur.0;
            }
            if let Some(number) = self.nat_from_whnf(cur)? {
                return Ok(Some(self.finish_increment_pending(number, &mut pending)));
            }
            let Some((operand, application)) = pending.pop() else { return Ok(None) };
            let Val::Neutral(Head::Const(_, levels, _), sp) = self.view().val(application) else {
                unreachable!("pending addition")
            };
            let result = self.unfold_body(add, levels, sp)?;
            self.s.vals[application.0 as usize].red = match result {
                Some(v) => v.0,
                None => STUCK,
            };
            root = operand;
            stamp_root = true;
            cur = result.unwrap_or(application);
        }
    }

    /// Give each pending increment, innermost first, the literal one above the one before it, the first one above
    /// `number`, and return the outermost one's.
    fn finish_increment_pending(&mut self, mut number: BigUint, pending: &mut Vec<(V, V)>) -> BigUint {
        while let Some((operand, application)) = pending.pop() {
            number += 1u32;
            let result = self.nat(number.clone());
            self.s.vals[application.0 as usize].red = result.0;
            self.s.vals[operand.0 as usize].whnf_or_domain = result.0;
        }
        number
    }

    fn iota(&mut self, n: Name, levels: List, sp: u32) -> Result<Option<V>> {
        let d = self.view().decl(n)?;
        let Kind::Recursor {
            params,
            indices,
            motives,
            minors,
            ref rules,
            k,
            induct,
        } = d.kind
        else {
            return Ok(None);
        };
        if d.params.len() != self.view().levels(levels).len() {
            return Ok(None);
        }
        let major_index = add_arity(add_arity(add_arity(params, motives), minors), indices);
        if (self.view().spine_len(sp) as usize) <= major_index {
            return Ok(None);
        }
        let mut major = self.view().args(sp)[major_index];
        // A K-like recursor reduces on the constructor its major premise's
        // type forces. When the type forces none, the application is stuck:
        // a constructor the major premise reduced to would have that type,
        // and the major premise, a proof, need not have a weak head normal form.
        if k {
            if matches!(self.view().val(major), Val::Str(_)) {
                return Ok(None);
            }
            match self.k_constructor(induct, params, major)? {
                Some(c) => major = c,
                None => return Ok(None),
            }
        }
        // A structure's major premise is expanded into its projections before
        // it is reduced: the result is the same (eta holds for structures),
        // and a major premise without a weak head normal form needs none.
        if !self.view().is_constructor(major) {
            major = self.structure_eta(induct, major, rules.len() == 1)?;
        }
        major = self.whnf(major)?;
        let mut string_major = false;
        major = match self.view().val(major) {
            Val::Nat(_) => self.nat_constructor(major)?,
            Val::Str(_) => {
                if k {
                    return Ok(None);
                }
                string_major = true;
                let Some(c) = self.string_constructor(major)? else {
                    return Ok(None);
                };
                self.whnf(c)?
            }
            _ => major,
        };
        let Val::Neutral(Head::Const(c, clevels, Class::Constructor), csp) = self.view().val(major) else {
            return Ok(None);
        };
        let Some(rule) = rules.iter().find(|r| r.ctor == c) else {
            return Ok(None);
        };
        let Kind::Constructor {
            induct: ctor_induct,
            params: ctor_params,
            fields,
        } = self.view().decl(c)?.kind
        else {
            return Ok(None);
        };
        if (string_major && ctor_params != 0)
            || fields != rule.nfields
            || self.view().spine_len(csp) as usize != add_arity(ctor_params, fields)
        {
            return Ok(None);
        }
        // A proposition's proofs all denote the same element, so normalizing a
        // proof does not by itself identify its constructor's parameters or
        // indices. Establish that the constructor application really inhabits
        // the major premise before using its fields. A universe parameter can
        // be zero, so the premise's universe decides, not `is_prop` alone.
        if !k {
            let prefix: SmallVec<[V; 16]> =
                SmallVec::from_slice(&self.view().args(sp)[..major_index]);
            let expected = self.major_premise(n, levels, &prefix)?;
            let sort = self.value_type(expected)?;
            let level = self.value_sort_level(sort, expected)?;
            let positive = self.s.u.positive(level);
            if string_major && !positive {
                return Ok(None);
            }
            let inhabits = if positive {
                // Outside propositions it suffices that the constructor's
                // universe levels and parameters are the major premise's.
                self.constructor_of_family(ctor_induct, clevels, csp, ctor_params, expected)?
            } else {
                let actual = self.checked_type(major)?;
                self.same_family_instance(actual, expected)?
            };
            if !inhabits {
                return Err("recursor constructor does not inhabit the major premise".into());
            }
        }
        let rhs = match self.s.rules.get(&(n, rule.rhs, levels.0)) {
            Some(&v) => v,
            None => {
                let root = self.subst_root(n, levels)?;
                let v = self.eval(root, rule.rhs)?;
                self.s.rules.insert((n, rule.rhs, levels.0), v);
                v
            }
        };
        let mut applied = SmallVec::<[V; 16]>::new();
        {
            let args = self.view().args(sp);
            let ctor_args = self.view().args(csp);
            applied.extend_from_slice(&args[..params + motives + minors]);
            applied.extend_from_slice(&ctor_args[ctor_args.len() - rule.nfields..]);
            applied.extend_from_slice(&args[major_index + 1..]);
        }
        self.apply_many(rhs, &applied).map(Some)
    }

    /// For a K-like recursor: the constructor its major premise's type forces.
    fn k_constructor(&mut self, induct: Name, params: usize, major: V) -> Result<Option<V>> {
        let ty = self.value_type(major)?;
        let ty = self.whnf(ty)?;
        let Val::Neutral(Head::Const(i, ls, _), sp) = self.view().val(ty) else {
            return Ok(None);
        };
        if i != induct || (self.view().spine_len(sp) as usize) < params {
            return Ok(None);
        }
        let Kind::Inductive { ref ctors, .. } = self.view().decl(i)?.kind else {
            return Ok(None);
        };
        let Some(&ctor) = ctors.first() else {
            return Ok(None);
        };
        let c = self.constant(ctor, ls);
        let type_args: SmallVec<[V; 8]> = SmallVec::from_slice(&self.view().args(sp)[..params]);
        let c = self.apply_many(c, &type_args)?;
        let ct = self.value_type(c)?;
        Ok(if self.conv_types(ct, ty)? {
            Some(c)
        } else {
            None
        })
    }

    /// Whether the term-storage level `l` over the universe parameters `params` is positive at
    /// every valuation once each parameter is replaced by the corresponding level of `levels`:
    /// `positive` of the substituted level, decided without building it. A list of another
    /// length substitutes nothing, so it decides `l` itself.
    fn positive_instance(&self, l: Level, params: &[Name], levels: List) -> bool {
        let args = self.view().levels(levels).to_vec();
        if params.len() != args.len() {
            return self.t.positive(l);
        }
        self.positive_under(l, params, &args)
    }

    /// `positive_instance` below a node of the term-storage level.
    fn positive_under(&self, l: Level, params: &[Name], args: &[Level]) -> bool {
        match self.t.u.levels[l as usize] {
            Univ::Zero => false,
            Univ::Succ(_) => true,
            Univ::Max(a, b) => self.positive_under(a, params, args) || self.positive_under(b, params, args),
            Univ::IMax(_, b) => self.positive_under(b, params, args),
            Univ::Param(p) => {
                let mut i = 0;
                while i < params.len() {
                    if params[i] == p {
                        return self.s.u.positive(args[i]);
                    }
                    i += 1;
                }
                false
            }
        }
    }

    /// A structure's major premise as its constructor applied to projections.
    /// For propositions, this expansion requires the two proof slots of `And`.
    fn structure_eta(&mut self, induct: Name, major: V, single_rule: bool) -> Result<V> {
        let Val::Neutral(major_head, _) = self.view().val(major) else {
            return Ok(major);
        };
        if !self.view().nonrec_structure(induct) {
            return Ok(major);
        }
        // A major that projects gets its type by full inference: its
        // projections' typing is then checked rather than assumed.
        let ty = if matches!(major_head, Head::Proj(..)) {
            self.checked_type(major)?
        } else {
            self.value_type(major)?
        };
        let ty = self.whnf(ty)?;
        let Val::Neutral(Head::Const(i, ls, _), sp) = self.view().val(ty) else {
            return Ok(major);
        };
        if i != induct {
            return Ok(major);
        }
        let is_prop = self.is_prop_type(ty)?;
        let declaration = self.view().decl(induct)?;
        let Kind::Inductive {
            params,
            ref ctors,
            result,
            ..
        } = declaration.kind
        else {
            return Ok(major);
        };
        // A data expansion needs the instance's result level to be positive, as con-leche's
        // eta needs a never-zero result sort: a level that can be zero can be a proposition.
        // A stored level that is identically zero is zero at every instance.
        if !is_prop && self.t.level_eq(result, 0) {
            return Ok(major);
        }
        if !is_prop && !self.t.positive(result) && !self.positive_instance(result, &declaration.params, ls) {
            return Ok(major);
        }
        let ctor = ctors[0];
        let constructor = self.view().decl(ctor)?;
        let Kind::Constructor { fields, params: ctor_params, induct: parent } = constructor.kind else {
            return Ok(major);
        };
        let sp_len = self.view().spine_len(sp) as usize;
        if sp_len < params {
            return Ok(major);
        }
        if is_prop
            && (!single_rule
                || self.known.and != Some(induct)
                || !self.t.level_eq(result, 0)
                || parent != induct
                || fields != 2
                || ctor_params != params
                || sp_len != params
                || self.view().levels(ls).len() != constructor.params.len()
                || !self.proof_only_structure(induct, ls, sp)?)
        {
            return Ok(major);
        }
        let c = self.constant(ctor, ls);
        let mut ctor_args = SmallVec::<[V; 16]>::with_capacity(add_arity(params, fields));
        ctor_args.extend_from_slice(&self.view().args(sp)[..params]);
        for f in 0..fields {
            let p = self.project(major, induct, f as u32)?;
            ctor_args.push(p);
        }
        self.apply_many(c, &ctor_args)
    }

    /// Proof irrelevance permits replacing a proof-only structure by its
    /// projections. Data fields in Prop cannot be projected.
    fn proof_only_structure(&mut self, induct: Name, ls: List, sp: u32) -> Result<bool> {
        let Kind::Inductive {
            params, ref ctors, ..
        } = self.view().decl(induct)?.kind
        else {
            return Ok(false);
        };
        let mut ty = self.const_type(ctors[0], ls)?;
        let start = self.s.spines[sp as usize].start as usize;
        for i in 0..params {
            let a = self.s.spine_args[start + i];
            let p = self.whnf(ty)?;
            if !self.view().is_pi(p) {
                return Ok(false);
            }
            ty = self.instantiate(p, a)?;
        }
        self.fields_are_proofs(ty)
    }

    /// Whether every binder of the telescope `ty` has a proposition as its type,
    /// ending in an inductive family application.
    fn fields_are_proofs(&mut self, ty: V) -> Result<bool> {
        let p = self.whnf(ty)?;
        if !self.view().is_pi(p) {
            return Ok(matches!(
                self.view().val(p),
                Val::Neutral(Head::Const(_, _, Class::Inductive), _)
            ));
        }
        let dom = self.lam_domain(p)?;
        if !self.is_prop_type(dom)? {
            return Ok(false);
        }
        self.under(dom, |en, x| {
            let body = en.instantiate(p, x)?;
            en.fields_are_proofs(body)
        })
    }

    /// The type of the major premise of recursor (or quotient eliminator) `n`
    /// applied to `prefix`.
    #[cold]
    fn major_function_expected(&mut self, n: Name, levels: List, args: &[V]) -> Failure {
        let head = Head::Const(n, levels, self.view().class(n));
        let value = if args.is_empty() {
            self.constant(n, levels)
        } else {
            self.neutral_apply_slice(head, 0, args)
        };
        self.diagnostic(DiagnosticKind::FunExpected {
            expr: DiagnosticExpr::Value(value),
            error: "function type expected".into(),
        })
    }

    fn major_premise(&mut self, n: Name, levels: List, prefix: &[V]) -> Result<V> {
        let mut ty = self.const_type(n, levels)?;
        for (position, &a) in prefix.iter().enumerate() {
            let p = self.whnf(ty)?;
            if !self.view().is_pi(p) {
                return Err(self.major_function_expected(n, levels, &prefix[..position]));
            }
            ty = self.instantiate(p, a)?;
        }
        let p = self.whnf(ty)?;
        if !self.view().is_pi(p) {
            return Err(self.major_function_expected(n, levels, prefix));
        }
        self.lam_domain(p)
    }

    /// Same family, universe instances, parameters and indices.
    /// Whether a constructor application with universe levels `levels` and
    /// spine `sp` is headed by `induct`'s constructor at the universe levels
    /// and parameters of the family application `expected`.
    fn constructor_of_family(
        &mut self,
        induct: Name,
        levels: List,
        sp: u32,
        params: usize,
        expected: V,
    ) -> Result<bool> {
        let expected = self.whnf(expected)?;
        let Val::Neutral(Head::Const(en, el, _), esp) = self.view().val(expected) else {
            return Ok(false);
        };
        if en != induct
            || (self.view().spine_len(esp) as usize) < params
            || !self.levels_eq(levels, el)
        {
            return Ok(false);
        }
        let (cs, es) = (
            self.s.spines[sp as usize].start as usize,
            self.s.spines[esp as usize].start as usize,
        );
        for i in 0..params {
            let (ca, ea) = (self.s.spine_args[cs + i], self.s.spine_args[es + i]);
            if !self.conv_types(ca, ea)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn same_family_instance(&mut self, actual: V, expected: V) -> Result<bool> {
        let actual = self.whnf(actual)?;
        let expected = self.whnf(expected)?;
        let (Val::Neutral(Head::Const(an, al, _), asp), Val::Neutral(Head::Const(en, el, _), esp)) =
            (self.view().val(actual), self.view().val(expected))
        else {
            return Ok(false);
        };
        if an != en
            || self.view().spine_len(asp) != self.view().spine_len(esp)
            || !self.levels_eq(al, el)
        {
            return Ok(false);
        }
        let (as_, es, len) = (
            self.s.spines[asp as usize].start as usize,
            self.s.spines[esp as usize].start as usize,
            self.s.spines[asp as usize].len as usize,
        );
        for i in 0..len {
            let (a, e) = (self.s.spine_args[as_ + i], self.s.spine_args[es + i]);
            if !self.conv_types(a, e)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `Quot.lift` or `Quot.ind` `n` applied to spine `sp`, reduced when its major premise is a `Quot.mk` application of
    /// the eliminator's own package. An input can hold several quotient packages (an import root's copies beside a
    /// hidden original), and a `Quot.mk` of another is not the eliminator's major premise.
    fn quot(&mut self, n: Name, levels: List, sp: u32) -> Result<Option<V>> {
        let major_index = match self.view().class(n) {
            Class::QuotLift => 5,
            _ => 4,
        };
        let sp_len = self.view().spine_len(sp) as usize;
        if sp_len <= major_index {
            return Ok(None);
        }
        let major = self.view().args(sp)[major_index];
        let m = self.whnf(major)?;
        let Val::Neutral(Head::Const(mk, mlevels, Class::QuotMk), msp) = self.view().val(m) else {
            return Ok(None);
        };
        if self.view().spine_len(msp) != 3 {
            return Ok(None);
        }
        let level = self.view().levels(levels).first().copied();
        let inhabits = match level {
            Some(level) if self.s.u.positive(level) => {
                // Outside propositions it suffices that `Quot.mk` is of the eliminator's package and its universe
                // level, type and relation are the eliminator's.
                let family = self.view().quot_family(mk, 3, false);
                let same_package = family.is_some() && family == self.view().quot_family(n, major_index, true);
                let mk_level = self.view().levels(mlevels).first().copied();
                let (mtype, mrel) = {
                    let margs = self.view().args(msp);
                    (margs[0], margs[1])
                };
                let (arg0, arg1) = {
                    let args = self.view().args(sp);
                    (args[0], args[1])
                };
                let level_agrees = match mk_level {
                    Some(u) => self.level_eq(u, level),
                    None => false,
                };
                same_package && level_agrees && self.conv_types(mtype, arg0)? && self.conv_types(mrel, arg1)?
            }
            _ => {
                let prefix: SmallVec<[V; 8]> =
                    SmallVec::from_slice(&self.view().args(sp)[..major_index]);
                let expected = self.major_premise(n, levels, &prefix)?;
                let actual = self.checked_type(m)?;
                self.same_family_instance(actual, expected)?
            }
        };
        if !inhabits {
            return Err("quotient constructor does not inhabit the major premise".into());
        }
        let rep = self.view().args(msp)[2];
        let f = self.view().args(sp)[3];
        let mut applied = SmallVec::<[V; 8]>::with_capacity(1 + (sp_len - major_index - 1));
        applied.push(rep);
        applied.extend_from_slice(&self.view().args(sp)[major_index + 1..]);
        self.apply_many(f, &applied).map(Some)
    }

    // ------------------------------------------------------------ types of values

    fn const_type(&mut self, n: Name, levels: List) -> Result<V> {
        if let Some(&v) = self.s.const_types.get(&(n, levels)) {
            return Ok(v);
        }
        let d = self.view().decl(n)?;
        if d.params.len() != self.view().levels(levels).len() {
            return Err(crate::error::universe_arity(self.env, n, d.params.len(), self.view().levels(levels).len()).into());
        }
        let root = self.subst_root(n, levels)?;
        let v = self.eval(root, d.ty)?;
        self.s.const_types.insert((n, levels), v);
        Ok(v)
    }

    fn head_type(&mut self, h: Head) -> Result<V> {
        match h {
            Head::Var(_, ty) => Ok(ty),
            Head::Local(id) => Ok(self.s.locals[id as usize].ty),
            Head::Proj(n, i, s) => {
                let st = self.value_type(s)?;
                self.projection_type(s, st, n, i, false)
            }
            Head::Const(n, levels, _) => self.const_type(n, levels),
        }
    }

    /// The type of a value, trusting its applications to be well typed.
    fn value_type(&mut self, v: V) -> Result<V> {
        match self.view().val(v) {
            Val::Unused => Err("an unused argument was used".into()),
            Val::Sort(l) => {
                let l = self.s.u.succ(l);
                Ok(self.sort(l))
            }
            Val::Nat(_) => {
                let nat = self.view().known(self.known.nat, "Nat")?;
                Ok(self.named(nat, &[]))
            }
            Val::Str(_) => self.string_type(),
            Val::Pi(..) | Val::LamType(..) => {
                let l = self.type_level(v)?;
                Ok(self.sort(l))
            }
            Val::Lam(_, env, body) => {
                let dom = self.lam_domain(v)?;
                Ok(self.push(Val::LamType(dom, env, body)))
            }
            Val::Neutral(h, 0) if !matches!(h, Head::Proj(..)) => self.head_type(h),
            Val::Neutral(h, sp) => {
                if let Some(&t) = self.s.types.get(&v) {
                    return Ok(t);
                }
                let t = self.guarded(|en| en.spine_type(h, sp, false))?;
                self.s.types.insert(v, t);
                Ok(t)
            }
        }
    }

    /// The type of a neutral, walking its spine; with `check`, every argument's
    /// type is fully inferred and compared with the domain it meets.
    fn spine_type(&mut self, h: Head, sp: u32, check: bool) -> Result<V> {
        let t = if check {
            self.checked_head_type(h)?
        } else {
            self.head_type(h)?
        };
        let Spine { start, len } = self.s.spines[sp as usize];
        let start = start as usize;
        let len = len as usize;
        let mut ty = Ty::Value(t);
        for position in 0..len {
            let a = self.s.spine_args[start + position];
            let pi = match self.ty_pi(ty) {
                Ok(pi) => pi,
                Err(failure) => {
                    if let Failure::Error(error) = failure {
                        if matches!(error.exception(), KernelException::Other(msg) if msg == "function type expected") {
                            let prefix_args: SmallVec<[V; 8]> =
                                SmallVec::from_slice(&self.s.spine_args[start..start + position + 1]);
                            let prefix = self.neutral_apply_slice(h, 0, &prefix_args);
                            return Err(self.diagnostic(DiagnosticKind::FunExpected {
                                expr: DiagnosticExpr::Value(prefix),
                                error,
                            }));
                        }
                        return Err(error.into());
                    }
                    return Err(failure);
                }
            };
            if check {
                let dom = self.pi_domain(pi)?;
                let at = self.checked_type(a)?;
                if !self.conv_types(dom, at)? {
                    let prefix_args: SmallVec<[V; 8]> =
                        SmallVec::from_slice(&self.s.spine_args[start..start + position + 1]);
                    let prefix = self.neutral_apply_slice(h, 0, &prefix_args);
                    return Err(self.diagnostic(DiagnosticKind::AppTypeMismatch {
                        app: DiagnosticExpr::Value(prefix),
                        fn_type: ty,
                        arg_type: at,
                    }));
                }
            }
            ty = self.pi_apply(pi, a)?;
        }
        self.ty_value(ty)
    }

    fn checked_head_type(&mut self, h: Head) -> Result<V> {
        match h {
            Head::Const(n, levels, _) => self.check_constant(n, levels)?,
            Head::Proj(n, i, s) => {
                let st = self.checked_type(s)?;
                return self.projection_type(s, st, n, i, true);
            }
            _ => {}
        }
        self.head_type(h)
    }

    fn check_constant(&mut self, n: Name, levels: List) -> Result<()> {
        let d = self.view().decl(n)?;
        if d.params.len() != self.view().levels(levels).len() {
            return Err(crate::error::universe_arity(self.env, n, d.params.len(), self.view().levels(levels).len()).into());
        }
        if d.unsafe_ && !self.unsafe_ {
            return Err(format!("invalid declaration, it uses unsafe declaration '{}'", self.view().name(n)).into());
        }
        if d.partial && !self.unsafe_ {
            return Err(format!("invalid declaration, safe declaration must not contain partial declaration '{}'", self.view().name(n)).into());
        }
        if self
            .view()
            .levels(levels)
            .iter()
            .any(|&l| !self.s.u.level_allowed(l, &self.params))
        {
            let level = *self.view().levels(levels).iter()
                .find(|&&l| !self.s.u.level_allowed(l, &self.params)).unwrap();
            return Err(crate::error::undefined_universe(self.env, &self.s.u.levels, level, &self.params).into());
        }
        Ok(())
    }

    /// The type of a value by full inference: what inferring its read-back
    /// term in checking mode would give.
    fn checked_type(&mut self, v: V) -> Result<V> {
        if let Some(t) = self.s.checked.get(pack(v.0, self.scope)) {
            return Ok(t);
        }
        let t = self.guarded(|en| match en.view().val(v) {
            Val::Unused => Err("an unused argument was used".into()),
            Val::Sort(l) => {
                if !en.s.u.level_allowed(l, &en.params) {
                    return Err(crate::error::undefined_universe(en.env, &en.s.u.levels, l, &en.params).into());
                }
                en.value_type(v)
            }
            Val::Nat(_) => en.value_type(v),
            Val::Str(_) => en.string_type(),
            Val::Lam(dom, env, body) => {
                let dt = en.infer(true, env, dom)?;
                en.source_sort_level(dt, env, dom)?;
                let dv = en.lam_domain(v)?;
                en.under(dv, |en, x| {
                    let inner = en.extend(env, x);
                    en.infer(true, inner, body)
                })?;
                Ok(en.push(Val::LamType(dv, env, body)))
            }
            Val::Pi(dom, env, body) => {
                let dt = en.infer(true, env, dom)?;
                let l1 = en.source_sort_level(dt, env, dom)?;
                let dv = en.lam_domain(v)?;
                let l2 = en.under(dv, |en, x| {
                    let inner = en.extend(env, x);
                    let bt = en.infer(true, inner, body)?;
                    en.source_sort_level(bt, inner, body)
                })?;
                let l = en.s.u.imax(l1, l2);
                Ok(en.sort(l))
            }
            Val::LamType(dom, ..) => {
                let dt = en.checked_type(dom)?;
                let l1 = en.value_sort_level(dt, dom)?;
                let l2 = en.under(dom, |en, x| {
                    let body = en.instantiate(v, x)?;
                    let bt = en.checked_type(body)?;
                    en.value_sort_level(bt, body)
                })?;
                let l = en.s.u.imax(l1, l2);
                Ok(en.sort(l))
            }
            Val::Neutral(h, sp) => en.spine_type(h, sp, true),
        })?;
        self.s.checked.insert(pack(v.0, self.scope), t);
        Ok(t)
    }

    #[cold]
    fn value_type_expected(&mut self, source: V) -> Failure {
        self.diagnostic(DiagnosticKind::TypeExpected {
            expr: DiagnosticExpr::Value(source),
        })
    }

    #[inline]
    fn value_sort_level(&mut self, ty: V, source: V) -> Result<Level> {
        match self.sort_level(ty) {
            Err(Failure::Error(error)) if matches!(error.exception(), KernelException::Other(msg) if msg == "type expected") => {
                Err(self.value_type_expected(source))
            }
            result => result,
        }
    }

    #[inline]
    fn source_sort_level(&mut self, t: V, env: EnvId, source: Expr) -> Result<Level> {
        match self.sort_level(t) {
            Err(Failure::Error(error)) if matches!(error.exception(), KernelException::Other(text) if text == "type expected") =>
            {
                Err(self.diagnostic(DiagnosticKind::TypeExpected {
                    expr: DiagnosticExpr::Source(env, source),
                }))
            }
            result => result,
        }
    }

    fn sort_level(&mut self, t: V) -> Result<Level> {
        let s = self.whnf(t)?;
        match self.view().val(s) {
            Val::Sort(l) => Ok(l),
            _ => Err("type expected".into()),
        }
    }

    /// The universe level of type `ty`.
    fn type_level(&mut self, ty: V) -> Result<Level> {
        self.guarded(|en| {
            let ty = en.whnf(ty)?;
            match en.view().val(ty) {
                Val::Sort(l) => Ok(en.s.u.succ(l)),
                Val::Pi(..) | Val::LamType(..) => {
                    let dom = en.lam_domain(ty)?;
                    let l1 = en.type_level(dom)?;
                    let l2 = en.under(dom, |en, x| {
                        let body = en.instantiate(ty, x)?;
                        en.type_level(body)
                    })?;
                    Ok(en.s.u.imax(l1, l2))
                }
                Val::Neutral(..) => {
                    let s = en.value_type(ty)?;
                    en.value_sort_level(s, ty)
                }
                _ => Err(en.value_type_expected(ty)),
            }
        })
    }

    /// Whether type `ty` is a proposition.
    fn is_prop_type(&mut self, ty: V) -> Result<bool> {
        let ty = self.whnf(ty)?;
        if let Some(&r) = self.s.props.get(&ty) {
            return Ok(r);
        }
        let r = self.guarded(|en| match en.view().val(ty) {
            Val::Sort(_) => Ok(false),
            Val::Pi(..) | Val::LamType(..) => {
                let dom = en.lam_domain(ty)?;
                en.under(dom, |en, x| {
                    let body = en.instantiate(ty, x)?;
                    en.is_prop_type(body)
                })
            }
            Val::Neutral(..) => {
                let s = en.value_type(ty)?;
                let l = en.value_sort_level(s, ty)?;
                Ok(en.level_eq(l, 0))
            }
            _ => Err(en.value_type_expected(ty)),
        })?;
        self.s.props.insert(ty, r);
        Ok(r)
    }

    #[cold]
    fn projection_error(&mut self, s: V, n: Name, i: u32, message: &str) -> Failure {
        self.diagnostic(DiagnosticKind::InvalidProj {
            expr: DiagnosticExpr::Projection(s, n, i),
            error: message.into(),
        })
    }

    fn projection_type(&mut self, s: V, st: V, n: Name, i: u32, check: bool) -> Result<V> {
        let st = self.whnf(st)?;
        let Val::Neutral(Head::Const(sn, ls, _), sp) = self.view().val(st) else {
            return Err(self.projection_error(s, n, i, "projection from non-structure"));
        };
        if sn != n {
            return Err(self.projection_error(s, n, i, "projection structure name mismatch"));
        }
        let d = self.view().decl(n)?;
        if check {
            if d.unsafe_ && !self.unsafe_ {
                return Err(format!(
                    "invalid declaration, it uses unsafe declaration '{}'",
                    self.view().name(n)
                )
                .into());
            }
            if d.partial && !self.unsafe_ {
                return Err(format!(
                    "invalid declaration, safe declaration must not contain partial declaration '{}'",
                    self.view().name(n)
                )
                .into());
            }
        }
        let Kind::Inductive {
            params,
            indices,
            ref ctors,
            result,
            ..
        } = d.kind
        else {
            return Err(self.projection_error(s, n, i, "projection from non-inductive"));
        };
        if indices != 0 {
            return Err(self.projection_error(s, n, i, "projection from an indexed family"));
        }
        if ctors.len() != 1 || self.view().spine_len(sp) as usize != params {
            return Err(self.projection_error(s, n, i, "invalid structure projection"));
        }
        // An owner declared in `Prop` projects as a proposition at every
        // instance; otherwise the instance's own sort decides.
        let prop = check && (self.t.level_eq(result, 0) || self.is_prop_type(st)?);
        let mut ty = Ty::Value(self.const_type(ctors[0], ls)?);
        let start = self.s.spines[sp as usize].start as usize;
        for idx in 0..params {
            let a = self.s.spine_args[start + idx];
            let pi = match self.ty_pi(ty) {
                Ok(pi) => pi,
                Err(_) => {
                    return Err(self.projection_error(s, n, i, "invalid structure projection"));
                }
            };
            ty = self.pi_apply(pi, a)?;
        }
        for f in 0..i {
            let pi = match self.ty_pi(ty) {
                Ok(pi) => pi,
                Err(_) => {
                    return Err(self.projection_error(s, n, i, "invalid structure projection"));
                }
            };
            let field = if self.pi_uses_binder(pi) {
                if prop {
                    let dom = self.pi_domain(pi)?;
                    if !self.is_prop_type(dom)? {
                        return Err(self.projection_error(
                            s,
                            n,
                            i,
                            "projection depends on data in Prop",
                        ));
                    }
                }
                self.project(s, n, f)?
            } else {
                UNUSED
            };
            ty = self.pi_apply(pi, field)?;
        }
        let pi = match self.ty_pi(ty) {
            Ok(pi) => pi,
            Err(_) => {
                return Err(self.projection_error(s, n, i, "invalid structure projection"));
            }
        };
        let r = self.pi_domain(pi)?;
        if prop && !self.is_prop_type(r)? {
            return Err(self.projection_error(s, n, i, "data projection out of Prop"));
        }
        Ok(r)
    }

    /// Whether a Pi's (or lambda type's) body certainly does not mention its
    /// bound variable.
    fn binds_unused(&mut self, p: V) -> bool {
        match self.view().val(p) {
            Val::Pi(_, _, body) | Val::LamType(_, _, body) => self.view().mask(body) & 1 == 0,
            _ => false,
        }
    }

    // ------------------------------------------------------------ inference

    /// Infer the type of term `e` under `env`; with `check`,
    /// fully check it.
    fn infer(&mut self, check: bool, env: EnvId, e: Expr) -> Result<V> {
        #[cfg(debug_assertions)]
        debug_assert!((e as usize) < self.frozen_len);
        match *self.view().node(e) {
            Node::Bound(i) => {
                let v = self.view().lookup(env, i)?;
                if check {
                    if let Val::Neutral(Head::Var(_, ty), 0) = self.view().val(v) {
                        return Ok(ty);
                    }
                    self.checked_type(v)
                } else {
                    self.value_type(v)
                }
            }
            Node::Free(i) => {
                let v = self.local(i)?;
                self.value_type(v)
            }
            Node::Sort(l) => {
                let l = self.import_level(l);
                let l = self.subst_level(env, l);
                if check && !self.s.u.level_allowed(l, &self.params) {
                    return Err(crate::error::undefined_universe(self.env, &self.s.u.levels, l, &self.params).into());
                }
                let l = self.s.u.succ(l);
                Ok(self.sort(l))
            }
            Node::Const(n, ref us) => {
                let mono = us.is_empty();
                let key = pack(if mono { NONE } else { self.s.envs[env.0 as usize].subst }, e);
                if let Some((t, levels, checked)) = self.s.const_infer.get(key) {
                    if check && checked != self.scope {
                        self.check_constant(n, levels)?;
                        self.s.const_infer.insert(key, (t, levels, self.scope));
                    }
                    return Ok(t);
                }
                let levels = if mono {
                    List(0)
                } else {
                    let levels = self.const_levels(e);
                    self.subst_list(env, levels)
                };
                if check {
                    self.check_constant(n, levels)?;
                }
                let t = self.const_type(n, levels)?;
                if (e as usize) < self.t.nodes.base_len() {
                    let checked = if check { self.scope } else { 0 };
                    self.s.const_infer.insert(key, (t, levels, checked));
                }
                Ok(t)
            }
            Node::Nat(_) => {
                let nat = self.view().known(self.known.nat, "Nat")?;
                Ok(self.named(nat, &[]))
            }
            Node::Str(_) => self.string_type(),
            _ => {
                self.heartbeat()?;
                let meta = self.view().meta(e);
                let cacheable = meta.free == 0;
                if !cacheable && check && meta.short_bound() == 0 {
                    let root = self.view().root_of(env);
                    let key = pack(root.0, e);
                    if let Some(t) = self.local_infer.get(key) {
                        return Ok(t);
                    }
                    let t = self.guarded(|en| en.infer_compound(true, root, e))?;
                    self.local_infer.insert(key, t);
                    return Ok(t);
                }
                let closed = meta.short_bound() == 0;
                // Safe checks of closed, monomorphic terms can share a scope.
                // Unsafe checks use their own scope, even for these terms.
                let scope = if !check {
                    0
                } else if !self.unsafe_ && closed && !meta.polymorphic {
                    ANY_SCOPE
                } else {
                    self.scope
                };
                if !cacheable {
                    return self.guarded(|en| en.infer_compound(check, env, e));
                }
                let key = self.fast_key_env_with_meta(env, e, meta)?;
                if let Some((t, s)) = self.s.infer.get(pack(key.0, e))
                    && (!check || s == scope)
                {
                    return Ok(t);
                }
                let t = self.guarded(|en| en.infer_compound(check, key, e))?;
                self.s.infer.insert(pack(key.0, e), (t, scope));
                Ok(t)
            }
        }
    }

    fn infer_compound(&mut self, check: bool, env: EnvId, e: Expr) -> Result<V> {
        match *self.view().node(e) {
            Node::App(..) => {
                let (mut buf, mut spill) = ([0; SPINE], Vec::new());
                let (mut head, mut args) = self.view().peel_apps(e, &mut buf, &mut spill);
                // Lean's type checker descends through the function of each application. The
                // engine peels that spine iteratively, so charge its depth before checking it.
                if self.depth.saturating_add(u32::try_from(args.len()).unwrap_or(u32::MAX)) > self.depth_limit {
                    return Err(Error::Unsupported(crate::error::Diagnostic::resource(
                        KernelException::DeepRecursion,
                        "recursion depth limit exceeded",
                    )).into());
                }
                let mut head_env = env;
                let mut args_len = args.len();
                if !check {
                    loop {
                        let Node::Lam(dom, body) = *self.view().node(head) else {
                            break;
                        };
                        if args_len == 0 {
                            break;
                        }
                        let arg = args[args_len - 1];
                        let _ = self.eval(head_env, dom)?;
                        let av = if self.view().mask(body) & 1 != 0 {
                            self.eval(env, arg)?
                        } else {
                            UNUSED
                        };
                        head_env = self.extend(head_env, av);
                        head = body;
                        args_len -= 1;
                    }
                    args = &args[..args_len];
                    if args.is_empty() {
                        return self.infer(false, head_env, head);
                    }
                } else if args.len() == 1
                    && let Node::Lam(dom, body) = *self.view().node(head)
                {
                    // Direct checking of a single beta-redex `(fun x : dom => body) arg`:
                    // checks `dom`, checks `body` under fresh `x : dom`, and checks `arg : dom`.
                    // When the inferred body type `bt` is closed, it cannot mention `x`, so
                    // return `bt` directly without building `Val::LamType` or re-inferring `body`.
                    let dt = self.infer(true, env, dom)?;
                    self.source_sort_level(dt, env, dom)?;
                    let dv = self.eval(env, dom)?;
                    let bt = self
                        .under(dv, |en, x| {
                            let inner = en.extend(env, x);
                            en.infer(true, inner, body)
                        })
                        .map_err(|failure| diagnostic::source_binder(failure, head))?;
                    let a = args[0];
                    let previous = self.eager;
                    self.eager |= self.view().is_eager_argument(a);
                    let r = match self.infer(true, env, a) {
                        Ok(at) => self.conv_types(dv, at),
                        Err(err) => Err(err),
                    };
                    self.eager = previous;
                    if !r? {
                        let at = self.infer(true, env, a)?;
                        let fn_type = Ty::Value(self.push(Val::LamType(dv, env, body)));
                        return Err(self.diagnostic(DiagnosticKind::Mismatch(Mismatch {
                            e,
                            a,
                            dom: dv,
                            at,
                            fn_type,
                            env,
                            remaining: 0,
                        })));
                    }
                    if self.closed(bt) {
                        return Ok(bt);
                    }
                    let av = if self.view().mask(body) & 1 != 0 {
                        self.eval(env, a)?
                    } else {
                        UNUSED
                    };
                    let inner = self.extend(env, av);
                    return self.infer(false, inner, body);
                }
                let mut t = Ty::Value(self.infer(check, head_env, head)?);
                for (position, &a) in args.iter().rev().enumerate() {
                    let pi = match self.ty_pi(t) {
                        Ok(pi) => pi,
                        Err(Failure::Error(error)) if matches!(error.exception(), KernelException::Other(msg) if msg == "function type expected") =>
                        {
                            let mut function = e;
                            for _ in 0..args.len() - position - 1 {
                                if let Node::App(f, _) = *self.view().node(function) {
                                    function = f;
                                }
                            }
                            return Err(self.diagnostic(DiagnosticKind::FunExpected {
                                expr: DiagnosticExpr::Source(env, function),
                                error: "function type expected".into(),
                            }));
                        }
                        Err(error) => return Err(error),
                    };
                    if check {
                        let dom = self.pi_domain(pi)?;
                        self.check_argument(e, env, a, dom, t, args.len() - position - 1)?;
                    }
                    let av = if self.pi_uses_binder(pi) {
                        self.eval(env, a)?
                    } else {
                        UNUSED
                    };
                    t = self.pi_apply(pi, av)?;
                }
                self.ty_value(t)
            }
            Node::Lam(dom, body) => {
                if check {
                    let dt = self.infer(true, env, dom)?;
                    self.source_sort_level(dt, env, dom)?;
                }
                let dv = self.eval(env, dom)?;
                if check {
                    let result = self.under(dv, |en, x| {
                        let inner = en.extend(env, x);
                        en.infer(true, inner, body)
                    });
                    result.map_err(|failure| diagnostic::source_binder(failure, e))?;
                }
                Ok(self.push(Val::LamType(dv, env, body)))
            }
            Node::Pi(dom, body) => {
                let dt = self.infer(check, env, dom)?;
                let l1 = self.source_sort_level(dt, env, dom)?;
                let dv = self.eval(env, dom)?;
                let result = self.under(dv, |en, x| {
                    let inner = en.extend(env, x);
                    let bt = en.infer(check, inner, body)?;
                    en.source_sort_level(bt, inner, body)
                });
                let l2 = result.map_err(|failure| diagnostic::source_binder(failure, e))?;
                let l = self.s.u.imax(l1, l2);
                Ok(self.sort(l))
            }
            Node::Let(ty, value, body) => {
                if check {
                    let tt = self.infer(true, env, ty)?;
                    self.source_sort_level(tt, env, ty)?;
                    let vt = self.infer(true, env, value)?;
                    let tv = self.eval(env, ty)?;
                    if !self.conv_types(tv, vt)? {
                        return Err(self.diagnostic(DiagnosticKind::LetTypeMismatch {
                            binder: e,
                            given_type: vt,
                            expected_type: tv,
                        }));
                    }
                }
                let v = self.eval(env, value)?;
                let inner = self.extend(env, v);
                self.infer(check, inner, body)
            }
            Node::Proj(n, i, s) => {
                let st = self.infer(check, env, s)?;
                let sv = self.eval(env, s)?;
                match self.projection_type(sv, st, n, i, check) {
                    Err(Failure::Diagnostic(diagnostic))
                        if matches!(diagnostic.kind, DiagnosticKind::InvalidProj { .. }) =>
                    {
                        let DiagnosticKind::InvalidProj { error, .. } = diagnostic.kind else {
                            unreachable!();
                        };
                        Err(self.diagnostic(DiagnosticKind::InvalidProj {
                            expr: DiagnosticExpr::Source(env, e),
                            error,
                        }))
                    }
                    result => result,
                }
            }
            _ => unreachable!("infer_compound of a leaf"),
        }
    }

    /// Check argument `a` of application `e` against domain `dom`.
    fn check_argument(
        &mut self,
        e: Expr,
        env: EnvId,
        a: Expr,
        dom: V,
        fn_type: Ty,
        remaining: usize,
    ) -> Result<()> {
        let previous = self.eager;
        self.eager |= self.view().is_eager_argument(a);
        let r = match self.infer(true, env, a) {
            Ok(at) => self.conv_types(dom, at),
            Err(e) => Err(e),
        };
        self.eager = previous;
        if r? {
            return Ok(());
        }
        let at = self.infer(true, env, a)?;
        Err(self.diagnostic(DiagnosticKind::Mismatch(Mismatch {
            e,
            a,
            dom,
            at,
            fn_type,
            env,
            remaining,
        })))
    }

    // ------------------------------------------------------------ conversion

    /// Definitional equality of two types (or two terms of a common type).
    fn conv_types(&mut self, x: V, y: V) -> Result<bool> {
        if x == y {
            return Ok(true);
        }
        self.conv(x, y)
    }

    /// Conversion iterates over steps that replace the compared pair by an
    /// equivalent one (unfolding, reduction, proof irrelevance), so the
    /// native stack does not grow with the length of a reduction sequence.
    /// Every pair visited this way has the same verdict and is cached with it.
    fn conv(&mut self, x: V, y: V) -> Result<bool> {
        let (mut x, mut y) = (x, y);
        let mut visited = SmallVec::<[u64; 4]>::new();
        let eager = usize::from(self.eager);
        let verdict = loop {
            if x == y || self.same_closure(x, y)? {
                break true;
            }
            self.charge_probe()?;
            let key = if x < y {
                pack(x.0, y.0)
            } else {
                pack(y.0, x.0)
            };
            if self.s.equal[eager].get(key).is_some() {
                break true;
            }
            if self.s.unequal[eager].get(key).is_some() {
                break false;
            }
            visited.push(key);
            match self.guarded(|en| en.conv_step(x, y))? {
                Step::Done(r) => break r,
                Step::Next(a, b) => (x, y) = (a, b),
            }
        };
        for key in visited {
            if verdict {
                self.s.equal[eager].insert(key, ());
            } else {
                self.s.unequal[eager].insert(key, ());
            }
        }
        Ok(verdict)
    }

    /// Two closures of the same terms whose environments give the variables
    /// those terms mention the same values.
    fn same_closure(&mut self, x: V, y: V) -> Result<bool> {
        let ((d1, e1, b1), (d2, e2, b2)) = match (self.view().val(x), self.view().val(y)) {
            (Val::Lam(a, e, b), Val::Lam(c, f, d)) | (Val::Pi(a, e, b), Val::Pi(c, f, d)) => {
                ((a, e, b), (c, f, d))
            }
            _ => return Ok(false),
        };
        if d1 != d2 || b1 != b2 {
            return Ok(false);
        }
        if e1 == e2 {
            return Ok(true);
        }
        if self.s.envs[e1.0 as usize].subst != self.s.envs[e2.0 as usize].subst {
            return Ok(false);
        }
        let (md, mb) = (self.view().mask(d1), self.view().mask(b1));
        if md == ALL_VARIABLES || mb == ALL_VARIABLES {
            return Ok(false);
        }
        self.view().env_agree(e1, e2, md | (mb >> 1))
    }

    fn conv_step(&mut self, x: V, y: V) -> Result<Step> {
        match (self.view().val(x), self.view().val(y)) {
            (Val::Sort(a), Val::Sort(b)) => return Ok(Step::Done(self.level_eq(a, b))),
            (Val::Nat(a), Val::Nat(b)) => {
                return Ok(Step::Done(
                    self.s.nats[a as usize] == self.s.nats[b as usize],
                ));
            }
            (Val::Str(a), Val::Str(b)) => {
                return Ok(Step::Done(*self.view().node(a) == *self.view().node(b)));
            }
            (Val::Lam(..), Val::Lam(..)) => return self.conv_lambdas(x, y).map(Step::Done),
            _ => {}
        }
        if self.view().is_pi(x) && self.view().is_pi(y) {
            return self.conv_pis(x, y).map(Step::Done);
        }
        // `succ a =?= n+1` compares `a =?= n` once; a literal is never
        // unfolded further here.
        if self.view().has_nat_predecessor(x) && self.view().has_nat_predecessor(y) {
            let (px, py) = (self.nat_predecessor(x), self.nat_predecessor(y));
            return Ok(Step::Next(px, py));
        }
        if self.view().nat_zero(x) && self.view().nat_zero(y) {
            return Ok(Step::Done(true));
        }
        let neutrals =
            matches!(self.view().val(x), Val::Neutral(..)) && matches!(self.view().val(y), Val::Neutral(..));
        if neutrals && !self.view().reducible(x) {
            if self.same_head(x, y) && self.conv_spines(x, y)? {
                return Ok(Step::Done(true));
            }
            if let (
                Val::Neutral(Head::Proj(nx, ix, sx), spx),
                Val::Neutral(Head::Proj(ny, iy, sy), spy),
            ) = (self.view().val(x), self.view().val(y))
                && nx == ny
                && ix == iy
                && sx != sy
                && self.view().spine_len(spx) == self.view().spine_len(spy)
                && self.conv(sx, sy)?
                && self.conv_spines(x, y)?
            {
                return Ok(Step::Done(true));
            }
        }
        if self.view().reducible(x) || self.view().reducible(y) {
            return self.conv_delta(x, y);
        }
        self.conv_cold(x, y)
    }

    /// The predecessor of a value `has_nat_predecessor` holds of.
    fn nat_predecessor(&mut self, v: V) -> V {
        match self.view().val(v) {
            Val::Nat(i) => {
                let n = &*self.s.nats[i as usize] - BigUint::one();
                self.nat(n)
            }
            Val::Neutral(_, sp) => self.view().args(sp)[0],
            _ => unreachable!("predecessor of a value without one"),
        }
    }

    /// Whether levels `a` and `b` are equivalent, decided once per pair.
    fn level_eq(&mut self, a: Level, b: Level) -> bool {
        if a == b {
            return true;
        }
        let key = (a.min(b), a.max(b));
        if let Some(&r) = self.s.level_eqs.get(&key) {
            return r;
        }
        let r = self.s.u.level_eq(a, b);
        self.s.level_eqs.insert(key, r);
        r
    }

    fn levels_eq(&mut self, a: List, b: List) -> bool {
        if a == b {
            return true;
        }
        let n = self.view().levels(a).len();
        if n != self.view().levels(b).len() {
            return false;
        }
        for i in 0..n {
            let (u, v) = (self.view().levels(a)[i], self.view().levels(b)[i]);
            if !self.level_eq(u, v) {
                return false;
            }
        }
        true
    }

    fn same_head(&mut self, x: V, y: V) -> bool {
        let (Val::Neutral(hx, _), Val::Neutral(hy, _)) = (self.view().val(x), self.view().val(y)) else {
            return false;
        };
        match (hx, hy) {
            (Head::Const(a, la, _), Head::Const(b, lb, _)) => a == b && self.levels_eq(la, lb),
            _ => hx == hy,
        }
    }

    /// Whether `x` and `y` are equal by structure, comparing at most `budget`
    /// pairs: known equal, or equal heads with congruent spines, closures with
    /// congruent domains and bodies, equal sorts and literals. Nothing is
    /// reduced.
    fn congruent(&mut self, x: V, y: V, budget: &mut u32) -> Result<bool> {
        if x == y {
            return Ok(true);
        }
        if *budget == 0 {
            return Ok(false);
        }
        *budget -= 1;
        let key = if x < y {
            pack(x.0, y.0)
        } else {
            pack(y.0, x.0)
        };
        let eager = usize::from(self.eager);
        if self.s.equal[eager].get(key).is_some() || self.same_closure(x, y)? {
            return Ok(true);
        }
        if self.s.incongruent[eager].get(key).is_some() {
            return Ok(false);
        }
        let r = self.congruent_step(x, y, budget)?;
        self.s.record_congruence(eager, key, r, *budget > 0);
        Ok(r)
    }

    /// Opened lambda bodies have no checked common type at this point, so
    /// their structural comparison cannot use a cached conversion verdict.
    fn congruent_body(&mut self, x: V, y: V, budget: &mut u32) -> Result<bool> {
        if x == y {
            return Ok(true);
        }
        if *budget == 0 {
            return Ok(false);
        }
        *budget -= 1;
        if self.same_closure(x, y)? {
            return Ok(true);
        }
        self.congruent_step(x, y, budget)
    }

    fn congruent_step(&mut self, x: V, y: V, budget: &mut u32) -> Result<bool> {
        match (self.view().val(x), self.view().val(y)) {
            (Val::Neutral(hx, sx), Val::Neutral(hy, sy)) => {
                if self.view().spine_len(sx) != self.view().spine_len(sy) {
                    return Ok(false);
                }
                match (hx, hy) {
                    (Head::Proj(nx, ix, rx), Head::Proj(ny, iy, ry)) => {
                        if nx != ny || ix != iy || !self.congruent(rx, ry, budget)? {
                            return Ok(false);
                        }
                    }
                    _ => {
                        if !self.same_head(x, y) {
                            return Ok(false);
                        }
                    }
                }
                if sx != sy {
                    let (ax, ay, len) = (
                        self.s.spines[sx as usize].start as usize,
                        self.s.spines[sy as usize].start as usize,
                        self.s.spines[sx as usize].len as usize,
                    );
                    for i in 0..len {
                        let (a, b) = (self.s.spine_args[ax + i], self.s.spine_args[ay + i]);
                        if !self.congruent(a, b, budget)? {
                            return Ok(false);
                        }
                    }
                }
                Ok(true)
            }
            (Val::Sort(a), Val::Sort(b)) => Ok(self.level_eq(a, b)),
            (Val::Nat(a), Val::Nat(b)) => Ok(self.s.nats[a as usize] == self.s.nats[b as usize]),
            (Val::Lam(..), Val::Lam(..)) | (Val::Pi(..), Val::Pi(..)) => {
                let (dx, dy) = (self.lam_domain(x)?, self.lam_domain(y)?);
                if !self.congruent(dx, dy, budget)? {
                    return Ok(false);
                }
                let lambda = matches!(self.view().val(x), Val::Lam(..));
                self.under(dx, |en, v| {
                    let (bx, by) = if lambda {
                        (en.apply(x, v)?, en.apply(y, v)?)
                    } else {
                        (en.instantiate(x, v)?, en.instantiate(y, v)?)
                    };
                    if lambda {
                        en.congruent_body(bx, by, budget)
                    } else {
                        en.congruent(bx, by, budget)
                    }
                })
            }
            _ => Ok(false),
        }
    }

    /// Compare two spines of equal heads.
    fn conv_spines(&mut self, x: V, y: V) -> Result<bool> {
        let ((_, sx), (_, sy)) = (self.view().spine(x), self.view().spine(y));
        if sx == sy {
            return Ok(true);
        }
        let (ax, lenx) = {
            let s = self.s.spines[sx as usize];
            (s.start as usize, s.len as usize)
        };
        let (ay, leny) = {
            let s = self.s.spines[sy as usize];
            (s.start as usize, s.len as usize)
        };
        if lenx != leny {
            return Ok(false);
        }
        // Ignorable arguments need no comparison: proofs, of the same
        // proposition once the other arguments are equal, and arguments the
        // definition never uses. Arguments are compared from the first to the
        // last: a pair that differs is usually found among the smaller leading
        // arguments.
        let ignorable = match self.view().val(x) {
            Val::Neutral(Head::Const(n, _, _), _) => self.signature(n)?.ignorable(),
            _ => 0,
        };
        for i in 0..lenx {
            if i < 64 && ignorable & (1 << i) != 0 {
                continue;
            }
            let (a, b) = (self.s.spine_args[ax + i], self.s.spine_args[ay + i]);
            if a != b && !self.conv(a, b)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Compare the spines of two equally headed terms before deciding to
    /// unfold them, each pair of arguments under its own step budget: true
    /// only when every pair is decided equal. Inside a probe, the spines are
    /// compared under the probe's remaining budget.
    fn probe_spines(&mut self, x: V, y: V) -> Result<bool> {
        if self.probe.is_some() {
            return self.conv_spines(x, y);
        }
        let ((_, sx), (_, sy)) = (self.view().spine(x), self.view().spine(y));
        if sx == sy {
            return Ok(true);
        }
        let (ax, lenx) = {
            let s = self.s.spines[sx as usize];
            (s.start as usize, s.len as usize)
        };
        let (ay, leny) = {
            let s = self.s.spines[sy as usize];
            (s.start as usize, s.len as usize)
        };
        if lenx != leny {
            return Ok(false);
        }
        let ignorable = match self.view().val(x) {
            Val::Neutral(Head::Const(n, _, _), _) => self.signature(n)?.ignorable(),
            _ => 0,
        };
        // From the first argument to the last: a pair that differs is
        // usually found among the smaller leading arguments.
        let mut decided = true;
        for i in 0..lenx {
            if i < 64 && ignorable & (1 << i) != 0 {
                continue;
            }
            let (a, b) = (self.s.spine_args[ax + i], self.s.spine_args[ay + i]);
            if a == b {
                continue;
            }
            self.probe = Some(PROBE_BUDGET);
            let r = self.conv(a, b);
            self.probe = None;
            if std::mem::take(&mut self.aborted) {
                decided = false;
                continue;
            }
            if !r? {
                return Ok(false);
            }
        }
        Ok(decided)
    }

    fn conv_delta(&mut self, x: V, y: V) -> Result<Step> {
        // Let-bound locals, and projections out of definitions, reduce
        // before any comparison of heads.
        if self.view().reduces_first(x)
            && let Some(r) = self.step(x, false)?
        {
            return Ok(Step::Next(r, y));
        }
        if self.view().reduces_first(y)
            && let Some(r) = self.step(y, false)?
        {
            return Ok(Step::Next(x, r));
        }
        // Equally headed definitions: compare the arguments first, as equal
        // arguments make equal applications. Arguments of the same structure
        // are found without reducing them; regular definitions, which may be
        // costly to unfold, then have their arguments compared in full, both
        // under a budget.
        let same = self.same_head(x, y);
        let rank = self.view().delta_rank(x).0;
        let mut budget = PROBE_BUDGET;
        if same
            && rank > 0
            && (self.congruent(x, y, &mut budget)? || self.probe_spines(x, y)?)
        {
            return Ok(Step::Done(true));
        }
        if let Some(r) = self.proof_irrelevant(x, y)? {
            return Ok(Step::Done(r));
        }
        if self.view().is_eliminator(x)
            && let Some(r) = self.step(x, false)?
        {
            return Ok(Step::Next(r, y));
        }
        if self.view().is_eliminator(y)
            && let Some(r) = self.step(y, false)?
        {
            return Ok(Step::Next(x, r));
        }
        match (self.view().is_definition(x), self.view().is_definition(y)) {
            (true, true) => {
                let (rx, ry) = (self.view().delta_rank(x), self.view().delta_rank(y));
                let (sx, sy) = if self.same_head(x, y) || rx == ry {
                    (self.delta_step(x)?, self.delta_step(y)?)
                } else if rx > ry {
                    (self.delta_step(x)?, None)
                } else {
                    (None, self.delta_step(y)?)
                };
                match (sx, sy) {
                    (None, None) => {
                        // The preferred side did not unfold; try the other.
                        let (sx, sy) = (self.delta_step(x)?, self.delta_step(y)?);
                        if sx.is_some() || sy.is_some() {
                            return Ok(Step::Next(sx.unwrap_or(x), sy.unwrap_or(y)));
                        }
                    }
                    (sx, sy) => return Ok(Step::Next(sx.unwrap_or(x), sy.unwrap_or(y))),
                }
            }
            (true, false) => {
                if let Some(r) = self.delta_step(x)? {
                    return Ok(Step::Next(r, y));
                }
            }
            (false, true) => {
                if let Some(r) = self.delta_step(y)? {
                    return Ok(Step::Next(x, r));
                }
            }
            (false, false) => {}
        }
        if same && self.conv_spines(x, y)? {
            return Ok(Step::Done(true));
        }
        if let (
            Val::Neutral(Head::Proj(nx, ix, sx), spx),
            Val::Neutral(Head::Proj(ny, iy, sy), spy),
        ) = (self.view().val(x), self.view().val(y))
            && nx == ny
            && ix == iy
            && sx != sy
            && self.view().spine_len(spx) == self.view().spine_len(spy)
            && self.conv(sx, sy)?
            && self.conv_spines(x, y)?
        {
            return Ok(Step::Done(true));
        }
        self.conv_cold(x, y)
    }

    fn conv_cold(&mut self, x: V, y: V) -> Result<Step> {
        if let Some(r) = self.proof_irrelevant(x, y)? {
            return Ok(Step::Done(r));
        }
        match (self.view().val(x), self.view().val(y)) {
            (Val::Lam(..), Val::Lam(..)) => return self.conv_lambdas(x, y).map(Step::Done),
            (Val::Lam(..), Val::Neutral(..)) => return self.conv_eta(x, y).map(Step::Done),
            (Val::Neutral(..), Val::Lam(..)) => return self.conv_eta(y, x).map(Step::Done),
            (Val::Nat(_), Val::Neutral(..)) => {
                let c = self.nat_constructor(x)?;
                return Ok(Step::Next(c, y));
            }
            (Val::Neutral(..), Val::Nat(_)) => {
                let c = self.nat_constructor(y)?;
                return Ok(Step::Next(x, c));
            }
            (Val::Str(_), Val::Neutral(..)) => {
                if let Some(c) = self.string_constructor(x)? {
                    let c = self.whnf(c)?;
                    return Ok(Step::Next(c, y));
                }
            }
            (Val::Neutral(..), Val::Str(_)) => {
                if let Some(c) = self.string_constructor(y)? {
                    let c = self.whnf(c)?;
                    return Ok(Step::Next(x, c));
                }
            }
            _ => {}
        }
        if self.conv_structure_eta(x, y)? || self.conv_structure_eta(y, x)? {
            return Ok(Step::Done(true));
        }
        self.conv_unit(x, y).map(Step::Done)
    }

    /// `Some(verdict)` when `x` is a proof: proofs of the same proposition are equal.
    fn proof_irrelevant(&mut self, x: V, y: V) -> Result<Option<bool>> {
        if self.view().is_type_or_literal(x)
            || self.view().is_type_or_literal(y)
            || self.static_proof(x)? == Some(false)
            || self.static_proof(y)? == Some(false)
        {
            return Ok(None);
        }
        let tx = self.value_type(x)?;
        if !self.is_prop_type(tx)? {
            return Ok(None);
        }
        let ty = self.value_type(y)?;
        self.conv_types(tx, ty).map(Some)
    }

    /// Whether a constant application or variable is a proof, when its type decides it.
    fn static_proof(&mut self, v: V) -> Result<Option<bool>> {
        match self.view().val(v) {
            Val::Neutral(Head::Const(n, _, _), sp) => {
                let k = self.view().spine_len(sp);
                if k >= 64 {
                    return Ok(None);
                }
                let sig = self.signature(n)?;
                Ok((sig.known & (1 << k) != 0).then_some(sig.proofs & (1 << k) != 0))
            }
            Val::Neutral(Head::Var(_, ty), 0) => {
                if matches!(self.view().val(ty), Val::Sort(_)) {
                    return Ok(Some(false));
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    /// The signature of constant `n`, computed at its own universe
    /// parameters: a level that is zero (or positive) for every value of the
    /// parameters is so at every instance. Universe levels do not depend on
    /// terms, so the sorts computed on fresh variables are the sorts at any
    /// arguments.
    fn signature(&mut self, n: Name) -> Result<Signature> {
        if let Some(&sig) = self.s.signatures.get(&n) {
            return Ok(sig);
        }
        let sig = match self.declared_signature(n) {
            Ok(sig) => sig,
            Err(error) if self.aborted || self.budget.spent() => return Err(error),
            Err(_) => Signature::default(),
        };
        let sig = Signature {
            absent: self.absent_arguments(n),
            ..sig
        };
        self.s.signatures.insert(n, sig);
        Ok(sig)
    }

    /// The signature computed from constant `n`'s type at its own universe
    /// parameters.
    fn declared_signature(&mut self, n: Name) -> Result<Signature> {
        let levels = self.s.u.param_levels(&self.view().decl(n)?.params);
        let l = self.list(&levels);
        let t = self.const_type(n, l)?;
        self.telescope_signature(t, 0)
    }

    /// The arguments below 64 of a definition that its value, a function of
    /// them, and the rest of its type after them never mention. The
    /// definition must be one `definition` unfolds.
    fn absent_arguments(&mut self, n: Name) -> u64 {
        let Ok(d) = self.view().decl(n) else {
            return 0;
        };
        let Kind::Definition { value, .. } = d.kind else {
            return 0;
        };
        if d.unsafe_ || d.partial {
            return 0;
        }
        let (mut body, mut arity) = (value, 0);
        while arity < 64
            && let Node::Lam(_, b) = *self.view().node(body)
        {
            body = b;
            arity += 1;
        }
        let used = self.view().mask(body);
        if used == ALL_VARIABLES {
            return 0;
        }
        let (mut ty, mut absent) = (d.ty, 0);
        for i in 0..arity {
            let Node::Pi(_, rest) = *self.view().node(ty) else {
                break;
            };
            if used >> (arity - 1 - i) & 1 == 0 && self.view().mask(rest) & 1 == 0 {
                absent |= 1 << i;
            }
            ty = rest;
        }
        absent
    }

    fn telescope_signature(&mut self, t: V, k: u32) -> Result<Signature> {
        let mut sig = Signature::default();
        if k >= 64 {
            return Ok(sig);
        }
        let level = self.type_level(t)?;
        if self.level_eq(level, 0) {
            sig.known |= 1 << k;
            sig.proofs |= 1 << k;
        } else if self.s.u.positive(level) {
            sig.known |= 1 << k;
        }
        let w = self.whnf(t)?;
        if !self.view().is_pi(w) {
            return Ok(sig);
        }
        let dom = self.lam_domain(w)?;
        let dom_level = self.type_level(dom)?;
        if self.level_eq(dom_level, 0) {
            sig.argument_props |= 1 << k;
        }
        let rest = self.under(dom, |en, x| {
            let body = en.instantiate(w, x)?;
            en.telescope_signature(body, k + 1)
        })?;
        sig.argument_props |= rest.argument_props;
        sig.known |= rest.known;
        sig.proofs |= rest.proofs;
        Ok(sig)
    }

    fn conv_pis(&mut self, mut x: V, mut y: V) -> Result<bool> {
        let saved_d = self.d;
        let res = (|| -> Result<bool> {
            loop {
                if x == y || self.same_closure(x, y)? {
                    return Ok(true);
                }
                if self.depth + (self.d - saved_d) >= self.depth_limit {
                    return Err(Error::Unsupported(crate::error::Diagnostic::resource(
                        KernelException::DeepRecursion,
                        "recursion depth limit exceeded",
                    ))
                    .into());
                }
                let dx = self.lam_domain(x)?;
                let dy = self.lam_domain(y)?;
                if dx != dy && !self.conv(dx, dy)? {
                    return Ok(false);
                }
                let v = if self.binds_unused(x) && self.binds_unused(y) {
                    UNUSED
                } else {
                    let v = self.fresh(self.d, dx);
                    self.d += 1;
                    v
                };
                x = self.instantiate(x, v)?;
                y = self.instantiate(y, v)?;
                if !self.view().is_pi(x) || !self.view().is_pi(y) {
                    return self.conv(x, y);
                }
            }
        })();
        self.d = saved_d;
        res
    }

    /// The type of a lambda's body at variable `v`, by full inference.
    fn body_type(&mut self, lam: V, v: V) -> Result<V> {
        let Val::Lam(_, env, body) = self.view().val(lam) else {
            unreachable!("body_type of a non-lambda")
        };
        let env = self.extend(env, v);
        self.infer(true, env, body)
    }

    /// Lambda denotations collapse to the proof element over empty domains, so
    /// at the innermost level of two lambda telescopes the bodies must have a
    /// common, fully checked type before they are compared.
    fn conv_lambdas(&mut self, mut x: V, mut y: V) -> Result<bool> {
        let saved_d = self.d;
        let res = (|| -> Result<bool> {
            loop {
                if x == y || self.same_closure(x, y)? {
                    return Ok(true);
                }
                if self.depth + (self.d - saved_d) >= self.depth_limit {
                    return Err(Error::Unsupported(crate::error::Diagnostic::resource(
                        KernelException::DeepRecursion,
                        "recursion depth limit exceeded",
                    ))
                    .into());
                }
                let dx = self.lam_domain(x)?;
                let dy = self.lam_domain(y)?;
                if dx != dy && !self.conv(dx, dy)? {
                    return Ok(false);
                }
                let v = self.fresh(self.d, dx);
                self.d += 1;
                let bx = self.apply(x, v)?;
                let by = self.apply(y, v)?;
                if !matches!(
                    (self.view().val(bx), self.view().val(by)),
                    (Val::Lam(..), Val::Lam(..))
                ) {
                    let tx = self.body_type(x, v)?;
                    let ty = self.body_type(y, v)?;
                    if !self.conv_types(tx, ty)? {
                        return Ok(false);
                    }
                    return self.conv(bx, by);
                }
                x = bx;
                y = by;
            }
        })();
        self.d = saved_d;
        res
    }

    /// Eta: a lambda against a neutral `other`, whose function type must have
    /// the lambda's domain; then the bodies as in `conv_lambdas`.
    fn conv_eta(&mut self, lam: V, other: V) -> Result<bool> {
        let t = self.value_type(other)?;
        let t = self.whnf(t)?;
        if !self.view().is_pi(t) {
            return Ok(false);
        }
        let dl = self.lam_domain(lam)?;
        let dt = self.lam_domain(t)?;
        if !self.conv(dl, dt)? {
            return Ok(false);
        }
        self.under(dl, |en, v| {
            let bl = en.apply(lam, v)?;
            let bo = en.apply(other, v)?;
            let tl = en.body_type(lam, v)?;
            let to = en.checked_type(bo)?;
            if !en.conv_types(tl, to)? {
                return Ok(false);
            }
            en.conv(bl, bo)
        })
    }

    /// Eta for structures: a constructor application `y` against any `x` of
    /// the same structure type.
    fn conv_structure_eta(&mut self, x: V, y: V) -> Result<bool> {
        let Val::Neutral(Head::Const(c, _, Class::Constructor), sp) = self.view().val(y) else {
            return Ok(false);
        };
        if self.view().is_type(x) {
            return Ok(false);
        }
        let Kind::Constructor {
            induct,
            params,
            fields,
        } = self.view().decl(c)?.kind
        else {
            return Ok(false);
        };
        if !self.view().nonrec_structure(induct) || self.view().spine_len(sp) as usize != add_arity(params, fields) {
            return Ok(false);
        }
        let tx = self.value_type(x)?;
        let ty = self.value_type(y)?;
        if !self.conv_types(tx, ty)? {
            return Ok(false);
        }
        let start = self.s.spines[sp as usize].start as usize;
        for f in 0..fields {
            let p = self.project(x, induct, f as u32)?;
            let field = self.s.spine_args[start + params + f];
            if !self.conv(p, field)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Terms of a field-free, index-free, non-recursive structure are equal.
    fn conv_unit(&mut self, x: V, y: V) -> Result<bool> {
        if self.view().is_type(x) || self.view().is_type(y) {
            return Ok(false);
        }
        let t = self.value_type(x)?;
        let t = self.whnf(t)?;
        let Val::Neutral(Head::Const(i, _, Class::Inductive), sp) = self.view().val(t) else {
            return Ok(false);
        };
        if !self.view().nonrec_structure(i) {
            return Ok(false);
        }
        let Kind::Inductive { params, ref ctors, .. } = self.view().decl(i)?.kind else {
            return Ok(false);
        };
        // The structure type is applied to exactly its parameters.
        if self.view().spine_len(sp) as usize != params {
            return Ok(false);
        }
        if !matches!(
            self.view().decl(ctors[0])?.kind,
            Kind::Constructor { fields: 0, .. }
        ) {
            return Ok(false);
        }
        let ty = self.value_type(y)?;
        self.conv_types(t, ty)
    }

    // ------------------------------------------------------------ read-back

    /// The term a value denotes at the current binder depth.
    fn quote(&mut self, v: V) -> Result<Expr> {
        self.guarded(|en| match en.view().val(v) {
            Val::Unused => Err("an unused argument was used".into()),
            Val::Sort(l) => {
                let l = en.export_level(l);
                Ok(en.t.node(Node::Sort(l)))
            }
            Val::Nat(i) => Ok(en.t.node(Node::Nat(en.s.nats[i as usize].clone()))),
            Val::Str(e) => Ok(e),
            Val::Lam(..) | Val::Pi(..) | Val::LamType(..) => {
                let dom = en.lam_domain(v)?;
                let de = en.quote(dom)?;
                let x = en.fresh(en.d, dom);
                en.d += 1;
                let result = en.quote_body(v, x);
                en.d -= 1;
                let be = match result {
                    Ok(body) => body,
                    Err(failure) => return Err(en.binder_failure(failure, dom)),
                };
                Ok(en.t.node(if matches!(en.view().val(v), Val::Lam(..)) {
                    Node::Lam(de, be)
                } else {
                    Node::Pi(de, be)
                }))
            }
            Val::Neutral(h, sp) => {
                let mut e = match h {
                    Head::Var(level, _) => {
                        if level >= en.d {
                            return Err("read-back of a variable out of scope".into());
                        }
                        en.t.node(Node::Bound(en.d - 1 - level))
                    }
                    Head::Local(id) => {
                        let index = en.s.locals[id as usize].index;
                        en.t.node(Node::Free(index))
                    }
                    Head::Proj(n, i, s) => {
                        let se = en.quote(s)?;
                        en.t.node(Node::Proj(n, i, se))
                    }
                    Head::Const(n, l, _) => {
                        let mut levels = en.view().levels(l).to_vec();
                        for i in 0..levels.len() {
                            levels[i] = en.export_level(levels[i]);
                        }
                        en.t.constant(n, &levels)
                    }
                };
                let Spine { start, len } = en.s.spines[sp as usize];
                for i in 0..len as usize {
                    let a = en.s.spine_args[start as usize + i];
                    let a = en.quote(a)?;
                    e = en.t.app(e, a);
                }
                Ok(e)
            }
        })
    }

    fn quote_body(&mut self, v: V, x: V) -> Result<Expr> {
        let body = if matches!(self.view().val(v), Val::Lam(..)) {
            self.apply(v, x)?
        } else {
            self.instantiate(v, x)?
        };
        self.quote(body)
    }

    // ------------------------------------------------------------ entry points

    /// Check a declaration's type telescope iteratively and return its sort level.
    pub(crate) fn check_decl_type(&mut self, ty: Expr) -> crate::check::Result<Level> {
        let r = self.check_telescope(ty);
        diagnostic::verdict(self, r)
    }

    /// The sort level of the closed telescope `e`, checking each domain under fresh locals from depth `saved_d` on.
    fn check_telescope_inner(&mut self, mut e: Expr, saved_d: u32) -> Result<Level> {
        let mut env = ROOT;
        let mut sorts = SmallVec::<[Level; 8]>::new();
        while let Node::Pi(dom, body) = *self.view().node(e) {
            if self.depth + (self.d - saved_d) >= self.depth_limit {
                return Err(Error::Unsupported(crate::error::Diagnostic::resource(
                    KernelException::DeepRecursion,
                    "recursion depth limit exceeded",
                ))
                .into());
            }
            let dt = self.infer(true, env, dom)?;
            let l1 = self.source_sort_level(dt, env, dom)?;
            sorts.push(l1);
            let dv = self.eval(env, dom)?;
            let x = self.fresh(self.d, dv);
            self.d += 1;
            env = self.extend(env, x);
            e = body;
        }
        let bt = self.infer(true, env, e)?;
        let mut l = self.source_sort_level(bt, env, e)?;
        for &l1 in sorts.iter().rev() {
            l = self.s.u.imax(l1, l);
        }
        Ok(l)
    }

    fn check_telescope(&mut self, ty: Expr) -> Result<Level> {
        if !matches!(*self.view().node(ty), Node::Pi(..)) || self.view().has_free(ty) {
            let tt = self.infer(true, ROOT, ty)?;
            return self.sort_level(tt);
        }
        let scope = if !self.unsafe_
            && self.view().meta(ty).short_bound() == 0
            && !self.view().polymorphic(ty)
        {
            ANY_SCOPE
        } else {
            self.scope
        };
        if let Some((t, s)) = self.s.infer.get(pack(ROOT.0, ty))
            && s == scope
        {
            return self.sort_level(t);
        }
        let saved_d = self.d;
        let res = self.check_telescope_inner(ty, saved_d);
        self.d = saved_d;
        match res {
            Ok(l) => {
                let sort = self.sort(l);
                self.s.infer.insert(pack(ROOT.0, ty), (sort, scope));
                Ok(l)
            }
            Err(Failure::Error(Error::Unsupported(d))) => Err(Failure::Error(Error::Unsupported(d))),
            Err(err) => {
                // Re-run recursively on error for exact structured diagnostic binders.
                let tt = self.infer(true, ROOT, ty)?;
                self.sort_level(tt).or(Err(err))
            }
        }
    }

    /// Check a declaration's value against its already-checked type by peeling
    /// matching `(Lam, Pi)` binders in lockstep.
    pub(crate) fn check_decl_value(&mut self, value: Expr, ty: Expr) -> crate::check::Result<bool> {
        let r = self.check_value(value, ty);
        diagnostic::verdict(self, r)
    }

    fn check_value(&mut self, value: Expr, ty: Expr) -> Result<bool> {
        if !matches!(
            (self.view().node(value), self.view().node(ty)),
            (Node::Lam(..), Node::Pi(..))
        ) {
            let vt = self.infer(true, ROOT, value)?;
            let tv = self.eval(ROOT, ty)?;
            return self.conv_types(vt, tv);
        }
        let saved_d = self.d;
        let mut env = ROOT;
        let mut v = value;
        let mut t = ty;
        let mut all_same = true;
        let mut doms = SmallVec::<[(V, EnvId, Expr); 8]>::new();
        let res = (|| -> Result<bool> {
            while let (&Node::Lam(a, body), &Node::Pi(b, tb)) =
                (self.view().node(v), self.view().node(t))
            {
                if self.depth + (self.d - saved_d) >= self.depth_limit {
                    return Err(Error::Unsupported(crate::error::Diagnostic::resource(
                        KernelException::DeepRecursion,
                        "recursion depth limit exceeded",
                    ))
                    .into());
                }
                if !all_same || a != b {
                    let dt = self.infer(true, env, a)?;
                    self.source_sort_level(dt, env, a)?;
                }
                let dv = self.eval(env, a)?;
                if a != b {
                    all_same = false;
                    doms.push((dv, env, b));
                }
                let x = self.fresh(self.d, dv);
                self.d += 1;
                env = self.extend(env, x);
                v = body;
                t = tb;
            }
            let vt = self.infer(true, env, v)?;
            for &(dv, denv, b) in &doms {
                let bv = self.eval(denv, b)?;
                if !self.conv_types(dv, bv)? {
                    return Ok(false);
                }
            }
            let tv = self.eval(env, t)?;
            self.conv_types(vt, tv)
        })();
        self.d = saved_d;
        res
    }

    /// Whether a store level is definitionally zero.
    pub(crate) fn is_level_zero(&mut self, l: Level) -> bool {
        self.level_eq(l, 0)
    }

    /// The value of a term without loose bound variables.
    pub(crate) fn eval_term(&mut self, e: Expr) -> crate::check::Result<V> {
        let r = self.eval(ROOT, e);
        diagnostic::verdict(self, r)
    }

    /// The type of a term without loose bound variables.
    pub(crate) fn infer_term(&mut self, check: bool, e: Expr) -> crate::check::Result<V> {
        let r = self.infer(check, ROOT, e);
        diagnostic::verdict(self, r)
    }

    #[cold]
    pub(crate) fn type_expected(
        &self,
        error: Error,
        expr: Expr,
        message: impl Into<String>,
    ) -> Error {
        if !matches!(error.exception(), KernelException::Other(text) if text == "type expected") {
            return error;
        }
        let lctx = self.diagnostic_context();
        Error::structured(KernelException::TypeExpected { lctx, expr }, message)
    }

    /// The sort level of a type value.
    pub(crate) fn level_of_sort(&mut self, v: V) -> crate::check::Result<Level> {
        let r = self.sort_level(v);
        diagnostic::verdict(self, r)
    }

    /// Whether `v` reduces to `Prop`.
    pub(crate) fn is_sort_zero(&mut self, v: V) -> crate::check::Result<bool> {
        let r = self.whnf(v);
        let w = diagnostic::verdict(self, r)?;
        Ok(matches!(self.view().val(w), Val::Sort(l) if self.level_eq(l, 0)))
    }

    /// The weak head normal form of a value.
    pub(crate) fn weak_head(&mut self, v: V) -> crate::check::Result<V> {
        let r = self.whnf(v);
        diagnostic::verdict(self, r)
    }

    /// Whether two types are definitionally equal.
    pub(crate) fn types_agree(&mut self, x: V, y: V) -> crate::check::Result<bool> {
        let r = self.conv_types(x, y);
        diagnostic::verdict(self, r)
    }

    /// The term a value denotes.
    pub(crate) fn read_back(&mut self, v: V) -> crate::check::Result<Expr> {
        let r = self.quote(v);
        diagnostic::verdict(self, r)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An engine over an empty environment.
    fn engine(environment: &Environment) -> Engine<'_> {
        Engine::new(
            Terms::new(),
            None,
            None,
            environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        )
    }

    /// A binder variable's level stays below `u32::MAX`.
    #[test]
    #[should_panic(expected = "binder depth overflow")]
    fn a_binder_variable_past_the_last_level_is_refused() {
        let environment = Environment::new();
        let mut en = engine(&environment);
        let ty = en.sort(0);
        en.fresh(u32::MAX, ty);
    }

    #[test]
    #[should_panic(expected = "declaration arity overflow")]
    fn arities_do_not_wrap() {
        add_arity(usize::MAX, 1);
    }

    /// The level pair packing to the universe table's empty marker interns like any other list.
    #[test]
    fn the_maximal_level_pair_interns_once() {
        let environment = Environment::new();
        let mut en = engine(&environment);
        let levels = [u32::MAX, u32::MAX];
        let list = en.list(&levels);
        assert_eq!(en.list(&levels), list);
        assert_eq!(en.view().levels(list), levels);
        assert_eq!(en.s.list2.len(), 0);
    }

    /// Local context identities never wrap onto a context whose locals the store still holds.
    #[test]
    #[should_panic(expected = "local context overflow")]
    fn local_contexts_do_not_wrap() {
        let mut store = Store::default();
        store.context = u32::MAX;
        store.new_local_context();
    }

    /// A spent heartbeat budget fails conversion at its first unfolding
    /// (`charge_probe`), and rejects the check even when the check goes on
    /// as if the comparison had not failed.
    #[test]
    fn a_limit_reached_in_conversion_rejects_the_check() {
        use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature};
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        let one = input.t.succ(0);
        let ty = input.t.node(Node::Sort(one));
        let [nat, zero, succ, two] = ["Nat", "Nat.zero", "Nat.succ", "two"].map(|n| input.env.name(n));
        let nt = input.t.constant(nat, &[]);
        let st = input.t.node(Node::Pi(nt, nt));
        let signature = |name, ty| Signature { name, params: vec![], ty };
        input.declare(Declaration::Inductive(InductiveBlock { params: 0, types: vec![Inductive {
            signature: signature(nat, ty), indices: 0, unsafe_: false,
            constructors: vec![Constructor { signature: signature(zero, nt), fields: 0, unsafe_: false },
                Constructor { signature: signature(succ, st), fields: 1, unsafe_: false }],
        }] })).unwrap();
        let (z, s) = (input.t.constant(zero, &[]), input.t.constant(succ, &[]));
        let literal = input.t.app(s, z);
        let literal = input.t.app(s, literal);
        input.declare(Declaration::Definition { signature: signature(two, nt), value: literal, hints: crate::env::Hints::Regular(1), safety: Safety::Safe }).unwrap();
        input.flush().unwrap();
        let mut en = Engine::new(std::mem::take(&mut input.t), None, None, &input.env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false);
        let unfolded = en.named(two, &[]);
        let value = en.eval(ROOT, literal).ok().unwrap();
        en.budget = crate::limits::Budget::from(crate::limits::Limits::spent());
        assert!(en.conv(unfolded, value).is_err());
        let caught = en.budget.finish(Ok(()));
        assert!(matches!(caught.unwrap_err().exception(), KernelException::DeterministicTimeout));
        en.budget = crate::limits::Budget::unlimited();
        assert!(en.conv(unfolded, value).ok().unwrap());
    }

    #[test]
    fn native_gcd_and_pow_on_two_zeros() {
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        input.read(include_bytes!("../tests/nat-init-4.35.0.ndjson").as_slice(), None).unwrap();
        let mut engine = Engine::new(
            std::mem::take(&mut input.t), None, None, &input.env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false,
        );
        let zero = engine.nat(BigUint::zero());
        for (name, expected) in [("Nat.gcd", 0u32), ("Nat.pow", 1u32)] {
            let name = input.env.name_map()[name];
            assert!(crate::native::authorized(&mut engine.t, &input.env, &crate::synthetic::Context::LIVE, &mut engine.s.native, name));
            let function = engine.named(name, &[]);
            let left = engine.neutral_apply(function, zero);
            let application = engine.neutral_apply(left, zero);
            let Val::Neutral(_, spine) = engine.view().val(application) else { unreachable!() };
            let Ok(Some(result)) = engine.native_arithmetic(name, spine, true) else {
                panic!("expected a native arithmetic result");
            };
            let Val::Nat(index) = engine.view().val(result) else { unreachable!() };
            assert_eq!(engine.s.nats[index as usize].as_ref(), &BigUint::from(expected));
        }
    }

    fn string_iota_is_stuck(ctor_params: usize, positive: bool, k: bool, supported: bool) -> bool {
        use crate::parse::Input;
        use std::num::NonZeroUsize;
        let mut input = Input::new(NonZeroUsize::new(1).unwrap());
        input.read(include_str!("../verification/counterexamples/string-ordinary.ndjson").as_bytes(), None).unwrap();
        let mut t = std::mem::take(&mut input.t);
        let env = &mut input.env;
        let one = t.succ(0);
        let sort = t.node(Node::Sort(if positive { one } else { 0 }));
        let type_ = t.node(Node::Sort(one));
        let carrier = env.name("Carrier");
        let ctor = env.name("Carrier.mk");
        let rec = env.name("Carrier.rec");
        let char_ = t.constant(env.name("Char"), &[]);
        let mut family = t.constant(carrier, &[]);
        let family_ty = if ctor_params == 0 { sort } else {
            family = t.app(family, char_);
            t.node(Node::Pi(type_, sort))
        };
        let ctor_ty = if ctor_params == 0 { family } else {
            let former = t.constant(carrier, &[]);
            let bound = t.node(Node::Bound(0));
            let result = t.app(former, bound);
            t.node(Node::Pi(type_, result))
        };
        let nat = t.constant(env.name("Nat"), &[]);
        let rec_ty = t.node(Node::Pi(family, nat));
        let rhs = t.node(Node::Nat(BigUint::from(37u32).into()));
        for (name, ty, kind) in [
            (carrier, family_ty, Kind::Inductive { params: ctor_params, indices: 0,
                ctors: vec![ctor], recursive: false, reflexive: false, nested: 0,
                all: vec![carrier], result: if positive { one } else { 0 }, index: 0 }),
            (ctor, ctor_ty, Kind::Constructor { induct: carrier, params: ctor_params, fields: 0 }),
            (rec, rec_ty, Kind::Recursor { params: 0, indices: 0, motives: 0, minors: 0,
                rules: vec![crate::env::Rule { ctor, nfields: 0, rhs }], k, induct: carrier }),
        ] {
            env.insert(Decl { name, params: vec![], ty, kind, unsafe_: false, partial: false, identity: None }).unwrap();
        }
        let string = env.name("String");
        let mut d = env.get(string).unwrap().clone();
        d.kind = Kind::Definition { value: family, hints: Hints::Abbrev };
        env.decls_mut().insert(string, Arc::new(d));
        let of_list = env.name("String.ofList");
        let mut d = env.get(of_list).unwrap().clone();
        let Node::Pi(list, _) = t.nodes[d.ty as usize] else { unreachable!() };
        let mut body = t.constant(ctor, &[]);
        if ctor_params != 0 { body = t.app(body, char_); }
        let value = t.node(Node::Lam(list, body));
        d.kind = Kind::Definition { value, hints: Hints::Abbrev };
        env.decls_mut().insert(of_list, Arc::new(d));
        if !supported {
            let of_nat = env.name("Char.ofNat");
            let mut d = env.get(of_nat).unwrap().clone();
            d.params.push(env.name("extra"));
            env.decls_mut().insert(of_nat, Arc::new(d));
        }
        let literal = t.node(Node::Str(Arc::new(String::new())));
        let rec_expr = t.constant(rec, &[]);
        let call = t.app(rec_expr, literal);
        let mut en = Engine::new(t, None, None, env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false);
        let call = en.eval_term(call).unwrap();
        let Val::Neutral(Head::Const(_, ls, _), sp) = en.view().val(call) else { unreachable!() };
        en.iota(rec, ls, sp).ok().expect("iota verdict").is_none()
    }

    #[test]
    fn string_iota_requires_a_parameterless_constructor() {
        assert!(string_iota_is_stuck(1, true, false, true));
    }

    #[test]
    fn string_iota_requires_a_positive_major_level() {
        assert!(string_iota_is_stuck(0, false, false, true));
    }

    #[test]
    fn string_iota_does_not_use_k_reduction() {
        assert!(string_iota_is_stuck(0, false, true, true));
    }

    #[test]
    fn string_iota_fires_at_a_positive_parameterless_constructor() {
        assert!(!string_iota_is_stuck(0, true, false, true));
    }

    #[test]
    fn string_iota_declines_an_unsupported_expansion() {
        assert!(string_iota_is_stuck(0, true, false, false));
    }

    #[test]
    fn pending_increment_stamps_and_fallback_follow_the_operand_result() {
        let mut environment = Environment::new();
        let add = environment.name("add");
        let rec = environment.name("rec");
        let mut terms = Terms::new();
        let ty = terms.node(Node::Sort(0));
        let seven = terms.node(Node::Nat(BigUint::from(7u32).into()));
        let body = terms.node(Node::Lam(ty, seven));
        let function = terms.node(Node::Lam(ty, body));
        let mut en = Engine::new(terms, None, None, &environment, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false);
        let fallback = en.eval(ROOT, function).ok().unwrap();
        en.s.unfolded.insert((add, List(0)), fallback);
        let plus = en.push(Val::Neutral(Head::Const(add, List(0), Class::Definition), 0));
        let one = en.nat(BigUint::one());
        let nonnumber = en.sort(0);
        let recursor = Val::Neutral(Head::Const(rec, List(0), Class::Recursor), 0);
        en.in_whnf = true;
        for (reduct, expected) in [(Some(one), Some(2u32)), (Some(nonnumber), Some(7)), (None, None)] {
            let child = en.push(recursor);
            if let Some(v) = reduct {
                en.s.vals[child.0 as usize].red = v.0;
            }
            let f = en.neutral_apply(plus, child);
            let application = en.neutral_apply(f, one);
            let root = en.push(recursor);
            en.s.vals[root.0 as usize].red = application.0;
            let result = en.increment_operand(root, add, one);
            if let Some(n) = expected {
                let result_id = en.nat(BigUint::from(n));
                assert_eq!(result.ok().flatten(), Some(BigUint::from(n)));
                assert_eq!(en.s.vals[child.0 as usize].whnf_or_domain, reduct.unwrap().0);
                assert_eq!(en.s.vals[application.0 as usize].red, result_id.0);
                assert_eq!(en.s.vals[root.0 as usize].whnf_or_domain, result_id.0);
            } else {
                assert!(result.is_err());
                assert_eq!(en.s.vals[child.0 as usize].whnf_or_domain, NONE);
                assert_eq!(en.s.vals[application.0 as usize].red, NONE);
                assert_eq!(en.s.vals[root.0 as usize].whnf_or_domain, NONE);
            }
            assert_eq!(en.s.vals[application.0 as usize].whnf_or_domain, NONE);
        }
    }

    #[test]
    fn nested_type_comparison_aborts_an_exhausted_argument_probe() {
        let env = Environment::new();
        let mut en = Engine::new(Terms::new(), None, None, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false);
        let prop = en.sort(0);
        let one = en.s.u.succ(0);
        let type_ = en.sort(one);
        let key = pack(prop.0.min(type_.0), prop.0.max(type_.0));

        en.probe = Some(0);
        assert!(en.conv_types(prop, type_).is_err());
        assert!(en.aborted);
        assert_eq!(en.probe, Some(0));
        assert!(en.s.unequal[0].get(key).is_none());

        en.probe = None;
        en.aborted = false;
        assert_eq!(en.conv_types(prop, type_).ok(), Some(false));
        assert!(en.s.unequal[0].get(key).is_some());
    }

    #[test]
    fn lambda_body_congruence_does_not_read_conversion_cache() {
        let environment = Environment::new();
        let mut engine = Engine::new(
            Terms::new(),
            None,
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            Vec::new(),
            false,
            false,
        );
        let prop = engine.t.node(Node::Sort(0));
        let one = engine.t.succ(0);
        let type_ = engine.t.node(Node::Sort(one));
        let left = engine.t.node(Node::Lam(prop, prop));
        let right = engine.t.node(Node::Lam(prop, type_));
        let left = engine.eval(ROOT, left).ok().unwrap();
        let right = engine.eval(ROOT, right).ok().unwrap();
        let x = engine.sort(0);
        let y = engine.sort(one);
        let key = if x < y {
            pack(x.0, y.0)
        } else {
            pack(y.0, x.0)
        };
        engine.s.equal[0].insert(key, ());
        assert!(engine.congruent(x, y, &mut 64).ok().unwrap());
        assert!(!engine.congruent(left, right, &mut 64).ok().unwrap());
        assert_eq!(engine.d, 0);
    }

    #[test]
    fn failed_binders_defer_readback_without_mutating_frozen_syntax() {
        let environment = Environment::new();
        let mut terms = Terms::new();
        let one = terms.succ(0);
        let ty = terms.node(Node::Sort(one));
        let bound = terms.node(Node::Bound(0));
        let app = terms.app(bound, bound);
        let body = terms.node(Node::Lam(bound, app));
        let source = terms.node(Node::Lam(ty, body));
        terms.freeze();
        let (fork, lease) = terms.fork_leased();
        let frozen = fork.frozen();
        let mut engine = Engine::new(
            fork,
            Some(frozen.nodes()),
            Some(frozen.meta()),
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            Vec::new(),
            false,
            false,
        );
        let lengths = (
            engine.t.nodes.len(),
            engine.t.meta.len(),
            engine.t.u.levels.len(),
        );
        let failure = engine
            .infer(true, ROOT, source)
            .err()
            .expect("non-function bound variable");
        assert_eq!(engine.d, 0, "all binders unwind before returning a failure");
        assert_eq!(
            lengths,
            (
                engine.t.nodes.len(),
                engine.t.meta.len(),
                engine.t.u.levels.len()
            ),
            "the failed checking operation does not allocate diagnostic syntax"
        );
        let error = diagnostic::verdict::<V>(&mut engine, Err(failure)).unwrap_err();
        let KernelException::FunExpected { expr, lctx } = error.exception() else {
            panic!("{error:?}");
        };
        assert_eq!(*expr, app);
        assert_eq!(lctx.bound.len(), 2);
        assert_eq!(lctx.bound[0].index, 0);
        assert_eq!(lctx.bound[0].ty, ty);
        assert_eq!(lctx.bound[1].index, 1);
        assert_eq!(lctx.bound[1].ty, bound);
        assert_eq!(engine.d, 0, "boundary readback restores its control state");
        drop(engine);
        drop(frozen);
        terms.retire(lease);
    }

    #[test]
    fn value_failures_allocate_expressions_only_at_the_boundary() {
        let environment = Environment::new();
        let mut engine = Engine::new(
            Terms::new(),
            None,
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            Vec::new(),
            false,
            false,
        );
        let prop = engine.sort(0);
        let lengths = (
            engine.t.nodes.len(),
            engine.t.meta.len(),
            engine.t.u.levels.len(),
        );
        let failure = engine
            .apply(prop, prop)
            .err()
            .expect("sort is not a function");
        assert_eq!(
            lengths,
            (
                engine.t.nodes.len(),
                engine.t.meta.len(),
                engine.t.u.levels.len()
            )
        );
        let error = diagnostic::verdict::<V>(&mut engine, Err(failure)).unwrap_err();
        let KernelException::FunExpected { expr, .. } = error.exception() else {
            panic!("{error:?}");
        };
        let Node::App(function, arg) = engine.t.nodes[*expr as usize] else {
            panic!("application payload");
        };
        assert_eq!(engine.t.nodes[function as usize], Node::Sort(0));
        assert_eq!(function, arg);
        assert!(engine.t.nodes.len() > lengths.0);
    }

    #[test]
    fn diagnostic_readback_failures_retain_outer_binders() {
        let environment = Environment::new();
        let mut engine = Engine::new(
            Terms::new(),
            None,
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            Vec::new(),
            false,
            false,
        );
        let prop_term = engine.t.node(Node::Sort(0));
        let bound = engine.t.node(Node::Bound(0));
        let malformed = engine.t.app(prop_term, bound);
        let prop = engine.sort(0);
        let domain = engine.push(Val::Lam(prop_term, ROOT, malformed));
        let result = engine.under(prop, |en, _| {
            en.under(domain, |en, _| -> Result<V> {
                Err(en.diagnostic(DiagnosticKind::FunExpected {
                    expr: DiagnosticExpr::Value(prop),
                    error: "function type expected".into(),
                }))
            })
        });
        assert_eq!(engine.d, 0);
        let error = diagnostic::verdict(&mut engine, result).unwrap_err();
        let KernelException::FunExpected { lctx, .. } = error.exception() else {
            panic!("{error:?}");
        };
        assert_eq!(lctx.bound.len(), 2);
        assert_eq!(lctx.bound[0].index, 0);
        assert_eq!(lctx.bound[1].index, 1);
        assert!(lctx.bound.iter().all(|local| local.ty == prop_term));
        assert_eq!(engine.d, 0);
    }

    #[test]
    fn sparse_cached_local_type_discards_unmentioned_rigid_captures() {
        let environment = Environment::new();
        let mut engine = Engine::new(
            Terms::new(),
            None,
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            Vec::new(),
            false,
            false,
        );
        let prop = engine.t.node(Node::Sort(0));
        let sort_value = engine.sort(0);
        let one = engine.t.succ(0);
        let sort = engine.t.node(Node::Sort(one));
        let high = engine.fresh(100, sort_value);
        let outer = engine.t.node(Node::Bound(65));
        let pi = engine.t.node(Node::Pi(prop, outer));
        let mut cached = ROOT;
        for index in (0..65).rev() {
            cached = engine.extend(cached, if index == 0 { high } else { sort_value });
        }
        let prior = engine.eval(cached, pi).ok().unwrap();
        let mut closed = pi;
        for _ in 0..65 {
            closed = engine.t.node(Node::Let(sort, prop, closed));
        }
        assert_eq!(engine.view().meta(closed).loose(), 0);
        assert!(engine.infer(true, ROOT, closed).is_ok());
        engine.locals.push((closed, None));
        let local = engine.local(0).ok().unwrap();
        let Val::Neutral(Head::Local(id), _) = engine.view().val(local) else {
            panic!("local");
        };
        assert_eq!(engine.s.locals[id as usize].ty, prior);
        let Val::Pi(_, capture, _) = engine.view().val(prior) else {
            panic!("pi");
        };
        assert_ne!(capture, cached);
        assert!(engine.view().lookup(capture, 0).is_err());
        assert_eq!(engine.view().lookup(capture, 64).ok(), Some(sort_value));
        let mut captures = Vec::new();
        engine.view().push_env_values(capture, &mut captures);
        assert_eq!(captures, vec![(sort_value, false)]);
    }

    #[test]
    fn diagnostics_read_only_mentioned_environment_cells() {
        let environment = Environment::new();
        let mut engine = Engine::new(Terms::new(), None, None, &environment, &crate::synthetic::Context::LIVE, Store::default(), Vec::new(), false, false);
        let prop = engine.t.node(Node::Sort(0));
        let value = engine.sort(0);
        let env = engine.extend(ROOT, value);
        let env = engine.extend(env, UNUSED);
        let outer = engine.t.node(Node::Bound(1));
        let source = engine.t.app(prop, outer);
        let read = diagnostic::diagnostic_expr(&mut engine, env, source).ok().expect("unmentioned unused cell");
        assert_eq!(engine.t.nodes[read as usize], Node::App(prop, prop));
        let absent = engine.t.node(Node::Bound(0));
        assert!(diagnostic::diagnostic_expr(&mut engine, env, absent).is_err(), "a mentioned unused cell is an actual failure");
    }

    #[test]
    fn releasing_values_drops_arenas_and_preserves_name_caches() {
        let mut store = Store::default();
        let name = Environment::new().name("f");
        store.native.insert(name, true);
        store.signatures.entry(name).or_default().argument_props = 3;
        store.envs.reserve(1024);
        store.release_values();
        assert_eq!(store.envs.capacity(), Store::default().envs.capacity());
        assert_eq!(store.native.get(&name), Some(&true));
        assert_eq!(store.signatures[&name].argument_props, 3);
    }

    #[test]
    fn closedness_cache_tracks_immutable_graphs_and_is_cleared_with_values() {
        let environment = Environment::new();
        let mut engine = Engine::new(
            Terms::new(),
            None,
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            Vec::new(),
            false,
            false,
        );
        let numeral = engine.nat(BigUint::zero());
        let variable = engine.fresh(0, numeral);
        let closed_env = engine.extend(ROOT, numeral);
        let open_env = engine.extend(ROOT, variable);
        let closed_lambda = engine.push(Val::Lam(0, closed_env, 0));
        let open_lambda = engine.push(Val::Lam(0, open_env, 0));
        let open_domain = engine.push(Val::LamType(variable, closed_env, 0));
        let head = engine.push(Val::Neutral(Head::Local(0), 0));
        let open_app = engine.neutral_apply(head, variable);
        let mixed = engine.push(Val::LamType(closed_lambda, open_env, 0));
        assert!(!engine.closed(mixed));
        assert_eq!(engine.s.closed[closed_lambda.0 as usize], Some(true));
        for _ in 0..2 {
            assert!(engine.closed(numeral));
            assert!(engine.closed(closed_lambda));
            assert!(!engine.closed(variable));
            assert!(!engine.closed(open_lambda));
            assert!(!engine.closed(open_domain));
            assert!(!engine.closed(open_app));
        }
        let mut deep = closed_lambda;
        for _ in 0..20_000 {
            deep = engine.push(Val::LamType(deep, ROOT, 0));
        }
        assert!(engine.closed(deep));
        engine.s.clear();
        let reused = engine.fresh(0, V(0));
        assert_eq!(reused, numeral);
        assert!(!engine.closed(reused));
    }

    #[test]
    fn exact_variables_follow_binders_lets_and_projections() {
        let environment = Environment::new();
        let mut engine = Engine::new(
            Terms::new(),
            None,
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            Vec::new(),
            false,
            false,
        );
        let zero = engine.t.node(Node::Bound(0));
        let low = engine.t.node(Node::Bound(63));
        let high = engine.t.node(Node::Bound(64));
        let far = engine.t.node(Node::Bound(129));
        let pair = engine.t.node(Node::App(zero, far));
        let lambda = engine.t.node(Node::Lam(high, pair));
        let pi = engine.t.node(Node::Pi(low, lambda));
        let binding = engine.t.node(Node::Let(high, far, pi));
        let projection = engine.t.node(Node::Proj(0, 0, binding));
        engine.exact_vars(projection);
        assert_eq!(engine.s.exact_vars[&lambda], vec![64, 128]);
        assert_eq!(engine.s.exact_vars[&pi], vec![63, 127]);
        assert_eq!(engine.s.exact_vars[&projection], vec![62, 64, 126, 129]);
        let sort = engine.t.node(Node::Sort(0));
        let mut closed = engine.t.node(Node::Bound(20_000));
        for _ in 0..20_001 {
            closed = engine.t.node(Node::Lam(sort, closed));
        }
        assert_eq!(engine.view().mask(closed), ALL_VARIABLES);
        engine.exact_vars(closed);
        assert!(engine.s.exact_vars[&closed].is_empty());
    }

    #[test]
    fn sparse_environment_keys_preserve_referenced_values_and_universes() {
        let environment = Environment::new();
        let mut engine = Engine::new(
            Terms::new(),
            None,
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            Vec::new(),
            false,
            false,
        );
        let sort = engine.t.node(Node::Sort(0));
        let variable = engine.t.node(Node::Bound(65));
        let term = engine.t.node(Node::Lam(sort, variable));
        let one = engine.nat(BigUint::one());
        let two = engine.nat(BigUint::from(2u32));
        let mut left = ROOT;
        let mut right = ROOT;
        let mut different = ROOT;
        for index in (0..70).rev() {
            left = engine.extend(left, one);
            right = engine.extend(right, if index == 64 { one } else { two });
            different = engine.extend(different, two);
        }
        let key = engine.key_env(left, term).ok().unwrap();
        assert_eq!(key, engine.key_env(right, term).ok().unwrap());
        assert_ne!(key, engine.key_env(different, term).ok().unwrap());
        let value = engine.eval(left, term).ok().unwrap();
        assert_eq!(value, engine.eval(right, term).ok().unwrap());
        assert_ne!(value, engine.eval(different, term).ok().unwrap());
        assert!(engine.key_env(ROOT, term).is_err());
        assert!(engine.s.sparse_keys.get(pack(ROOT.0, term)).is_none());
        let other_root = EnvId(id(engine.s.envs.len()));
        let mut root = engine.s.envs[ROOT.0 as usize];
        root.parent = other_root;
        root.subst = 0;
        engine.s.envs.push(root);
        engine.s.substs.push(Subst {
            params: Arc::from([]),
            levels: List(0),
            root: other_root,
        });
        let mut other = other_root;
        for _ in 0..70 {
            other = engine.extend(other, one);
        }
        assert_ne!(key, engine.key_env(other, term).ok().unwrap());

        let mut framed = engine.prune(left, 1 | (1 << 63)).ok().unwrap();
        for _ in 0..8 {
            framed = engine.extend(framed, one);
        }
        let first = engine.t.node(Node::Bound(8));
        let last = engine.t.node(Node::Bound(71));
        let both = engine.t.node(Node::App(first, last));
        let mut plain = ROOT;
        for _ in 0..72 {
            plain = engine.extend(plain, one);
        }
        assert_eq!(
            engine.key_env(framed, both).ok().unwrap(),
            engine.key_env(plain, both).ok().unwrap()
        );
        let absent = engine.t.node(Node::Bound(70));
        assert!(engine.key_env(framed, absent).is_err());
        let mut dense = engine.t.node(Node::Bound(0));
        for i in 1..72 {
            let variable = engine.t.node(Node::Bound(i));
            dense = engine.t.node(Node::App(dense, variable));
        }
        assert_eq!(engine.key_env(plain, dense).ok().unwrap(), plain);
        assert!(engine.key_env(framed, dense).is_err());
    }

    #[test]
    fn sparse_frames_preserve_only_support_across_boundaries_and_gaps() {
        let environment = Environment::new();
        let mut engine = Engine::new(
            Terms::new(),
            None,
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            Vec::new(),
            false,
            false,
        );
        let one = engine.nat(BigUint::one());
        let two = engine.nat(BigUint::from(2u32));
        let mut env = ROOT;
        for i in (0..260).rev() {
            env = engine.extend(env, if i % 2 == 0 { one } else { two });
        }
        for indices in [
            vec![64],
            vec![0, 63, 64, 65, 127, 128, 255, 259],
            vec![1, 192, 259],
            (0..64).collect(),
            (0..130).collect(),
        ] {
            let mut term = engine.t.node(Node::Bound(indices[0]));
            for &i in &indices[1..] {
                let next = engine.t.node(Node::Bound(i));
                term = engine.t.node(Node::App(term, next));
            }
            let key = engine.key_env(env, term).ok().unwrap();
            assert_ne!(key, env);
            for i in 0..260 {
                let actual = engine.view().lookup(key, i).ok();
                let expected = indices
                    .contains(&i)
                    .then_some(if i % 2 == 0 { one } else { two });
                assert_eq!(actual, expected, "support {indices:?}, index {i}");
            }
            assert_eq!(
                engine.complete_env(key).is_ok(),
                indices == (0..indices.len() as u32).collect::<Vec<_>>()
            );
            // Reads from a sparse canonical must work when it is itself queried or extended.
            assert_eq!(engine.key_env(key, term).ok(), Some(key));
            let extended = engine.extend(key, two);
            let last = engine.t.node(Node::Bound(indices[indices.len() - 1] + 1));
            let last_key = engine.key_env(extended, last).ok().unwrap();
            assert_eq!(
                engine
                    .view()
                    .lookup(last_key, indices[indices.len() - 1] + 1)
                    .ok(),
                engine.view().lookup(key, indices[indices.len() - 1]).ok()
            );
            let low = engine
                .prune(key, if indices[0] < 64 { 1 << indices[0] } else { 0 })
                .ok()
                .unwrap();
            assert!(engine.view().lookup(low, 64).is_err());
        }
        // A long absent prefix uses one skip frame, not one allocation per index.
        let before = engine.s.envs.len();
        let far = engine.prune_sparse(env, &[(1_000_000, one)]);
        assert_eq!(engine.s.envs.len() - before, 2);
        assert!(engine.view().lookup(far, 999_999).is_err());
        assert_eq!(engine.view().lookup(far, 1_000_000).ok(), Some(one));
    }

    #[test]
    fn sparse_key_caches_are_store_owned_accounted_and_cleared_before_id_reuse() {
        let environment = Environment::new();
        let mut engine = Engine::new(
            Terms::new(),
            None,
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            Vec::new(),
            false,
            false,
        );
        let base = engine.t.checkpoint();
        let term = engine.t.node(Node::Bound(64));
        let mut env = ROOT;
        for _ in 0..70 {
            env = engine.extend(env, UNUSED);
        }
        let before = engine.s.size();
        engine.key_env(env, term).ok().unwrap();
        assert!(engine.s.size() >= before + engine.s.sparse_bytes);
        assert_eq!(engine.s.sparse_bytes, 4 + 8);
        assert!(!engine.s.exact_vars.is_empty());
        assert!(!engine.s.sparse_envs.is_empty());
        assert_ne!(engine.s.sparse_keys.len(), 0);
        engine.complete_env(env).ok().unwrap();
        assert_ne!(engine.s.complete_envs.len(), 0);
        let fresh = Store::default();
        assert!(fresh.exact_vars.is_empty() && fresh.sparse_envs.is_empty());
        assert_eq!(fresh.sparse_keys.len(), 0);
        assert_eq!(fresh.complete_envs.len(), 0);
        engine.s.clear();
        assert!(engine.s.exact_vars.is_empty() && engine.s.sparse_envs.is_empty());
        assert_eq!(engine.s.sparse_keys.len(), 0);
        assert_eq!(engine.s.complete_envs.len(), 0);
        assert_eq!(engine.s.sparse_bytes, 0);
        engine.t.rewind(base);
        let reused = engine.t.node(Node::Bound(65));
        assert_eq!(term, reused);
        engine.exact_vars(reused);
        assert_eq!(engine.s.exact_vars[&reused], vec![65]);
    }

    #[test]
    fn pruned_environment_cache_preserves_support_and_closedness_when_masks_change() {
        let environment = Environment::new();
        let mut engine = Engine::new(
            Terms::new(), None, None, &environment, &crate::synthetic::Context::LIVE, Store::default(), Vec::new(), false, false,
        );
        let one = engine.nat(BigUint::one());
        let two = engine.nat(BigUint::from(2u32));
        let open = engine.fresh(0, one);
        let mut env = ROOT;
        for value in [one, open, two] {
            env = engine.extend(env, value);
        }
        for mask in [0, 1, 4, 5, 2, 3, 7, 0, 5, 2] {
            let key = engine.masked_key(env, mask).ok().unwrap();
            assert_eq!(engine.masked_key(env, mask).ok(), Some(key));
            for index in 0..3 {
                let expected = if mask & (1 << index) == 0 {
                    None
                } else {
                    engine.view().lookup(env, index).ok()
                };
                assert_eq!(engine.view().lookup(key, index).ok(), expected);
            }
            let closure = engine.push(Val::Lam(0, key, 0));
            assert_eq!(engine.closed(closure), mask & 2 == 0);
        }
        assert!(engine.masked_key(env, 1 << 3).is_err());
        let key = engine.masked_key(env, 5).ok().unwrap();
        assert_eq!(engine.view().lookup(key, 0).ok(), Some(two));
        assert!(engine.view().lookup(key, 1).is_err());
        assert_eq!(engine.view().lookup(key, 2).ok(), Some(one));
    }

    /// Whether η expands a local of structure `n`, and whether two such locals are convertible.
    fn structure_eta_at_a_local(input: &mut crate::parse::Input, n: Name) -> (bool, bool) {
        let ty = input.t.constant(n, &[]);
        let mut ck =
            crate::check::Checker::new(std::mem::take(&mut input.t), &input.env, &crate::synthetic::Context::LIVE, Store::default(), vec![]);
        let a = ck.local(ty, None, None);
        let b = ck.local(ty, None, None);
        let convertible = ck.defeq(a, b).unwrap();
        let major = ck.en.eval_term(a).unwrap();
        let expanded = ck.en.structure_eta(n, major, true).ok().unwrap() != major;
        input.t = ck.into_parts().0;
        (expanded, convertible)
    }

    #[test]
    fn structure_eta_declines_prop_structures_and_installed_prop_results() {
        use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Signature};
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        let one = input.t.succ(0);
        let prop = input.t.node(Node::Sort(0));
        let type_ = input.t.node(Node::Sort(one));
        let data = input.env.name("N");
        input
            .declare(Declaration::Axiom {
                signature: Signature { name: data, params: vec![], ty: type_ },
                unsafe_: false,
            })
            .unwrap();
        let field = input.t.constant(data, &[]);
        let structure = |input: &mut crate::parse::Input, name: &str, sort: Expr| {
            let n = input.env.name(name);
            let mk = input.env.str_name(n, "mk");
            let target = input.t.constant(n, &[]);
            let ctor_ty = input.t.node(Node::Pi(field, target));
            input
                .declare(Declaration::Inductive(InductiveBlock {
                    params: 0,
                    types: vec![Inductive {
                        signature: Signature { name: n, params: vec![], ty: sort },
                        indices: 0,
                        constructors: vec![Constructor {
                            signature: Signature { name: mk, params: vec![], ty: ctor_ty },
                            fields: 1,
                            unsafe_: false,
                        }],
                        unsafe_: false,
                    }],
                }))
                .unwrap();
            n
        };
        let proof = structure(&mut input, "Ex", prop);
        let boxed = structure(&mut input, "Box", type_);
        input.flush().unwrap();
        // A Prop structure with a data field is not expanded; its inhabitants agree by proof irrelevance.
        assert_eq!(structure_eta_at_a_local(&mut input, proof), (false, true));
        assert_eq!(structure_eta_at_a_local(&mut input, boxed), (true, false));
        // A data structure whose installed result level reads zero is not expanded either.
        let mut d = input.env.get(boxed).unwrap().clone();
        let Kind::Inductive { result, .. } = &mut d.kind else { unreachable!() };
        *result = 0;
        input.env.decls_mut().insert(boxed, Arc::new(d));
        assert_eq!(structure_eta_at_a_local(&mut input, boxed), (false, false));
    }

    #[test]
    fn constructor_projection_in_a_possible_proposition_checks_its_application() {
        use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Signature};
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        let one = input.t.succ(0);
        let prop = input.t.node(Node::Sort(0));
        let type_ = input.t.node(Node::Sort(one));
        let axiom = |input: &mut crate::parse::Input, name: &str, ty: Expr| {
            let n = input.env.name(name);
            input
                .declare(Declaration::Axiom { signature: Signature { name: n, params: vec![], ty }, unsafe_: false })
                .unwrap();
            n
        };
        let data = axiom(&mut input, "N", type_);
        let data = input.t.constant(data, &[]);
        let truth = axiom(&mut input, "P", prop);
        let truth = input.t.constant(truth, &[]);
        let proof = axiom(&mut input, "p", truth);
        let proof = input.t.constant(proof, &[]);
        // structure Ex.{u} (α : Sort u) : Prop where w : α
        let ex = input.env.name("Ex");
        let mk = input.env.str_name(ex, "mk");
        let u = input.env.name("u");
        let param = input.t.level(Univ::Param(u));
        let sort = input.t.node(Node::Sort(param));
        let ex_ty = input.t.node(Node::Pi(sort, prop));
        let alpha = input.t.node(Node::Bound(0));
        let family = input.t.constant(ex, &[param]);
        let outer = input.t.node(Node::Bound(1));
        let target = input.t.app(family, outer);
        let fields = input.t.node(Node::Pi(alpha, target));
        let mk_ty = input.t.node(Node::Pi(sort, fields));
        input
            .declare(Declaration::Inductive(InductiveBlock {
                params: 1,
                types: vec![Inductive {
                    signature: Signature { name: ex, params: vec![u], ty: ex_ty },
                    indices: 0,
                    constructors: vec![Constructor {
                        signature: Signature { name: mk, params: vec![u], ty: mk_ty },
                        fields: 1,
                        unsafe_: false,
                    }],
                    unsafe_: false,
                }],
            }))
            .unwrap();
        input.flush().unwrap();
        // Ex.mk.{1} (N → N) (fun n => n) projects data out of a proposition.
        let mk_one = input.t.constant(mk, &[one]);
        let function = input.t.node(Node::Pi(data, data));
        let bound = input.t.node(Node::Bound(0));
        let identity = input.t.node(Node::Lam(data, bound));
        let forged = input.t.apps(mk_one, &[function, identity]);
        // Ex.mk.{0} P p projects a proof.
        let mk_zero = input.t.constant(mk, &[0]);
        let proved = input.t.apps(mk_zero, &[truth, proof]);
        let mut ck = crate::check::Checker::new(std::mem::take(&mut input.t), &input.env, &crate::synthetic::Context::LIVE, Store::default(), vec![]);
        let forged = ck.en.eval_term(forged).unwrap();
        assert!(ck.en.project(forged, ex, 0).is_err());
        let proved = ck.en.eval_term(proved).unwrap();
        let field = ck.en.project(proved, ex, 0).ok().unwrap();
        let expected = ck.en.eval_term(proof).unwrap();
        assert_eq!(field, expected);
    }

    /// The instance positivity test agrees with positivity of the substituted level built in the
    /// store, on every term level two rounds of `succ`, `max` and `imax` build from zero, one and two
    /// parameters, at instance arguments
    /// that include zero, and on argument lists of the wrong length.
    #[test]
    fn positive_instance_agrees_with_the_substituted_level() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let (u, v, w) = (env.name("u"), env.name("v"), env.name("w"));
        let zero = t.level(Univ::Zero);
        let one = t.level(Univ::Succ(zero));
        let mut levels = vec![zero, one, t.level(Univ::Param(u)), t.level(Univ::Param(v))];
        for _ in 0..2 {
            let previous = levels.clone();
            for &a in &previous {
                levels.push(t.level(Univ::Succ(a)));
                for &b in &previous {
                    levels.push(t.level(Univ::Max(a, b)));
                    levels.push(t.level(Univ::IMax(a, b)));
                }
            }
            levels.sort_unstable();
            levels.dedup();
        }
        let mut ck = crate::check::Checker::new(t, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![]);
        let store = &mut ck.en.s.u;
        let zero = store.level(Univ::Zero);
        let one = store.level(Univ::Succ(zero));
        let param = store.level(Univ::Param(w));
        let args = [
            zero,
            one,
            param,
            store.level(Univ::Succ(param)),
            store.level(Univ::Max(param, zero)),
            store.level(Univ::IMax(param, zero)),
            store.level(Univ::IMax(zero, one)),
        ];
        let params = [u, v];
        let mut compared = 0;
        for &l in &levels {
            let imported = ck.en.import_level(l);
            let single = ck.en.list(&[args[0]]);
            assert_eq!(ck.en.positive_instance(l, &params, single), ck.en.s.u.positive(imported));
            for &a in &args {
                for &b in &args {
                    let substituted = ck.en.s.u.subst_level(imported, &params, &[a, b]);
                    let list = ck.en.list(&[a, b]);
                    assert_eq!(
                        ck.en.positive_instance(l, &params, list),
                        ck.en.s.u.positive(substituted),
                        "level {l} at {a}, {b}"
                    );
                    compared += 1;
                }
            }
        }
        assert!(compared > 100_000);
    }

    /// Whether a checked projection of field 0 of a local of type `n` succeeds.
    fn checked_field_projection(input: &mut crate::parse::Input, n: Name) -> bool {
        let ty = input.t.constant(n, &[]);
        let mut ck =
            crate::check::Checker::new(std::mem::take(&mut input.t), &input.env, &crate::synthetic::Context::LIVE, Store::default(), vec![]);
        let x = ck.local(ty, None, None);
        let xv = ck.en.eval_term(x).unwrap();
        let tv = ck.en.eval_term(ty).unwrap();
        let projected = ck.en.projection_type(xv, tv, n, 0, true).is_ok();
        input.t = ck.into_parts().0;
        projected
    }

    #[test]
    fn checked_projection_of_a_declared_prop_owner_keeps_to_proofs() {
        use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Signature};
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        let one = input.t.succ(0);
        let type_ = input.t.node(Node::Sort(one));
        let data = input.env.name("N");
        input
            .declare(Declaration::Axiom {
                signature: Signature { name: data, params: vec![], ty: type_ },
                unsafe_: false,
            })
            .unwrap();
        let field = input.t.constant(data, &[]);
        let boxed = input.env.name("Box");
        let mk = input.env.str_name(boxed, "mk");
        let target = input.t.constant(boxed, &[]);
        let ctor_ty = input.t.node(Node::Pi(field, target));
        input
            .declare(Declaration::Inductive(InductiveBlock {
                params: 0,
                types: vec![Inductive {
                    signature: Signature { name: boxed, params: vec![], ty: type_ },
                    indices: 0,
                    constructors: vec![Constructor {
                        signature: Signature { name: mk, params: vec![], ty: ctor_ty },
                        fields: 1,
                        unsafe_: false,
                    }],
                    unsafe_: false,
                }],
            }))
            .unwrap();
        input.flush().unwrap();
        assert!(checked_field_projection(&mut input, boxed));
        // An owner whose declared result level is zero projects only proofs, whatever its instance's sort.
        let mut d = input.env.get(boxed).unwrap().clone();
        let Kind::Inductive { result, .. } = &mut d.kind else { unreachable!() };
        *result = 0;
        input.env.decls_mut().insert(boxed, Arc::new(d));
        assert!(!checked_field_projection(&mut input, boxed));
    }

    #[test]
    fn check_decl_value_types_diverging_lambda_domain_before_evaluating() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let prop = t.node(Node::Sort(0));
        let b0 = t.node(Node::Bound(0));
        // Untyped Ω = (fun (y : Prop) => y y) (fun (y : Prop) => y y)
        let yy = t.node(Node::App(b0, b0));
        let half = t.node(Node::Lam(prop, yy));
        let omega = t.node(Node::App(half, half));
        let ty = t.node(Node::Pi(prop, prop));
        let val = t.node(Node::Lam(omega, b0));
        t.freeze();
        let bad = env.name("bad");
        let decl = Decl {
            name: bad,
            params: vec![],
            ty,
            kind: Kind::Definition {
                value: val,
                hints: Hints::Abbrev,
            },
            unsafe_: false,
            partial: false,
            identity: None,
        };
        t.freeze();
        let (fork, lease) = t.fork_leased();
        let context = crate::synthetic::Context::new(0, [None; crate::synthetic::SPELLINGS.len()]);
        let (_, _, result) =
            crate::check::check_declaration(fork, &env, &context, Store::default(), &decl, Some(val), false, crate::limits::Limits::none());
        t.retire(lease);
        let err = result.unwrap_err();
        assert!(
            !matches!(err, Error::Unsupported(_)),
            "expected deterministic type error, not Unsupported(DeepRecursion): {err:?}"
        );
    }

    #[test]
    fn dense_frame_lookup_closed_and_fast_key_env_guards() {
        let mut t = Terms::new();
        let env_map = Environment::new();
        let prop = t.node(Node::Sort(0));
        let b0 = t.node(Node::Bound(0));
        let b32 = t.node(Node::Bound(32));
        let b64 = t.node(Node::Bound(64));
        let b130 = t.node(Node::Bound(130));
        let b150 = t.node(Node::Bound(150));
        let app_64 = t.node(Node::App(b0, b64));
        let app_32_64 = t.node(Node::App(b32, b64));
        let app_130 = t.node(Node::App(b0, b130));
        let app_150 = t.node(Node::App(b0, b150));
        t.freeze();
        let mut en = Engine::new(t, None, None, &env_map, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false);
        let mut e = ROOT;
        let mut vals = Vec::new();
        let mut lv = 0;
        for _ in 0..140u32 {
            let v = en.sort(lv);
            lv = en.s.u.succ(lv);
            vals.push(v);
            e = en.extend(e, v);
        }
        // Depth 140 collapsed at 64 and 128 into DENSE_FRAMEs.
        let mut dense_64 = ROOT;
        for &v in &vals[..64] {
            dense_64 = en.extend(dense_64, v);
        }
        assert!(is_dense_frame(en.s.envs[dense_64.0 as usize].frame_start));
        for i in 0..140u32 {
            let expected = vals[(139 - i) as usize];
            assert_eq!(en.view().lookup(e, i).ok(), Some(expected));
        }
        assert!(en.view().lookup(e, 140).is_err());
        // `prune` / `collect_values_slice` over a dense frame preserves exact values and drops absent bits.
        let mask = (1u64 << 0) | (1u64 << 3) | (1u64 << 63);
        let pruned_dense = en.prune(dense_64, mask).ok().unwrap();
        assert_eq!(en.view().lookup(pruned_dense, 0).ok(), Some(vals[63]));
        assert_eq!(en.view().lookup(pruned_dense, 3).ok(), Some(vals[60]));
        assert_eq!(en.view().lookup(pruned_dense, 63).ok(), Some(vals[0]));
        assert!(en.view().lookup(pruned_dense, 1).is_err());
        assert!(en.view().lookup(pruned_dense, 32).is_err());
        // `complete_env` and `fast_key_env` accept in-bounds complete envs and reject loose vars.
        assert!(en.complete_env(e).is_ok());
        assert_eq!(en.fast_key_env(e, app_130).ok(), Some(e));
        assert!(en.fast_key_env(e, app_150).is_err());
        // `sparse_key` reads exact values through dense frames; on the resulting non-complete
        // pruned env (`len == 65`), `fast_key_env` delegates to `sparse_key` and rejects both
        // an in-bounds absent variable (`b32` with `loose == 65 <= len`) and a loose variable.
        let pruned = en.sparse_key(e, app_64).ok().unwrap();
        assert_eq!(en.view().lookup(pruned, 0).ok(), Some(vals[139]));
        assert_eq!(en.view().lookup(pruned, 64).ok(), Some(vals[75]));
        assert!(en.view().lookup(pruned, 32).is_err());
        assert_eq!(en.fast_key_env(pruned, app_64).ok(), Some(pruned));
        assert!(en.fast_key_env(pruned, app_32_64).is_err());
        assert!(en.fast_key_env(pruned, app_130).is_err());
        // `ReductionCheckpoint` capture/restore validates dense frames via `assert_reduction_roots`.
        let pv = en.eval(ROOT, prop).ok().unwrap();
        let cp = reduction::ReductionCheckpoint::new(&en);
        let mut extra = e;
        for _ in 0..70 {
            extra = en.extend(extra, pv);
        }
        assert!(en.view().lookup(extra, 65).is_ok());
        cp.restore(&mut en, pv, pv);
        assert_eq!(en.view().lookup(e, 139).ok(), Some(vals[0]));
        assert_eq!(en.view().lookup(dense_64, 63).ok(), Some(vals[0]));
        // `closed` inspects values inside a dense frame (e.g. a rigid Var).
        let rigid_closed = en.under(pv, |en, x| {
            let mut de = ROOT;
            for i in 0..70u32 {
                let v = if i == 5 { x } else { vals[i as usize] };
                de = en.extend(de, v);
            }
            let lam = en.push(Val::Lam(prop, de, b0));
            Ok(en.closed(lam))
        });
        assert_eq!(rigid_closed.ok(), Some(false));
    }

    #[test]
    fn direct_beta_redex_checks_domain_body_and_arg_and_handles_dependent_type() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let one = t.succ(0);
        let prop = t.node(Node::Sort(0));
        let type0 = t.node(Node::Sort(one));
        let b0 = t.node(Node::Bound(0));
        let p_name = env.name("P");
        let p_ty = t.node(Node::Pi(prop, type0));
        env.insert(Decl {
            name: p_name,
            params: vec![],
            ty: p_ty,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let a_name = env.name("A");
        env.insert(Decl {
            name: a_name,
            params: vec![],
            ty: prop,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let f_name = env.name("f");
        let p_const = t.constant(p_name, &[]);
        let p_b0 = t.node(Node::App(p_const, b0));
        let f_ty = t.node(Node::Pi(prop, p_b0));
        env.insert(Decl {
            name: f_name,
            params: vec![],
            ty: f_ty,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let f_const = t.constant(f_name, &[]);
        let a_const = t.constant(a_name, &[]);
        // Closed-body redex: `(fun x : Prop => x) A : Prop`
        let id_lam = t.node(Node::Lam(prop, b0));
        let closed_redex = t.node(Node::App(id_lam, a_const));
        // Ill-typed argument: `(fun x : Prop => x) Prop` must fail
        let bad_arg_redex = t.node(Node::App(id_lam, prop));
        // Ill-typed domain: `(fun x : (A A) => x) A` (domain is ill-typed, not a Sort) must fail
        let bad_dom_app = t.node(Node::App(a_const, a_const));
        let bad_dom_lam = t.node(Node::Lam(bad_dom_app, b0));
        let bad_dom_redex = t.node(Node::App(bad_dom_lam, a_const));
        // Ill-typed body: `(fun x : Prop => A x) A` (A : Prop is not a function) must fail
        let bad_body_app = t.node(Node::App(a_const, b0));
        let bad_body_lam = t.node(Node::Lam(prop, bad_body_app));
        let bad_body_redex = t.node(Node::App(bad_body_lam, a_const));
        // Dependent-body redex: `(fun x : Prop => f x) A : P A` (non-closed `bt = P x`)
        let f_b0 = t.node(Node::App(f_const, b0));
        let dep_lam = t.node(Node::Lam(prop, f_b0));
        let dep_redex = t.node(Node::App(dep_lam, a_const));
        let expected_dep_ty = t.node(Node::App(p_const, a_const));
        t.freeze();
        let mut en = Engine::new(t, None, None, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false);
        let t_closed = en.infer(true, ROOT, closed_redex).ok().unwrap();
        let pv = en.eval(ROOT, prop).ok().unwrap();
        assert_eq!(en.conv_types(t_closed, pv).ok(), Some(true));
        assert!(en.infer(true, ROOT, bad_arg_redex).is_err());
        assert!(en.infer(true, ROOT, bad_dom_redex).is_err());
        assert!(en.infer(true, ROOT, bad_body_redex).is_err());
        let t_dep = en.infer(true, ROOT, dep_redex).ok().unwrap();
        let exp_v = en.eval(ROOT, expected_dep_ty).ok().unwrap();
        assert_eq!(en.conv_types(t_dep, exp_v).ok(), Some(true));
    }

    #[test]
    fn direct_beta_redex_accepts_convertible_stuck_acc_family_with_closed_body_type() {
        use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature};
        let mut i = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        let u0 = i.level(Univ::Zero);
        let u1 = i.level(Univ::Succ(u0));
        let u2 = i.level(Univ::Succ(u1));
        let prop = i.node(Node::Sort(u0));
        let type0 = i.node(Node::Sort(u1));
        let type1 = i.node(Node::Sort(u2));
        let b0 = i.node(Node::Bound(0));
        let b1 = i.node(Node::Bound(1));
        let b2 = i.node(Node::Bound(2));
        // N : Type 0, n : N
        let nat_n = i.str_name(0, "N");
        i.declare(Declaration::Axiom {
            signature: Signature { name: nat_n, params: vec![], ty: type0 },
            unsafe_: false,
        })
        .unwrap();
        let nat_e = i.node(Node::Const(nat_n, universe_args(&[])));
        let n_name = i.str_name(0, "n");
        i.declare(Declaration::Axiom {
            signature: Signature { name: n_name, params: vec![], ty: nat_e },
            unsafe_: false,
        })
        .unwrap();
        let n_e = i.node(Node::Const(n_name, universe_args(&[])));
        // R : Nat → Nat → Prop
        let r_name = i.str_name(0, "R");
        let r_ty = {
            let t = i.node(Node::Pi(nat_e, prop));
            i.node(Node::Pi(nat_e, t))
        };
        i.declare(Declaration::Axiom {
            signature: Signature { name: r_name, params: vec![], ty: r_ty },
            unsafe_: false,
        })
        .unwrap();
        let r_e = i.node(Node::Const(r_name, universe_args(&[])));
        // Acc : Nat → Prop with | intro (x : Nat) (f : ∀ y, R y x → Acc y) : Acc x
        let acc_n = i.str_name(0, "Acc");
        let intro_n = i.str_name(acc_n, "intro");
        let acc_e = i.node(Node::Const(acc_n, universe_args(&[])));
        let acc_ty = i.node(Node::Pi(nat_e, prop));
        let intro_ty = {
            // under x=b0: (f : (y : Nat) → R y x → Acc y) → Acc x
            let ryx = {
                let t = i.node(Node::App(r_e, b0));
                i.node(Node::App(t, b1))
            };
            let acc_y = i.node(Node::App(acc_e, b1));
            let f_inner = i.node(Node::Pi(ryx, acc_y));
            let f_ty = i.node(Node::Pi(nat_e, f_inner));
            let ret = i.node(Node::App(acc_e, b1));
            let t = i.node(Node::Pi(f_ty, ret));
            i.node(Node::Pi(nat_e, t))
        };
        i.declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature { name: acc_n, params: vec![], ty: acc_ty },
                indices: 1,
                constructors: vec![Constructor {
                    signature: Signature { name: intro_n, params: vec![], ty: intro_ty },
                    fields: 2,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        }))
        .unwrap();
        i.flush().unwrap();
        // C (a : Nat) (h : Acc a) : Type 0 := Acc.rec.{1} (fun _ _ => Type 0) (fun _ _ _ => Nat → Nat) a h
        let c_name = i.str_name(0, "C");
        let acc_rec_n = i.str_name(acc_n, "rec");
        let acc_rec = i.node(Node::Const(acc_rec_n, universe_args(&[u2])));
        let nat_to_nat = i.node(Node::Pi(nat_e, nat_e));
        let c_ty = {
            let acc_a = i.node(Node::App(acc_e, b0));
            let t = i.node(Node::Pi(acc_a, type0));
            i.node(Node::Pi(nat_e, t))
        };
        let c_val = {
            let acc_a = i.node(Node::App(acc_e, b0));
            let m1 = i.node(Node::Lam(acc_a, type0));
            let motive = i.node(Node::Lam(nat_e, m1));
            // minor : (x : Nat) → (f : (y : Nat) → R y x → Acc y) → ((y : Nat) → R y x → Type 0) → Type 0
            let ryx = {
                let t = i.node(Node::App(r_e, b0));
                i.node(Node::App(t, b1))
            };
            let acc_y = i.node(Node::App(acc_e, b1));
            let f_ty = {
                let t = i.node(Node::Pi(ryx, acc_y));
                i.node(Node::Pi(nat_e, t))
            };
            let ih_ty = {
                // under x=b1, f=b0, y=b0 -> x=b2
                let ryx2 = {
                    let t = i.node(Node::App(r_e, b0));
                    i.node(Node::App(t, b2))
                };
                let t = i.node(Node::Pi(ryx2, type0));
                i.node(Node::Pi(nat_e, t))
            };
            let l1 = i.node(Node::Lam(ih_ty, nat_to_nat));
            let l2 = i.node(Node::Lam(f_ty, l1));
            let minor = i.node(Node::Lam(nat_e, l2));
            let a1 = i.node(Node::App(acc_rec, motive));
            let a2 = i.node(Node::App(a1, minor));
            let a3 = i.node(Node::App(a2, b1));
            let body = i.node(Node::App(a3, b0));
            let l_h = i.node(Node::Lam(acc_a, body));
            i.node(Node::Lam(nat_e, l_h))
        };
        i.declare(Declaration::Definition {
            signature: Signature { name: c_name, params: vec![], ty: c_ty },
            value: c_val,
            hints: Hints::Regular(1),
            safety: Safety::Safe,
        })
        .unwrap();
        let c_e = i.node(Node::Const(c_name, universe_args(&[])));
        let intro_e = i.node(Node::Const(intro_n, universe_args(&[])));
        // Axioms: x : Nat, f : (y : Nat) → R y x → Acc y, h : Acc x, z : C x h
        let x_name = i.str_name(0, "x");
        i.declare(Declaration::Axiom {
            signature: Signature { name: x_name, params: vec![], ty: nat_e },
            unsafe_: false,
        })
        .unwrap();
        let x_e = i.node(Node::Const(x_name, universe_args(&[])));
        let f_name = i.str_name(0, "f");
        let f_ax_ty = {
            let ryx = {
                let t = i.node(Node::App(r_e, b0));
                i.node(Node::App(t, x_e))
            };
            let acc_y = i.node(Node::App(acc_e, b1));
            let t = i.node(Node::Pi(ryx, acc_y));
            i.node(Node::Pi(nat_e, t))
        };
        i.declare(Declaration::Axiom {
            signature: Signature { name: f_name, params: vec![], ty: f_ax_ty },
            unsafe_: false,
        })
        .unwrap();
        let f_e = i.node(Node::Const(f_name, universe_args(&[])));
        let h_name = i.str_name(0, "h");
        let acc_x = i.node(Node::App(acc_e, x_e));
        i.declare(Declaration::Axiom {
            signature: Signature { name: h_name, params: vec![], ty: acc_x },
            unsafe_: false,
        })
        .unwrap();
        let h_e = i.node(Node::Const(h_name, universe_args(&[])));
        let z_name = i.str_name(0, "z");
        let c_x_h = {
            let t = i.node(Node::App(c_e, x_e));
            i.node(Node::App(t, h_e))
        };
        i.declare(Declaration::Axiom {
            signature: Signature { name: z_name, params: vec![], ty: c_x_h },
            unsafe_: false,
        })
        .unwrap();
        let z_e = i.node(Node::Const(z_name, universe_args(&[])));
        let _ = type1;
        // Definition `ok : Nat := (fun y : C x (Acc.intro x f) => y n) z`
        let intro_xf = {
            let t = i.node(Node::App(intro_e, x_e));
            i.node(Node::App(t, f_e))
        };
        let c_x_intro = {
            let t = i.node(Node::App(c_e, x_e));
            i.node(Node::App(t, intro_xf))
        };
        let y_n = i.node(Node::App(b0, n_e));
        let lam = i.node(Node::Lam(c_x_intro, y_n));
        let redex = i.node(Node::App(lam, z_e));
        let ok_name = i.str_name(0, "ok");
        i.declare(Declaration::Definition {
            signature: Signature { name: ok_name, params: vec![], ty: nat_e },
            value: redex,
            hints: Hints::Regular(2),
            safety: Safety::Safe,
        })
        .unwrap();
        i.flush().unwrap();
    }

    #[test]
    fn view_has_free_detects_free_locals_when_engine_locals_are_empty() {
        let mut t = Terms::new();
        let env = Environment::new();
        let f0 = t.node(Node::Free(0));
        let mut ck = crate::check::Checker::new(
            t,
            &env,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
        );
        assert!(ck.en.view().has_free(f0));
        assert!(ck.en.eval_term(f0).is_err());
        assert!(ck.en.infer_term(true, f0).is_err());
    }

    #[test]
    fn string_type_refuses_unsafe_partial_or_poly_string_in_every_scope() {
        for case in 0..3 {
            for eng_unsafe in [false, true] {
                let mut t = Terms::new();
                let mut env = Environment::new();
                let one = t.succ(0);
                let type0 = t.node(Node::Sort(one));
                let u = env.str_name(0, "u");
                let sname = env.str_name(0, "String");
                let (params, kind, unsafe_, partial) = match case {
                    0 => (vec![], Kind::Axiom, true, false),
                    1 => (
                        vec![],
                        Kind::Definition { value: type0, hints: Hints::Opaque },
                        false,
                        true,
                    ),
                    _ => (vec![u], Kind::Axiom, false, false),
                };
                env.insert(Decl {
                    name: sname,
                    params,
                    ty: type0,
                    kind,
                    unsafe_,
                    partial,
                    identity: None,
                })
                .unwrap();
                let lit = t.node(Node::Str(Arc::new("hi".to_string())));
                let mut ck = crate::check::Checker::with_safety(
                    t,
                    &env,
                    &crate::synthetic::Context::LIVE,
                    Store::default(),
                    vec![],
                    eng_unsafe,
                );
                for check in [false, true] {
                    let err = ck.en.infer_term(check, lit).unwrap_err();
                    assert_eq!(err.to_string(), "string literal requires the canonical String package",
                        "case={case} eng_unsafe={eng_unsafe} check={check}");
                }
            }
        }
    }

    #[test]
    fn fields_are_proofs_requires_inductive_head_at_telescope_end() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let prop = t.node(Node::Sort(0));
        let ax = env.str_name(0, "NonInd");
        env.insert(Decl {
            name: ax,
            params: vec![],
            ty: prop,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let ind = env.str_name(0, "PropStruct");
        let ctor = env.str_name(ind, "mk");
        env.insert(Decl {
            name: ind,
            params: vec![],
            ty: prop,
            kind: Kind::Inductive {
                params: 0,
                indices: 0,
                ctors: vec![ctor],
                recursive: false,
                reflexive: false,
                nested: 0,
                all: vec![ind],
                result: 0,
                index: 0,
            },
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let ax_e = t.constant(ax, &[]);
        let ind_e = t.constant(ind, &[]);
        let bad_tele = t.node(Node::Pi(ax_e, ax_e));
        let bad_sort = t.node(Node::Pi(ax_e, prop));
        let good_tele = t.node(Node::Pi(ax_e, ind_e));
        let mut ck = crate::check::Checker::new(
            t,
            &env,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
        );
        let v_bad_tele = ck.en.eval_term(bad_tele).unwrap();
        let v_bad_sort = ck.en.eval_term(bad_sort).unwrap();
        let v_good_tele = ck.en.eval_term(good_tele).unwrap();
        assert!(matches!(ck.en.fields_are_proofs(v_bad_tele), Ok(false)));
        assert!(matches!(ck.en.fields_are_proofs(v_bad_sort), Ok(false)));
        assert!(matches!(ck.en.fields_are_proofs(v_good_tele), Ok(true)));
    }

    #[test]
    fn projection_type_rejects_unsafe_or_partial_owner_in_safe_scope() {
        for (owner_unsafe, owner_partial) in [(true, false), (false, true)] {
            for eng_unsafe in [false, true] {
                let mut t = Terms::new();
                let mut env = Environment::new();
                let one = t.succ(0);
                let type0 = t.node(Node::Sort(one));
                let ind = env.str_name(0, "BadStruct");
                let ctor = env.str_name(ind, "mk");
                let x = env.str_name(0, "x");
                env.insert(Decl {
                    name: ind,
                    params: vec![],
                    ty: type0,
                    kind: Kind::Inductive {
                        params: 0,
                        indices: 0,
                        ctors: vec![ctor],
                        recursive: false,
                        reflexive: false,
                        nested: 0,
                        all: vec![ind],
                        result: one,
                        index: 0,
                    },
                    unsafe_: owner_unsafe,
                    partial: owner_partial,
                    identity: None,
                })
                .unwrap();
                let ind_e = t.constant(ind, &[]);
                let ctor_ty = t.node(Node::Pi(type0, ind_e));
                env.insert(Decl {
                    name: ctor,
                    params: vec![],
                    ty: ctor_ty,
                    kind: Kind::Constructor { induct: ind, params: 0, fields: 1 },
                    unsafe_: owner_unsafe,
                    partial: owner_partial,
                    identity: None,
                })
                .unwrap();
                env.insert(Decl {
                    name: x,
                    params: vec![],
                    ty: ind_e,
                    kind: Kind::Axiom,
                    unsafe_: false,
                    partial: false,
                    identity: None,
                })
                .unwrap();
                let x_e = t.constant(x, &[]);
                let mut ck = crate::check::Checker::with_safety(
                    t,
                    &env,
                    &crate::synthetic::Context::LIVE,
                    Store::default(),
                    vec![],
                    eng_unsafe,
                );
                let sv = ck.en.eval_term(x_e).unwrap();
                let stv = ck.en.eval_term(ind_e).unwrap();
                let res = ck.en.projection_type(sv, stv, ind, 0, true);
                assert_eq!(res.is_ok(), eng_unsafe);
            }
        }
    }
}
