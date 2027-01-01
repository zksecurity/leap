//! Two-level lazy-bucket indices for `Lean.Meta.LibrarySearch.{libSearchFindDecls, getStarLemmas}`
//! and `Lean.Meta.Rewrites.rwFindDecls`.
//!
//! Stock `LibrarySearch` and `Rewrites` eagerly scan every imported module's `ModuleData.constants`
//! and run `addConstImportData` + `addImport` on all ~350k constants on the first `exact?` /
//! `apply?` / `rw?` query. In Leap, `K_MODULE_DATA` views hold lazy artifact constants; touching
//! `mdata.constants` for all modules forces `part_constant_names`, `part_constant_infos`, and
//! `addImport` across the whole import closure.
//!
//! Instead, Stage 1 does a single pure-Rust pass over `env.header.moduleData` (reading `ConstSection`
//! expression nodes in place for `K_MODULE_DATA` modules and safe `views::Expr` for `.olean` modules,
//! allocating zero `ConstantInfo` / `Expr` objects) and places surviving constants into compact 8-byte
//! buckets keyed by `(root_head, eq_ty_and_lhs_or_rhs)`. Stage 2 materializes ONLY the bucket(s)
//! matching the current query (typically ~200–1000 constants out of ~350k), sorted in exact
//! `(modIdx, moduleDataOrder)` order. Outside the public scope, a terminal wildcard with simple
//! domains needs only the eligibility checks. Other declarations run Lean's `addConstImportData`
//! and `addImport`. Lean's `extractKeys` / `dropKeys` and `getMatch` process the growing tree.
//!
//! Because Stage 2 only runs `addImport` on the buckets a query needs (unlike stock, which scans
//! every imported constant on the first query), import failures are logged lazily per materialized
//! bucket rather than all up front on the first call.
#![forbid(unsafe_code)]

use super::MetaHost;
use crate::build::const_section::ConstSection;
use crate::core::Core;
use crate::env::{Env, Kind, Store};
use crate::expr::{E, Expr};
use crate::info::Red;
use crate::level::{LNode, Level, LevelStore};
use crate::name::{Name, Names, Part};
use lean_rt::calls;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::typed::Erased;
use lean_rt::view::{Array, IoResult, List, Nat, Prod, StRef};
use lean_rt::views::{self as lean, ConstantInfoView, ExprView, LazyDiscrKeyView, NameView};
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Ordering;

type H<C> = MetaHost<C>;
type DeclModEntry = Prod<lean::Name, Any>;
type RwResultEntry = Prod<lean::Name, Prod<Any, Nat>>;
type MatchBuckets = Array<Array<Array<Any>>>;

const ADD_IMPORT_NAME: &str =
    "_private.Lean.Meta.Tactic.LibrarySearch.0.Lean.Meta.LibrarySearch.addImport";
const ADD_REWRITES_IMPORT_NAME: &str =
    "_private.Lean.Meta.Tactic.Rewrites.0.Lean.Meta.Rewrites.addImport";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SearchKind {
    LibrarySearch,
    Rewrites,
}

fn verify_ls_index() -> bool {
    static VERIFY: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *VERIFY.get_or_init(|| std::env::var_os("LEAP_VERIFY_LS_INDEX").is_some())
}

/// Compact 8-byte reference to a constant in `env.header.moduleData`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct BucketEntry {
    mod_idx: u32,
    /// Bit 31: 1 = plain `.olean` `ModuleData` (bits 0..30 = index in `mdata.constants`);
    ///         0 = `K_MODULE_DATA` (bit 30 = `is_axiom`, bits 0..30 = `env_const_idx`).
    packed: u32,
}

impl BucketEntry {
    fn id(self) -> u64 {
        (u64::from(self.mod_idx) << 32) | u64::from(self.packed)
    }

    fn from_id(id: u64) -> Self {
        Self { mod_idx: (id >> 32) as u32, packed: id as u32 }
    }

    const OLEAN_BIT: u32 = 1 << 31;
    const AXIOM_BIT: u32 = 1 << 30;
    const IDX_MASK: u32 = (1 << 30) - 1;

    #[inline]
    fn env(mod_idx: u32, env_idx: usize, axiom: bool) -> Self {
        debug_assert!(env_idx <= Self::IDX_MASK as usize);
        let packed = (env_idx as u32) | if axiom { Self::AXIOM_BIT } else { 0 };
        Self { mod_idx, packed }
    }

    #[inline]
    fn olean(mod_idx: u32, pos: usize) -> Self {
        debug_assert!(pos <= Self::IDX_MASK as usize);
        Self { mod_idx, packed: Self::OLEAN_BIT | (pos as u32) }
    }

    #[inline]
    fn is_olean(self) -> bool {
        (self.packed & Self::OLEAN_BIT) != 0
    }

    #[inline]
    fn is_axiom(self) -> bool {
        (self.packed & Self::AXIOM_BIT) != 0
    }

    #[inline]
    fn idx(self) -> usize {
        (self.packed & Self::IDX_MASK) as usize
    }
}

/// Root-level bucket key for Stage 1 (excluding `Eq 3`, which uses 2-level buckets, and `Star`/`Fallback`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum RootKey {
    Const(Name, u32),
    Arrow,
    Other,
    Lit,
    Proj,
}

/// Type-argument key for 2-level `Eq α lhs rhs` bucketing.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum TyKey {
    Const(Name, u32),
    Star,
    Arrow,
    Other,
    Proj,
}

/// Non-star subterm key for `lhs` / `rhs` of `Eq α lhs rhs`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum SubKey {
    Const(Name, u32),
    Lit,
    Arrow,
    Other,
    Proj,
}

/// Subterm classification result during Stage 1.
#[derive(Clone, Copy)]
enum SubClass {
    Exact(SubKey),
    ArrowAndOther,
    Star,
    ConstAndLit(Name, u32),
    LitAndStar,
    ConstAndStar(Name, u32),
    Fallback,
}

#[derive(Clone, Copy)]
enum TyClass {
    Exact(TyKey),
    ArrowAndOther,
    Fallback,
}

/// Query-side subkey for `Eq` arguments (`α`, `lhs`, `rhs`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum QuerySubKey {
    Const(Name, u32),
    Lit,
    Arrow,
    Other,
    Proj,
    Fvar,
    Star,
    Unknown,
}

/// Cache key for materialized per-query `LazyDiscrTree`s.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum QueryKey {
    Const(Option<Name>, u32),
    ConstSub { c: Name, nargs: u32, ty: QuerySubKey, v0: QuerySubKey, v1: QuerySubKey },
    Eq { ty: QuerySubKey, lhs: QuerySubKey, rhs: QuerySubKey },
    Arrow,
    Other,
    Lit,
    Proj,
    Fvar,
    Star,
}

/// Metadata recorded per module during Stage 1 so Stage 2 can sort selected entries in exact
/// `ModuleData.constants` order without ever materializing unselected constants.
enum ModOrderMeta {
    Olean,
    Public,
    Private {
        module: Name,
        ranks: Option<FxHashMap<Name, u32>>,
    },
}

/// Pre-interned well-known names checked during Stage 1.
struct WellKnown {
    sorry_ax: Option<Name>,
    eq: Option<Name>,
    iff: Option<Name>,
    nat_zero: Option<Name>,
    nat_succ: Option<Name>,
    nat_add: Option<Name>,
    add_add: Option<Name>,
    hadd_hadd: Option<Name>,
    of_nat: Option<Name>,
    native_ops: FxHashSet<Name>,
}

impl WellKnown {
    fn lookup(names: &Names) -> Self {
        let find = |path: &[&str]| -> Option<Name> {
            let mut cur = Name::ANON;
            for &s in path {
                cur = names.find_str(cur, s)?;
            }
            Some(cur)
        };
        let mut native_ops = FxHashSet::default();
        for op in ["reduceBool", "reduceNat"] {
            if let Some(n) = find(&["Lean", op]) {
                native_ops.insert(n);
            }
        }
        Self {
            sorry_ax: find(&["sorryAx"]),
            eq: find(&["Eq"]),
            iff: find(&["Iff"]),
            nat_zero: find(&["Nat", "zero"]),
            nat_succ: find(&["Nat", "succ"]),
            nat_add: find(&["Nat", "add"]),
            add_add: find(&["Add", "add"]),
            hadd_hadd: find(&["HAdd", "hAdd"]),
            of_nat: find(&["OfNat", "ofNat"]),
            native_ops,
        }
    }
}

/// An entry can become reachable through more than one query. Keep a single trie,
/// including its evaluated nodes, and only insert a declaration on its first visit.
#[derive(Default)]
struct Matches {
    tree: Option<Obj<ImportTree>>,
    queries: FxHashSet<QueryKey>,
    inserted: FxHashSet<BucketEntry>,
}

/// Import indexing is lazy. All batches use the environment and tree context of the
/// first search, with a separate child of its import name generator for each batch.
struct ImportContext {
    env: super::env::FrozenEnvironment,
    ctx: Obj<lean::CoreContext>,
    ngen: Obj<lean::NameGenerator>,
}

/// Each module search appends its dropped entries, including repeats. The
/// imported tree contributes its own entries once after the first local tree.
#[derive(Default)]
struct Stars {
    entries: Option<Obj<Array<DeclModEntry>>>,
}

impl Stars {
    fn append(&mut self, local: Obj<Array<DeclModEntry>>) {
        self.entries = Some(match self.entries.take() {
            None => local,
            Some(mut saved) => {
                for entry in local.borrow().iter() {
                    saved = saved.push(entry.to_owned());
                }
                saved
            }
        });
    }
}

/// Argument positions used to lazily sub-bucket a large `RootKey::Const(c, nargs)` bucket on
/// demand, matching the exact arguments `LazyDiscrTree.pushArgs` indexes.
#[derive(Clone, Copy)]
struct ConstSubPlan {
    ty_pos: Option<u32>,
    val_pos: [Option<u32>; 2],
}

/// On-demand sub-index for a high-fanout rigid `Const(c, nargs)` bucket (e.g. `HAdd.hAdd/6`,
/// `HMul.hMul/6`, `LE.le/4`, `Membership.mem/5`), generalizing `Eq`'s `(ty, lhs, rhs)` split.
struct ConstSubIndex {
    plan: ConstSubPlan,
    by_ty_v0_v1: FxHashMap<(TyKey, SubKey, SubKey), Vec<BucketEntry>>,
    by_ty_v0_star: FxHashMap<(TyKey, SubKey), Vec<BucketEntry>>,
    by_ty_star_v1: FxHashMap<(TyKey, SubKey), Vec<BucketEntry>>,
    by_ty_star_star: FxHashMap<TyKey, Vec<BucketEntry>>,
    fallback: Vec<BucketEntry>,
}

impl ConstSubIndex {
    fn new(plan: ConstSubPlan) -> Self {
        Self {
            plan,
            by_ty_v0_v1: FxHashMap::default(),
            by_ty_v0_star: FxHashMap::default(),
            by_ty_star_v1: FxHashMap::default(),
            by_ty_star_star: FxHashMap::default(),
            fallback: Vec::new(),
        }
    }

    #[inline]
    fn push_ty_v0_v1(&mut self, ty: TyKey, k0: SubKey, k1: SubKey, e: BucketEntry) {
        self.by_ty_v0_v1.entry((ty, k0, k1)).or_default().push(e);
    }

    #[inline]
    fn push_ty_v0_star(&mut self, ty: TyKey, k0: SubKey, e: BucketEntry) {
        self.by_ty_v0_star.entry((ty, k0)).or_default().push(e);
    }

    #[inline]
    fn push_ty_star_v1(&mut self, ty: TyKey, k1: SubKey, e: BucketEntry) {
        self.by_ty_star_v1.entry((ty, k1)).or_default().push(e);
    }

    #[inline]
    fn push_ty_star_star(&mut self, ty: TyKey, e: BucketEntry) {
        self.by_ty_star_star.entry(ty).or_default().push(e);
    }
}

/// On-demand `rhs` sub-index for a high-fanout `eq_ty_lhs[(ty, lhs)]` bucket.
#[derive(Default)]
struct EqRhsSubIndex {
    by_rhs: FxHashMap<SubKey, Vec<BucketEntry>>,
    rhs_star: Vec<BucketEntry>,
}

impl EqRhsSubIndex {
    #[inline]
    fn push_rhs(&mut self, rk: SubKey, e: BucketEntry) {
        self.by_rhs.entry(rk).or_default().push(e);
    }

    fn push_class(&mut self, cls: SubClass, e: BucketEntry) {
        match cls {
            SubClass::Exact(rk) => self.push_rhs(rk, e),
            SubClass::ArrowAndOther => {
                self.push_rhs(SubKey::Arrow, e);
                self.push_rhs(SubKey::Other, e);
            }
            SubClass::ConstAndLit(c, n) => {
                self.push_rhs(SubKey::Const(c, n), e);
                self.push_rhs(SubKey::Lit, e);
            }
            SubClass::LitAndStar => {
                self.push_rhs(SubKey::Lit, e);
                self.rhs_star.push(e);
            }
            SubClass::ConstAndStar(c, n) => {
                self.push_rhs(SubKey::Const(c, n), e);
                self.rhs_star.push(e);
            }
            SubClass::Star | SubClass::Fallback => self.rhs_star.push(e),
        }
    }
}

/// Two-level Stage 1 bucket storage shared by `LibrarySearch` and `Rewrites`.
#[derive(Default)]
struct BucketStore {
    root_buckets: FxHashMap<RootKey, Vec<BucketEntry>>,
    const_sub: FxHashMap<(Name, u32), Option<ConstSubIndex>>,
    root_star: Vec<BucketEntry>,
    terminal_stars: FxHashSet<BucketEntry>,
    root_fallback: Vec<BucketEntry>,
    eq_ty_lhs: FxHashMap<(TyKey, SubKey), Vec<BucketEntry>>,
    eq_rhs_sub: FxHashMap<(TyKey, SubKey), EqRhsSubIndex>,
    eq_star_rhs: FxHashMap<(TyKey, SubKey), Vec<BucketEntry>>,
    eq_star_star_ty: FxHashMap<TyKey, Vec<BucketEntry>>,
    eq_star_star_star: Vec<BucketEntry>,
    eq_fallback: Vec<BucketEntry>,
}

impl BucketStore {
    #[inline]
    fn push_root(&mut self, k: RootKey, e: BucketEntry) {
        self.root_buckets.entry(k).or_default().push(e);
    }

    #[inline]
    fn push_eq_ty_lhs(&mut self, ty: TyKey, lhs: SubKey, e: BucketEntry) {
        self.eq_ty_lhs.entry((ty, lhs)).or_default().push(e);
    }

    #[inline]
    fn push_eq_star_rhs(&mut self, ty: TyKey, rhs: SubKey, e: BucketEntry) {
        self.eq_star_rhs.entry((ty, rhs)).or_default().push(e);
    }

    /// An unresolved side can match any term of the indexed type. Only an
    /// unresolved type or a wildcard type can reach the dropped Eq * * * path.
    fn push_eq_unknown_sides(&mut self, ty: TyKey, e: BucketEntry) {
        match ty {
            TyKey::Star => self.eq_fallback.push(e),
            _ => self.eq_star_star_ty.entry(ty).or_default().push(e),
        }
    }

    #[inline]
    fn push_eq_star_star(&mut self, ty: TyKey, e: BucketEntry) {
        match ty {
            TyKey::Star => self.eq_star_star_star.push(e),
            other => self.eq_star_star_ty.entry(other).or_default().push(e),
        }
    }
}

/// Root-bucket cache key for `LEAP_VERIFY_LS_INDEX` whole-bucket trees.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum VerifyRootKey {
    Eq,
    Const(Name, u32),
}

/// Stage 1 + Stage 2 imported search index shared by `LibrarySearch` and `Rewrites`.
struct SearchIndex {
    header: Obj<lean::EnvironmentHeader>,
    module_data_len: usize,
    mod_meta: Vec<ModOrderMeta>,
    buckets: BucketStore,
    matches: Matches,
    verify_trees: FxHashMap<VerifyRootKey, Obj<ImportTree>>,
    context: Option<ImportContext>,
}

impl SearchIndex {
    fn empty(header: Obj<lean::EnvironmentHeader>, module_data_len: usize) -> Self {
        Self {
            header,
            module_data_len,
            mod_meta: Vec::with_capacity(module_data_len),
            buckets: BucketStore::default(),
            matches: Matches::default(),
            verify_trees: FxHashMap::default(),
            context: None,
        }
    }
}

/// The imported search index belongs to the retained environment header.
pub(super) struct LibrarySearchCache {
    index: SearchIndex,
    stars: Stars,
}

/// The imported rewrite-lemma search index (`Lean.Meta.Rewrites`) belongs to the retained environment header.
pub(super) struct RewritesCache(SearchIndex);

fn index_ref<C: Core>(rt: &Rt<H<C>>, kind: SearchKind) -> &SearchIndex {
    match kind {
        SearchKind::LibrarySearch => &rt.host.exts.library_search.as_ref().expect("import index").index,
        SearchKind::Rewrites => &rt.host.exts.rewrites.as_ref().expect("rewrites index").0,
    }
}

fn index_mut<C: Core>(rt: &mut Rt<H<C>>, kind: SearchKind) -> &mut SearchIndex {
    match kind {
        SearchKind::LibrarySearch => &mut rt.host.exts.library_search.as_mut().expect("import index").index,
        SearchKind::Rewrites => &mut rt.host.exts.rewrites.as_mut().expect("rewrites index").0,
    }
}

// ---------------------------------------------------------------------------
// Name predicates (exact ports of Lean 4.35 CompletionName / LazyDiscrTree / Name)
// ---------------------------------------------------------------------------

#[inline]
fn match_internal_prefix(s: &str, pre: &str) -> bool {
    s.strip_prefix(pre)
        .is_some_and(|rest| rest.bytes().all(|b| b.is_ascii_digit() || b == b'_'))
}

fn is_internal_or_num_native(names: &Names, mut n: Name) -> bool {
    while !n.is_anon() {
        match names.part(n) {
            Part::Num(_) => return true,
            Part::Str(sym) => {
                if names.sym_str(sym).starts_with('_') {
                    return true;
                }
            }
        }
        n = names.prefix(n);
    }
    false
}

fn is_internal_detail_native(names: &Names, n: Name) -> bool {
    if n.is_anon() {
        return false;
    }
    match names.part(n) {
        Part::Num(_) => true,
        Part::Str(sym) => {
            let s = names.sym_str(sym);
            s.starts_with('_')
                || match_internal_prefix(s, "eq_")
                || match_internal_prefix(s, "match_")
                || match_internal_prefix(s, "proof_")
                || match_internal_prefix(s, "omega_")
                || is_internal_or_num_native(names, names.prefix(n))
        }
    }
}

fn is_internal_name_modulo_private_native(names: &Names, mut n: Name) -> bool {
    while !n.is_anon() {
        let p = names.prefix(n);
        if let Part::Str(sym) = names.part(n) {
            let s = names.sym_str(sym);
            if s.starts_with('_') && !(p.is_anon() && s == "_private") {
                return true;
            }
        }
        n = p;
    }
    false
}

fn is_metaprogramming_native(names: &Names, mut n: Name) -> bool {
    while !n.is_anon() {
        let p = names.prefix(n);
        if let Part::Str(sym) = names.part(n) {
            let s = names.sym_str(sym);
            if matches!(s, "Tactic" | "Linter" | "Simproc" | "Meta") {
                return true;
            }
            if p.is_anon() && s == "Lean" {
                return true;
            }
        }
        n = p;
    }
    false
}

fn is_blacklisted_native(
    names: &Names,
    wk: &WellKnown,
    n: Name,
    is_module_env: bool,
    mod_import_all: bool,
) -> bool {
    if wk.sorry_ax == Some(n) {
        return true;
    }
    if is_metaprogramming_native(names, n) || is_internal_name_modulo_private_native(names, n) {
        return true;
    }
    if !n.is_anon()
        && let Part::Str(sym) = names.part(n)
    {
        let s = names.sym_str(sym);
        if s == "inj" || s == "noConfusionType" {
            return true;
        }
    }
    if is_internal_detail_native(names, n) {
        let accessible_private = names.is_private(n) && is_module_env && mod_import_all;
        if !accessible_private {
            return true;
        }
    }
    false
}

fn is_internal_or_num_lean(mut n: Ref<'_, lean::Name>) -> bool {
    loop {
        match n.view() {
            NameView::Anonymous => return false,
            NameView::Num(_) => return true,
            NameView::Str(v) => {
                if v.str().as_str().starts_with('_') {
                    return true;
                }
                n = v.pre();
            }
        }
    }
}

fn is_private_lean(mut n: Ref<'_, lean::Name>) -> bool {
    loop {
        match n.view() {
            NameView::Anonymous => return false,
            NameView::Num(v) => n = v.pre(),
            NameView::Str(v) => {
                let p = v.pre();
                if matches!(p.view(), NameView::Anonymous) {
                    return v.str().as_str() == "_private";
                }
                n = p;
            }
        }
    }
}

fn is_internal_detail_lean(n: Ref<'_, lean::Name>) -> bool {
    match n.view() {
        NameView::Anonymous => false,
        NameView::Num(_) => true,
        NameView::Str(v) => {
            let s = v.str().as_str();
            s.starts_with('_')
                || match_internal_prefix(s, "eq_")
                || match_internal_prefix(s, "match_")
                || match_internal_prefix(s, "proof_")
                || match_internal_prefix(s, "omega_")
                || is_internal_or_num_lean(v.pre())
        }
    }
}

fn is_internal_name_modulo_private_lean(mut n: Ref<'_, lean::Name>) -> bool {
    loop {
        match n.view() {
            NameView::Anonymous => return false,
            NameView::Num(v) => n = v.pre(),
            NameView::Str(v) => {
                let s = v.str().as_str();
                let p = v.pre();
                if s.starts_with('_') && !(matches!(p.view(), NameView::Anonymous) && s == "_private") {
                    return true;
                }
                n = p;
            }
        }
    }
}

fn is_metaprogramming_lean(mut n: Ref<'_, lean::Name>) -> bool {
    loop {
        match n.view() {
            NameView::Anonymous => return false,
            NameView::Num(v) => n = v.pre(),
            NameView::Str(v) => {
                let s = v.str().as_str();
                let p = v.pre();
                if matches!(s, "Tactic" | "Linter" | "Simproc" | "Meta") {
                    return true;
                }
                if matches!(p.view(), NameView::Anonymous) && s == "Lean" {
                    return true;
                }
                n = p;
            }
        }
    }
}

fn is_blacklisted_lean(n: Ref<'_, lean::Name>, is_module_env: bool, mod_import_all: bool) -> bool {
    if let NameView::Str(v) = n.view() {
        let s = v.str().as_str();
        if (s == "sorryAx" && matches!(v.pre().view(), NameView::Anonymous))
            || s == "inj"
            || s == "noConfusionType"
        {
            return true;
        }
    }
    if is_metaprogramming_lean(n) || is_internal_name_modulo_private_lean(n) {
        return true;
    }
    if is_internal_detail_lean(n) {
        let accessible_private = is_private_lean(n) && is_module_env && mod_import_all;
        if !accessible_private {
            return true;
        }
    }
    false
}

/// Exact name-only blacklist from `Lean.Meta.Rewrites.addImport` (`Rewrites.lean:47-55`)
/// and `Lean.Meta.allowCompletion` (`CompletionName.lean:45-52`). Note that unlike
/// `LibrarySearch`, `Rewrites` does NOT reject `isInternalDetail` (e.g. `foo.eq_1`).
#[inline]
fn is_rewrites_ignored_leaf(s: &str) -> bool {
    s == "injEq" || s == "sizeOf_spec" || s.ends_with("_inj") || s.ends_with("_inj'")
}

fn is_rewrites_blacklisted_native(names: &Names, n: Name) -> bool {
    if is_metaprogramming_native(names, n) || is_internal_name_modulo_private_native(names, n) {
        return true;
    }
    if !n.is_anon()
        && let Part::Str(sym) = names.part(n)
        && is_rewrites_ignored_leaf(names.sym_str(sym))
    {
        return true;
    }
    false
}

fn is_rewrites_blacklisted_lean(n: Ref<'_, lean::Name>) -> bool {
    if is_metaprogramming_lean(n) || is_internal_name_modulo_private_lean(n) {
        return true;
    }
    if let NameView::Str(v) = n.view()
        && is_rewrites_ignored_leaf(v.str().as_str())
    {
        return true;
    }
    false
}

/// Look up a Lean `Name` in `Names` without mutating `Names`.
fn find_lean_name(names: &Names, n: Ref<'_, lean::Name>) -> Option<Name> {
    match n.view() {
        NameView::Anonymous => Some(Name::ANON),
        NameView::Str(v) => {
            let pre = find_lean_name(names, v.pre())?;
            names.find_str(pre, v.str().as_str())
        }
        NameView::Num(v) => {
            let pre = find_lean_name(names, v.pre())?;
            let k = v.i().to_machine::<u64>()?;
            names.find(pre, Part::Num(k))
        }
    }
}

// ---------------------------------------------------------------------------
// Exact `Name.quickCmp` & `PersistentHashMap` ordering in pure Rust
// ---------------------------------------------------------------------------

fn quick_cmp_aux_native(names: &Names, x: Name, y: Name) -> Ordering {
    if x == y {
        return Ordering::Equal;
    }
    if x.is_anon() {
        return Ordering::Less;
    }
    if y.is_anon() {
        return Ordering::Greater;
    }
    let o = match (names.part(x), names.part(y)) {
        (Part::Num(a), Part::Num(b)) => a.cmp(&b),
        (Part::Num(_), Part::Str(_)) => Ordering::Less,
        (Part::Str(_), Part::Num(_)) => Ordering::Greater,
        (Part::Str(a), Part::Str(b)) => names.sym_str(a).cmp(names.sym_str(b)),
    };
    o.then_with(|| quick_cmp_aux_native(names, names.prefix(x), names.prefix(y)))
}

#[inline]
fn name_quick_cmp_native(names: &Names, x: Name, y: Name) -> Ordering {
    if x == y {
        return Ordering::Equal;
    }
    names
        .lean_hash(x)
        .cmp(&names.lean_hash(y))
        .then_with(|| quick_cmp_aux_native(names, x, y))
}

enum PhmEntry {
    Null,
    Single(Name, u64),
    Ref(Box<PhmNode>),
}

enum PhmNode {
    Entries(Box<[PhmEntry; 32]>),
    Collision(Vec<(Name, u64)>),
}

impl PhmNode {
    fn empty_entries() -> Self {
        Self::Entries(Box::new(std::array::from_fn(|_| PhmEntry::Null)))
    }

    fn insert(&mut self, shifted_hash: usize, depth: usize, k: Name, full_hash: u64) {
        match self {
            PhmNode::Collision(items) => {
                if let Some(slot) = items.iter_mut().find(|(k0, _)| *k0 == k) {
                    *slot = (k, full_hash);
                    return;
                }
                items.push((k, full_hash));
                if depth >= 7 || items.len() < 4 {
                    return;
                }
                let old = std::mem::take(items);
                let mut entries = Self::empty_entries();
                let shift = 5 * (depth - 1);
                for (ek, eh) in old {
                    entries.insert((eh as usize) >> shift, depth, ek, eh);
                }
                *self = entries;
            }
            PhmNode::Entries(slots) => {
                let j = shifted_hash & 31;
                match &mut slots[j] {
                    PhmEntry::Null => slots[j] = PhmEntry::Single(k, full_hash),
                    PhmEntry::Ref(node) => node.insert(shifted_hash >> 5, depth + 1, k, full_hash),
                    PhmEntry::Single(k0, h0) => {
                        if *k0 == k {
                            *h0 = full_hash;
                        } else {
                            let prev = (*k0, *h0);
                            slots[j] = PhmEntry::Ref(Box::new(PhmNode::Collision(vec![prev, (k, full_hash)])));
                        }
                    }
                }
            }
        }
    }

    fn assign_ranks(&self, out: &mut FxHashMap<Name, u32>, next: &mut u32) {
        match self {
            PhmNode::Collision(items) => {
                for &(k, _) in items {
                    out.insert(k, *next);
                    *next += 1;
                }
            }
            PhmNode::Entries(slots) => {
                for slot in slots.iter() {
                    match slot {
                        PhmEntry::Null => {}
                        PhmEntry::Single(k, _) => {
                            out.insert(*k, *next);
                            *next += 1;
                        }
                        PhmEntry::Ref(node) => node.assign_ranks(out, next),
                    }
                }
            }
        }
    }
}

fn compute_phm_ranks(names: &Names, mod_consts: &[Name]) -> FxHashMap<Name, u32> {
    let mut root = PhmNode::empty_entries();
    for &n in mod_consts {
        let h = names.lean_hash(n);
        root.insert(h as usize, 1, n, h);
    }
    let mut ranks = FxHashMap::with_capacity_and_hasher(mod_consts.len(), Default::default());
    let mut next = 0u32;
    root.assign_ranks(&mut ranks, &mut next);
    ranks
}

// ---------------------------------------------------------------------------
// Stage 1: sound static classifier over `ConstSection`, `Store`, and `.olean` `Expr`
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct ConstStaticInfo {
    rigid: bool,
    rigid_at_instances: bool,
    is_ctor: bool,
    non_class_proj_nparams: Option<u32>,
    class_proj_nparams: Option<u32>,
}

#[derive(Default)]
struct Stage1Caches {
    consts: FxHashMap<Name, ConstStaticInfo>,
    not_prop: FxHashMap<Name, bool>,
}

fn compute_const_static_info(
    st: &Store,
    env: &Env,
    info: &crate::info::Info,
    wk: &WellKnown,
    c: Name,
) -> ConstStaticInfo {
    let non_class_proj_nparams = info
        .projections
        .get(&c)
        .and_then(|p| (!p.from_class).then_some(p.nparams));
    let class_proj_nparams = info
        .projections
        .get(&c)
        .and_then(|p| p.from_class.then_some(p.nparams));
    if wk.native_ops.contains(&c)
        || info.matchers.contains_key(&c)
        || info.aux_recursors.contains(&c)
    {
        return ConstStaticInfo {
            rigid: false,
            rigid_at_instances: false,
            is_ctor: false,
            non_class_proj_nparams,
            class_proj_nparams,
        };
    }
    let Some(idx) = env.unseen_index_of(c) else {
        return ConstStaticInfo {
            rigid: false,
            rigid_at_instances: false,
            is_ctor: false,
            non_class_proj_nparams,
            class_proj_nparams,
        };
    };
    let tag = env.kind_tag(st, idx);
    let rigid = match tag {
        0 | 2 | 3 | 5 | 6 => true,
        1 => !matches!(info.red.get(&c), Some(Red::Reducible)),
        _ => false,
    };
    let rigid_at_instances = match tag {
        0 | 2 | 3 | 5 | 6 => true,
        1 => !matches!(info.red.get(&c), Some(Red::Reducible | Red::InstanceReducible))
            && class_proj_nparams.is_none(),
        _ => false,
    };
    ConstStaticInfo { rigid, rigid_at_instances, is_ctor: tag == 6, non_class_proj_nparams, class_proj_nparams }
}

fn compute_const_not_prop(st: &Store, env: &Env, c: Name) -> bool {
    let Some(idx) = env.unseen_index_of(c) else {
        return false;
    };
    match env.unmaterialized_source(idx) {
        Some((m, row)) => {
            let sec = env.mapped_module(m).section();
            let (mut cur, _) = sec.const_type_and_flags(row as usize);
            while let E::Pi(_, _, _, body) = sec.expr_view(cur) {
                cur = body.0;
            }
            matches!(sec.expr_view(cur), E::Sort(l) if !sec.level_maybe_zero(l.0))
        }
        None => {
            let mut cur = env.at(st, idx).ty;
            while let E::Pi(_, _, _, body) = st.ex.get(cur) {
                cur = body;
            }
            matches!(st.ex.get(cur), E::Sort(l) if !level_maybe_zero_store(st, l))
        }
    }
}

#[inline]
fn level_maybe_zero_store(st: &Store, l: Level) -> bool {
    if l == LevelStore::ZERO {
        return true;
    }
    matches!(st.lv.get(l), LNode::Max(_, _) | LNode::IMax(_, _))
}

fn level_is_always_zero_store(st: &Store, l: Level, depth: u8) -> bool {
    if l == LevelStore::ZERO {
        return true;
    }
    if depth >= 16 {
        return true;
    }
    match st.lv.get(l) {
        LNode::Zero => true,
        LNode::Max(a, b) => level_is_always_zero_store(st, a, depth + 1) && level_is_always_zero_store(st, b, depth + 1),
        LNode::IMax(_, b) => level_is_always_zero_store(st, b, depth + 1),
        _ => false,
    }
}

/// True when `c`'s resulting sort is syntactically `Type _` (`Sort (Succ _)`) under every universe
/// instantiation, so values of type `c ...` are never proofs (`isProof` is always false).
fn compute_const_always_type(st: &Store, env: &Env, c: Name) -> bool {
    let Some(idx) = env.unseen_index_of(c) else {
        return false;
    };
    match env.unmaterialized_source(idx) {
        Some((m, row)) => {
            let sec = env.mapped_module(m).section();
            let (mut cur, _) = sec.const_type_and_flags(row as usize);
            while let E::Pi(_, _, _, body) = sec.expr_view(cur) {
                cur = body.0;
            }
            matches!(sec.expr_view(cur), E::Sort(l) if sec.level_is_succ(l.0))
        }
        None => {
            let mut cur = env.at(st, idx).ty;
            while let E::Pi(_, _, _, body) = st.ex.get(cur) {
                cur = body;
            }
            matches!(st.ex.get(cur), E::Sort(l) if matches!(st.lv.get(l), LNode::Succ(_)))
        }
    }
}

/// Determine which argument positions of rigid constant `c` (at arity `nargs`) are guaranteed to
/// be indexed (never ignored as instances or proofs) by `LazyDiscrTree.pushArgs`.
fn build_const_sub_plan(
    st: &Store,
    env: &Env,
    info: &crate::info::Info,
    wk: &WellKnown,
    c: Name,
    nargs: u32,
) -> Option<ConstSubPlan> {
    if nargs == 0 || !compute_const_static_info(st, env, info, wk, c).rigid {
        return None;
    }
    let idx = env.unseen_index_of(c)?;
    let mut ty_pos: Option<u32> = None;
    let mut is_succ_sort: Vec<bool> = Vec::with_capacity(nargs as usize);
    let mut val_candidates: Vec<u32> = Vec::new();

    match env.unmaterialized_source(idx) {
        Some((m, row)) => {
            let sec = env.mapped_module(m).section();
            let (mut cur, _) = sec.const_type_and_flags(row as usize);
            for i in 0..nargs {
                let E::Pi(_, bi, dom, body) = sec.expr_view(cur) else {
                    break;
                };
                let (dom_is_sort, dom_is_succ_sort) = match sec.expr_view(dom.0) {
                    E::Sort(l) => (true, sec.level_is_succ(l.0)),
                    _ => (false, false),
                };
                is_succ_sort.push(dom_is_succ_sort);
                if ty_pos.is_none() && bi != crate::expr::BI::Inst && dom_is_sort {
                    ty_pos = Some(i);
                } else if bi == crate::expr::BI::Default {
                    let not_prop = if dom_is_sort {
                        true
                    } else {
                        let mut head = dom.0;
                        let mut app_args = 0u32;
                        while let E::App(f, _) = sec.expr_view(head) {
                            head = f.0;
                            app_args += 1;
                        }
                        match sec.expr_view(head) {
                            E::BVar(k) if app_args == 0 => (i as usize)
                                .checked_sub(1 + k as usize)
                                .is_some_and(|j| is_succ_sort[j]),
                            E::Const(dc, _) => sec
                                .find_name(dc.0, &st.names)
                                .is_some_and(|dn| compute_const_static_info(st, env, info, wk, dn).rigid && compute_const_always_type(st, env, dn)),
                            _ => false,
                        }
                    };
                    if not_prop {
                        val_candidates.push(i);
                    }
                }
                cur = body.0;
            }
        }
        None => {
            let mut cur = env.at(st, idx).ty;
            for i in 0..nargs {
                let E::Pi(_, bi, dom, body) = st.ex.get(cur) else {
                    break;
                };
                let (dom_is_sort, dom_is_succ_sort) = match st.ex.get(dom) {
                    E::Sort(l) => (true, matches!(st.lv.get(l), LNode::Succ(_))),
                    _ => (false, false),
                };
                is_succ_sort.push(dom_is_succ_sort);
                if ty_pos.is_none() && bi != crate::expr::BI::Inst && dom_is_sort {
                    ty_pos = Some(i);
                } else if bi == crate::expr::BI::Default {
                    let not_prop = if dom_is_sort {
                        true
                    } else {
                        let mut head = dom;
                        let mut app_args = 0u32;
                        while let E::App(f, _) = st.ex.get(head) {
                            head = f;
                            app_args += 1;
                        }
                        match st.ex.get(head) {
                            E::BVar(k) if app_args == 0 => (i as usize)
                                .checked_sub(1 + k as usize)
                                .is_some_and(|j| is_succ_sort[j]),
                            E::Const(dn, _) => compute_const_static_info(st, env, info, wk, dn).rigid && compute_const_always_type(st, env, dn),
                            _ => false,
                        }
                    };
                    if not_prop {
                        val_candidates.push(i);
                    }
                }
                cur = body;
            }
        }
    }

    let val_pos = match val_candidates.len() {
        0 => [None, None],
        1 => [Some(val_candidates[0]), None],
        n => [Some(val_candidates[n - 2]), Some(val_candidates[n - 1])],
    };
    if ty_pos.is_none() && val_pos[0].is_none() {
        return None;
    }
    Some(ConstSubPlan { ty_pos, val_pos })
}

fn index_const_sub_app<B: StaticExpr>(
    b: &mut B,
    sub: &mut ConstSubIndex,
    entry: BucketEntry,
    c: Name,
    nargs: u32,
    expr_id: B::Id,
    scratch: &mut Vec<B::Id>,
    sub_scratch: &mut Vec<B::Id>,
) -> bool {
    let head = unwind_app(b, expr_id, scratch);
    if scratch.len() as u32 != nargs || !matches!(b.head_kind(head), HeadKind::Const(Some(h)) if h == c) {
        return false;
    }
    let arg = |pos: u32| scratch[(nargs - 1 - pos) as usize];
    let plan = sub.plan;
    let ty_keys: smallvec::SmallVec<[TyKey; 2]> = match plan.ty_pos {
        Some(tp) => match classify_eq_ty(b, arg(tp), sub_scratch) {
            TyClass::Exact(tk) => smallvec::smallvec![tk],
            TyClass::ArrowAndOther => smallvec::smallvec![TyKey::Arrow, TyKey::Other],
            TyClass::Fallback => {
                sub.fallback.push(entry);
                return true;
            }
        },
        None => smallvec::smallvec![TyKey::Star],
    };
    let Some(p0) = plan.val_pos[0] else {
        for tk in ty_keys {
            sub.push_ty_star_star(tk, entry);
        }
        return true;
    };
    let v0_cls = classify_subterm(b, arg(p0), sub_scratch);
    let v1_cls = match plan.val_pos[1] {
        Some(p1) => classify_subterm(b, arg(p1), sub_scratch),
        None => SubClass::Star,
    };
    for ty_key in ty_keys {
        let push_with_v0 = |sub: &mut ConstSubIndex, k0: SubKey| match v1_cls {
            SubClass::Exact(k1) => sub.push_ty_v0_v1(ty_key, k0, k1, entry),
            SubClass::ArrowAndOther => {
                sub.push_ty_v0_v1(ty_key, k0, SubKey::Arrow, entry);
                sub.push_ty_v0_v1(ty_key, k0, SubKey::Other, entry);
            }
            SubClass::ConstAndLit(rc, rn) => {
                sub.push_ty_v0_v1(ty_key, k0, SubKey::Const(rc, rn), entry);
                sub.push_ty_v0_v1(ty_key, k0, SubKey::Lit, entry);
            }
            SubClass::LitAndStar => {
                sub.push_ty_v0_v1(ty_key, k0, SubKey::Lit, entry);
                sub.push_ty_v0_star(ty_key, k0, entry);
            }
            SubClass::ConstAndStar(rc, rn) => {
                sub.push_ty_v0_v1(ty_key, k0, SubKey::Const(rc, rn), entry);
                sub.push_ty_v0_star(ty_key, k0, entry);
            }
            SubClass::Star | SubClass::Fallback => sub.push_ty_v0_star(ty_key, k0, entry),
        };
        let push_with_star_v0 = |sub: &mut ConstSubIndex| match v1_cls {
            SubClass::Exact(k1) => sub.push_ty_star_v1(ty_key, k1, entry),
            SubClass::ArrowAndOther => {
                sub.push_ty_star_v1(ty_key, SubKey::Arrow, entry);
                sub.push_ty_star_v1(ty_key, SubKey::Other, entry);
            }
            SubClass::ConstAndLit(rc, rn) => {
                sub.push_ty_star_v1(ty_key, SubKey::Const(rc, rn), entry);
                sub.push_ty_star_v1(ty_key, SubKey::Lit, entry);
            }
            SubClass::LitAndStar => {
                sub.push_ty_star_v1(ty_key, SubKey::Lit, entry);
                sub.push_ty_star_star(ty_key, entry);
            }
            SubClass::ConstAndStar(rc, rn) => {
                sub.push_ty_star_v1(ty_key, SubKey::Const(rc, rn), entry);
                sub.push_ty_star_star(ty_key, entry);
            }
            SubClass::Star | SubClass::Fallback => sub.push_ty_star_star(ty_key, entry),
        };
        match v0_cls {
            SubClass::Fallback | SubClass::Star => push_with_star_v0(sub),
            SubClass::Exact(lk) => push_with_v0(sub, lk),
            SubClass::ArrowAndOther => {
                push_with_v0(sub, SubKey::Arrow);
                push_with_v0(sub, SubKey::Other);
            }
            SubClass::ConstAndLit(lc, ln) => {
                push_with_v0(sub, SubKey::Const(lc, ln));
                push_with_v0(sub, SubKey::Lit);
            }
            SubClass::LitAndStar => {
                push_with_v0(sub, SubKey::Lit);
                push_with_star_v0(sub);
            }
            SubClass::ConstAndStar(lc, ln) => {
                push_with_v0(sub, SubKey::Const(lc, ln));
                push_with_star_v0(sub);
            }
        }
    }
    true
}

fn index_const_sub_entry<B: StaticExpr>(
    kind: SearchKind,
    b: &mut B,
    sub: &mut ConstSubIndex,
    entry: BucketEntry,
    c: Name,
    nargs: u32,
    mut ty: B::Id,
    outer_scratch: &mut Vec<B::Id>,
    app_scratch: &mut Vec<B::Id>,
    sub_scratch: &mut Vec<B::Id>,
) {
    while let Some((_, body)) = b.peel_pi(ty) {
        ty = body;
    }
    let mut matched = false;
    match kind {
        SearchKind::LibrarySearch => {
            if index_const_sub_app(b, sub, entry, c, nargs, ty, app_scratch, sub_scratch) {
                matched = true;
            }
            let head = unwind_app(b, ty, outer_scratch);
            if outer_scratch.len() == 2 && matches!(b.head_kind(head), HeadKind::Const(Some(h)) if b.wk().iff == Some(h)) {
                let q = outer_scratch[0];
                let p = outer_scratch[1];
                if index_const_sub_app(b, sub, entry, c, nargs, p, app_scratch, sub_scratch) {
                    matched = true;
                }
                if index_const_sub_app(b, sub, entry, c, nargs, q, app_scratch, sub_scratch) {
                    matched = true;
                }
            }
        }
        SearchKind::Rewrites => {
            let head = unwind_app(b, ty, outer_scratch);
            let outer_nargs = outer_scratch.len();
            if matches!(b.head_kind(head), HeadKind::Const(Some(h))
                if (b.wk().eq == Some(h) && outer_nargs == 3) || (b.wk().iff == Some(h) && outer_nargs == 2))
            {
                let rhs = outer_scratch[0];
                let lhs = outer_scratch[1];
                if index_const_sub_app(b, sub, entry, c, nargs, lhs, app_scratch, sub_scratch) {
                    matched = true;
                }
                if index_const_sub_app(b, sub, entry, c, nargs, rhs, app_scratch, sub_scratch) {
                    matched = true;
                }
            }
        }
    }
    if !matched {
        sub.fallback.push(entry);
    }
}

const CONST_SUB_THRESHOLD: usize = 64;
const EQ_RHS_SUB_THRESHOLD: usize = 32;

fn index_eq_rhs_app<B: StaticExpr>(
    b: &mut B,
    sub: &mut EqRhsSubIndex,
    entry: BucketEntry,
    id: B::Id,
    app_scratch: &mut Vec<B::Id>,
    sub_scratch: &mut Vec<B::Id>,
) -> bool {
    let head = unwind_app(b, id, app_scratch);
    if app_scratch.len() != 3 || !matches!(b.head_kind(head), HeadKind::Const(Some(h)) if b.wk().eq == Some(h)) {
        return false;
    }
    let rhs = app_scratch[0];
    let cls = classify_subterm(b, rhs, sub_scratch);
    sub.push_class(cls, entry);
    true
}

fn index_eq_rhs_entry<B: StaticExpr>(
    kind: SearchKind,
    b: &mut B,
    sub: &mut EqRhsSubIndex,
    entry: BucketEntry,
    mut ty: B::Id,
    outer_scratch: &mut Vec<B::Id>,
    app_scratch: &mut Vec<B::Id>,
    sub_scratch: &mut Vec<B::Id>,
) {
    while let Some((_, body)) = b.peel_pi(ty) {
        ty = body;
    }
    let mut matched = false;
    match kind {
        SearchKind::LibrarySearch => {
            if index_eq_rhs_app(b, sub, entry, ty, app_scratch, sub_scratch) {
                matched = true;
            }
            let head = unwind_app(b, ty, outer_scratch);
            if outer_scratch.len() == 2 && matches!(b.head_kind(head), HeadKind::Const(Some(h)) if b.wk().iff == Some(h)) {
                let q = outer_scratch[0];
                let p = outer_scratch[1];
                if index_eq_rhs_app(b, sub, entry, p, app_scratch, sub_scratch) {
                    matched = true;
                }
                if index_eq_rhs_app(b, sub, entry, q, app_scratch, sub_scratch) {
                    matched = true;
                }
            }
        }
        SearchKind::Rewrites => {
            let head = unwind_app(b, ty, outer_scratch);
            let outer_nargs = outer_scratch.len();
            if matches!(b.head_kind(head), HeadKind::Const(Some(h))
                if (b.wk().eq == Some(h) && outer_nargs == 3) || (b.wk().iff == Some(h) && outer_nargs == 2))
            {
                let rhs = outer_scratch[0];
                let lhs = outer_scratch[1];
                if index_eq_rhs_app(b, sub, entry, lhs, app_scratch, sub_scratch) {
                    matched = true;
                }
                if index_eq_rhs_app(b, sub, entry, rhs, app_scratch, sub_scratch) {
                    matched = true;
                }
            }
        }
    }
    if !matched {
        sub.rhs_star.push(entry);
    }
}

fn ensure_eq_rhs_sub_indices<C: Core>(
    rt: &mut Rt<H<C>>,
    kind: SearchKind,
    header: Ref<'_, lean::EnvironmentHeader>,
    ty_q: QuerySubKey,
    lhs_q: QuerySubKey,
) {
    let ty_keys = matching_ty_keys(ty_q);
    let lhs_keys = matching_sub_keys(lhs_q);
    let mut todo: smallvec::SmallVec<[(TyKey, SubKey); 4]> = smallvec::SmallVec::new();
    {
        let buckets = &index_ref(rt, kind).buckets;
        for tk in ty_keys.into_iter().flatten() {
            for lk in lhs_keys.into_iter().flatten() {
                if !buckets.eq_rhs_sub.contains_key(&(tk, lk))
                    && buckets.eq_ty_lhs.get(&(tk, lk)).is_some_and(|v| v.len() >= EQ_RHS_SUB_THRESHOLD)
                {
                    todo.push((tk, lk));
                }
            }
        }
    }
    if todo.is_empty() {
        return;
    }
    let wk = WellKnown::lookup(&rt.host.elab_ref().m.st_ref().names);
    let mut caches = Stage1Caches::default();
    let mut sec_outer: Vec<u32> = Vec::new();
    let mut sec_app: Vec<u32> = Vec::new();
    let mut sec_sub: Vec<u32> = Vec::new();
    let mut store_outer: Vec<Expr> = Vec::new();
    let mut store_app: Vec<Expr> = Vec::new();
    let mut store_sub: Vec<Expr> = Vec::new();
    let mut lean_outer: Vec<Ref<'_, lean::Expr>> = Vec::new();
    let mut lean_app: Vec<Ref<'_, lean::Expr>> = Vec::new();
    let mut lean_sub: Vec<Ref<'_, lean::Expr>> = Vec::new();
    let mut cur_mapped: Option<(u32, FxHashMap<u32, Option<Name>>)> = None;
    let mut lean_name_cache: FxHashMap<usize, Option<Name>> = FxHashMap::default();
    let module_data = header.module_data();

    for (tk, lk) in todo {
        let Some(entries_copy) = index_ref(rt, kind).buckets.eq_ty_lhs.get(&(tk, lk)).cloned() else {
            continue;
        };
        let mut sub = EqRhsSubIndex::default();
        for entry in entries_copy {
            if entry.is_olean() {
                let cinfo = module_data
                    .get(entry.mod_idx as usize)
                    .expect("module_data index")
                    .constants()
                    .get(entry.idx())
                    .expect("mdata.constants index");
                let cval = match cinfo.view() {
                    ConstantInfoView::AxiomInfo(v) => v.val().to_constant_val(),
                    ConstantInfoView::DefnInfo(v) => v.val().to_constant_val(),
                    ConstantInfoView::ThmInfo(v) => v.val().to_constant_val(),
                    ConstantInfoView::OpaqueInfo(v) => v.val().to_constant_val(),
                    ConstantInfoView::QuotInfo(v) => v.val().to_constant_val(),
                    ConstantInfoView::InductInfo(v) => v.val().to_constant_val(),
                    ConstantInfoView::CtorInfo(v) => v.val().to_constant_val(),
                    ConstantInfoView::RecInfo(v) => v.val().to_constant_val(),
                };
                let mut backend = OleanExpr {
                    rt,
                    wk: &wk,
                    caches: &mut caches,
                    name_cache: &mut lean_name_cache,
                    _marker: std::marker::PhantomData,
                };
                index_eq_rhs_entry(
                    kind,
                    &mut backend,
                    &mut sub,
                    entry,
                    cval.type_(),
                    &mut lean_outer,
                    &mut lean_app,
                    &mut lean_sub,
                );
            } else {
                let meta = &rt.host.elab_ref().m;
                let st = meta.st_ref();
                let env = meta.env();
                let info = meta.info();
                match env.unmaterialized_source(entry.idx()) {
                    Some((mapped_mod, row)) => {
                        let sec = env.mapped_module(mapped_mod).section();
                        let (ty_node, _) = sec.const_type_and_flags(row as usize);
                        if cur_mapped.as_ref().is_none_or(|(m, _)| *m != mapped_mod) {
                            cur_mapped = Some((mapped_mod, FxHashMap::default()));
                        }
                        let name_cache = &mut cur_mapped.as_mut().unwrap().1;
                        let mut backend = SectionExpr {
                            sec,
                            st,
                            env,
                            info,
                            wk: &wk,
                            caches: &mut caches,
                            name_cache,
                        };
                        index_eq_rhs_entry(
                            kind,
                            &mut backend,
                            &mut sub,
                            entry,
                            ty_node,
                            &mut sec_outer,
                            &mut sec_app,
                            &mut sec_sub,
                        );
                    }
                    None => {
                        let c_info = env.at(st, entry.idx());
                        let mut backend = StoreExpr {
                            st,
                            env,
                            info,
                            wk: &wk,
                            caches: &mut caches,
                        };
                        index_eq_rhs_entry(
                            kind,
                            &mut backend,
                            &mut sub,
                            entry,
                            c_info.ty,
                            &mut store_outer,
                            &mut store_app,
                            &mut store_sub,
                        );
                    }
                }
            }
        }
        index_mut(rt, kind).buckets.eq_rhs_sub.insert((tk, lk), sub);
    }
}

fn ensure_const_sub_index<C: Core>(
    rt: &mut Rt<H<C>>,
    kind: SearchKind,
    header: Ref<'_, lean::EnvironmentHeader>,
    c: Name,
    nargs: u32,
) -> Option<ConstSubPlan> {
    if let Some(existing) = index_ref(rt, kind).buckets.const_sub.get(&(c, nargs)) {
        return existing.as_ref().map(|s| s.plan);
    }
    let entries = index_ref(rt, kind).buckets.root_buckets.get(&RootKey::Const(c, nargs))?;
    if entries.len() < CONST_SUB_THRESHOLD {
        return None;
    }
    let wk = WellKnown::lookup(&rt.host.elab_ref().m.st_ref().names);
    let plan = {
        let meta = &rt.host.elab_ref().m;
        build_const_sub_plan(meta.st_ref(), meta.env(), meta.info(), &wk, c, nargs)
    };
    let Some(plan) = plan else {
        index_mut(rt, kind).buckets.const_sub.insert((c, nargs), None);
        return None;
    };
    let entries_copy = entries.clone();
    let mut sub = ConstSubIndex::new(plan);
    let mut caches = Stage1Caches::default();
    let mut sec_outer: Vec<u32> = Vec::new();
    let mut sec_app: Vec<u32> = Vec::new();
    let mut sec_sub: Vec<u32> = Vec::new();
    let mut store_outer: Vec<Expr> = Vec::new();
    let mut store_app: Vec<Expr> = Vec::new();
    let mut store_sub: Vec<Expr> = Vec::new();
    let mut lean_outer: Vec<Ref<'_, lean::Expr>> = Vec::new();
    let mut lean_app: Vec<Ref<'_, lean::Expr>> = Vec::new();
    let mut lean_sub: Vec<Ref<'_, lean::Expr>> = Vec::new();
    let mut cur_mapped: Option<(u32, FxHashMap<u32, Option<Name>>)> = None;
    let mut lean_name_cache: FxHashMap<usize, Option<Name>> = FxHashMap::default();
    let module_data = header.module_data();

    for entry in entries_copy {
        if entry.is_olean() {
            let cinfo = module_data
                .get(entry.mod_idx as usize)
                .expect("module_data index")
                .constants()
                .get(entry.idx())
                .expect("mdata.constants index");
            let cval = match cinfo.view() {
                ConstantInfoView::AxiomInfo(v) => v.val().to_constant_val(),
                ConstantInfoView::DefnInfo(v) => v.val().to_constant_val(),
                ConstantInfoView::ThmInfo(v) => v.val().to_constant_val(),
                ConstantInfoView::OpaqueInfo(v) => v.val().to_constant_val(),
                ConstantInfoView::QuotInfo(v) => v.val().to_constant_val(),
                ConstantInfoView::InductInfo(v) => v.val().to_constant_val(),
                ConstantInfoView::CtorInfo(v) => v.val().to_constant_val(),
                ConstantInfoView::RecInfo(v) => v.val().to_constant_val(),
            };
            let mut backend = OleanExpr {
                rt,
                wk: &wk,
                caches: &mut caches,
                name_cache: &mut lean_name_cache,
                _marker: std::marker::PhantomData,
            };
            index_const_sub_entry(
                kind,
                &mut backend,
                &mut sub,
                entry,
                c,
                nargs,
                cval.type_(),
                &mut lean_outer,
                &mut lean_app,
                &mut lean_sub,
            );
        } else {
            let meta = &rt.host.elab_ref().m;
            let st = meta.st_ref();
            let env = meta.env();
            let info = meta.info();
            match env.unmaterialized_source(entry.idx()) {
                Some((mapped_mod, row)) => {
                    let sec = env.mapped_module(mapped_mod).section();
                    let (ty_node, _) = sec.const_type_and_flags(row as usize);
                    if cur_mapped.as_ref().is_none_or(|(m, _)| *m != mapped_mod) {
                        cur_mapped = Some((mapped_mod, FxHashMap::default()));
                    }
                    let name_cache = &mut cur_mapped.as_mut().unwrap().1;
                    let mut backend = SectionExpr {
                        sec,
                        st,
                        env,
                        info,
                        wk: &wk,
                        caches: &mut caches,
                        name_cache,
                    };
                    index_const_sub_entry(
                        kind,
                        &mut backend,
                        &mut sub,
                        entry,
                        c,
                        nargs,
                        ty_node,
                        &mut sec_outer,
                        &mut sec_app,
                        &mut sec_sub,
                    );
                }
                None => {
                    let c_info = env.at(st, entry.idx());
                    let mut backend = StoreExpr {
                        st,
                        env,
                        info,
                        wk: &wk,
                        caches: &mut caches,
                    };
                    index_const_sub_entry(
                        kind,
                        &mut backend,
                        &mut sub,
                        entry,
                        c,
                        nargs,
                        c_info.ty,
                        &mut store_outer,
                        &mut store_app,
                        &mut store_sub,
                    );
                }
            }
        }
    }
    index_mut(rt, kind).buckets.const_sub.insert((c, nargs), Some(sub));
    Some(plan)
}

#[derive(Clone, Copy)]
enum HeadKind {
    BVar(u32),
    Const(Option<Name>),
    Lit,
    Sort,
    Pi,
    Lam,
    Other,
    Fallback,
}

#[derive(Clone, Copy)]
enum PiBody {
    NonDep,
    DepNoLam,
    DepMaybeBeta,
}

trait StaticExpr {
    type Id: Copy;
    fn wk(&self) -> &WellKnown;
    fn sources(&self) -> (&Store, &Env, &crate::info::Info);
    fn const_static_info(&mut self, c: Name) -> ConstStaticInfo;
    #[inline]
    fn is_rigid_const(&mut self, c: Name) -> bool { self.const_static_info(c).rigid }
    #[inline]
    fn is_rigid_non_ctor_const(&mut self, c: Name) -> bool {
        let i = self.const_static_info(c);
        i.rigid && !i.is_ctor
    }
    #[inline]
    fn is_rigid_non_ctor_at_instances(&mut self, c: Name) -> bool {
        let i = self.const_static_info(c);
        i.rigid_at_instances && !i.is_ctor
    }
    #[inline]
    fn non_class_proj_nparams(&mut self, c: Name) -> Option<u32> {
        self.const_static_info(c).non_class_proj_nparams
    }
    #[inline]
    fn class_proj_nparams(&mut self, c: Name) -> Option<u32> {
        self.const_static_info(c).class_proj_nparams
    }
    #[inline]
    fn any_proj_nparams(&mut self, c: Name) -> Option<u32> {
        let i = self.const_static_info(c);
        i.non_class_proj_nparams.or(i.class_proj_nparams)
    }
    fn const_definitely_not_prop(&mut self, c: Name) -> bool;
    fn peel_pi(&mut self, id: Self::Id) -> Option<(Self::Id, Self::Id)>;
    fn peel_app(&mut self, id: Self::Id) -> Option<(Self::Id, Self::Id)>;
    fn proj_struct(&mut self, id: Self::Id) -> Option<Self::Id>;
    fn head_kind(&mut self, id: Self::Id) -> HeadKind;
    fn classify_pi_body(&mut self, id: Self::Id) -> PiBody;
    fn is_definitely_non_zero_sort(&mut self, id: Self::Id) -> bool;
}

// --- Backend 1: ConstSection (in-place on mmap bytes, zero Store allocation) ---

struct SectionExpr<'a, 'b> {
    sec: ConstSection<'a>,
    st: &'a Store,
    env: &'a Env,
    info: &'a crate::info::Info,
    wk: &'a WellKnown,
    caches: &'b mut Stage1Caches,
    name_cache: &'b mut FxHashMap<u32, Option<Name>>,
}

impl StaticExpr for SectionExpr<'_, '_> {
    type Id = u32;

    #[inline]
    fn wk(&self) -> &WellKnown {
        self.wk
    }

    fn sources(&self) -> (&Store, &Env, &crate::info::Info) {
        (self.st, self.env, self.info)
    }

    #[inline]
    fn const_static_info(&mut self, c: Name) -> ConstStaticInfo {
        if let Some(&v) = self.caches.consts.get(&c) {
            return v;
        }
        let v = compute_const_static_info(self.st, self.env, self.info, self.wk, c);
        self.caches.consts.insert(c, v);
        v
    }

    #[inline]
    fn const_definitely_not_prop(&mut self, c: Name) -> bool {
        if let Some(&v) = self.caches.not_prop.get(&c) {
            return v;
        }
        let v = compute_const_not_prop(self.st, self.env, c);
        self.caches.not_prop.insert(c, v);
        v
    }

    #[inline]
    fn peel_pi(&mut self, id: u32) -> Option<(u32, u32)> {
        if let E::Pi(_, _, d, b) = self.sec.expr_view(id) {
            Some((d.0, b.0))
        } else {
            None
        }
    }

    #[inline]
    fn peel_app(&mut self, id: u32) -> Option<(u32, u32)> {
        if let E::App(f, a) = self.sec.expr_view(id) {
            Some((f.0, a.0))
        } else {
            None
        }
    }

    #[inline]
    fn proj_struct(&mut self, id: u32) -> Option<u32> {
        if let E::Proj(_, _, a) = self.sec.expr_view(id) {
            Some(a.0)
        } else {
            None
        }
    }

    #[inline]
    fn head_kind(&mut self, id: u32) -> HeadKind {
        match self.sec.expr_view(id) {
            E::BVar(i) => HeadKind::BVar(i),
            E::Const(n, _) => {
                let resolved = *self
                    .name_cache
                    .entry(n.0)
                    .or_insert_with(|| self.sec.find_name(n.0, &self.st.names));
                HeadKind::Const(resolved)
            }
            E::Nat(_) | E::BigNat(_) | E::Str(_) => HeadKind::Lit,
            E::Sort(_) => HeadKind::Sort,
            E::Pi(_, _, _, _) => HeadKind::Pi,
            E::Lam(_, _, _, _) => HeadKind::Lam,
            E::MData(_, _) | E::Let(_, _, _, _, _) | E::Proj(_, _, _) => {
                HeadKind::Fallback
            }
            E::App(_, _) | E::FVar(_) | E::MVar(_) => HeadKind::Other,
        }
    }

    fn classify_pi_body(&mut self, id: u32) -> PiBody {
        let mut stack = [(id, 0u32); 64];
        let mut sp = 1usize;
        let mut steps = 0usize;
        let mut has_bvar0 = false;
        let mut has_lam = false;
        while sp > 0 {
            steps += 1;
            if steps > 256 {
                return PiBody::DepMaybeBeta;
            }
            sp -= 1;
            let (cur, depth) = stack[sp];
            match self.sec.expr_view(cur) {
                E::BVar(i) => {
                    if i == depth {
                        has_bvar0 = true;
                        if has_lam {
                            return PiBody::DepMaybeBeta;
                        }
                    }
                }
                E::App(f, a) => {
                    if sp + 2 > stack.len() {
                        return PiBody::DepMaybeBeta;
                    }
                    stack[sp] = (a.0, depth);
                    stack[sp + 1] = (f.0, depth);
                    sp += 2;
                }
                E::Pi(_, _, d, b) => {
                    if sp + 2 > stack.len() {
                        return PiBody::DepMaybeBeta;
                    }
                    stack[sp] = (b.0, depth + 1);
                    stack[sp + 1] = (d.0, depth);
                    sp += 2;
                }
                E::Lam(_, _, d, b) => {
                    has_lam = true;
                    if has_bvar0 {
                        return PiBody::DepMaybeBeta;
                    }
                    if sp + 2 > stack.len() {
                        return PiBody::DepMaybeBeta;
                    }
                    stack[sp] = (b.0, depth + 1);
                    stack[sp + 1] = (d.0, depth);
                    sp += 2;
                }
                E::Let(_, t, v, b, _) => {
                    if sp + 3 > stack.len() {
                        return PiBody::DepMaybeBeta;
                    }
                    stack[sp] = (b.0, depth + 1);
                    stack[sp + 1] = (v.0, depth);
                    stack[sp + 2] = (t.0, depth);
                    sp += 3;
                }
                E::Proj(_, _, y) | E::MData(_, y) => {
                    if sp + 1 > stack.len() {
                        return PiBody::DepMaybeBeta;
                    }
                    stack[sp] = (y.0, depth);
                    sp += 1;
                }
                _ => {}
            }
        }
        if !has_bvar0 {
            PiBody::NonDep
        } else if !has_lam {
            PiBody::DepNoLam
        } else {
            PiBody::DepMaybeBeta
        }
    }

    #[inline]
    fn is_definitely_non_zero_sort(&mut self, id: u32) -> bool {
        matches!(self.sec.expr_view(id), E::Sort(l) if !self.sec.level_is_always_zero(l.0))
    }
}

// --- Backend 2: decoded Store `Expr` ---

struct StoreExpr<'a, 'b> {
    st: &'a Store,
    env: &'a Env,
    info: &'a crate::info::Info,
    wk: &'a WellKnown,
    caches: &'b mut Stage1Caches,
}

impl StaticExpr for StoreExpr<'_, '_> {
    type Id = Expr;

    #[inline]
    fn wk(&self) -> &WellKnown {
        self.wk
    }

    fn sources(&self) -> (&Store, &Env, &crate::info::Info) {
        (self.st, self.env, self.info)
    }

    #[inline]
    fn const_static_info(&mut self, c: Name) -> ConstStaticInfo {
        if let Some(&v) = self.caches.consts.get(&c) {
            return v;
        }
        let v = compute_const_static_info(self.st, self.env, self.info, self.wk, c);
        self.caches.consts.insert(c, v);
        v
    }

    #[inline]
    fn const_definitely_not_prop(&mut self, c: Name) -> bool {
        if let Some(&v) = self.caches.not_prop.get(&c) {
            return v;
        }
        let v = compute_const_not_prop(self.st, self.env, c);
        self.caches.not_prop.insert(c, v);
        v
    }

    #[inline]
    fn peel_pi(&mut self, id: Expr) -> Option<(Expr, Expr)> {
        if let E::Pi(_, _, d, b) = self.st.ex.get(id) {
            Some((d, b))
        } else {
            None
        }
    }

    #[inline]
    fn peel_app(&mut self, id: Expr) -> Option<(Expr, Expr)> {
        if let E::App(f, a) = self.st.ex.get(id) {
            Some((f, a))
        } else {
            None
        }
    }

    #[inline]
    fn proj_struct(&mut self, id: Expr) -> Option<Expr> {
        if let E::Proj(_, _, a) = self.st.ex.get(id) {
            Some(a)
        } else {
            None
        }
    }

    #[inline]
    fn head_kind(&mut self, id: Expr) -> HeadKind {
        match self.st.ex.get(id) {
            E::BVar(i) => HeadKind::BVar(i),
            E::Const(n, _) => HeadKind::Const(Some(n)),
            E::Nat(_) | E::BigNat(_) | E::Str(_) => HeadKind::Lit,
            E::Sort(_) => HeadKind::Sort,
            E::Pi(_, _, _, _) => HeadKind::Pi,
            E::Lam(_, _, _, _) => HeadKind::Lam,
            E::MData(_, _) | E::Let(_, _, _, _, _) | E::Proj(_, _, _) => {
                HeadKind::Fallback
            }
            E::App(_, _) | E::FVar(_) | E::MVar(_) => HeadKind::Other,
        }
    }

    #[inline]
    fn classify_pi_body(&mut self, id: Expr) -> PiBody {
        if self.st.ex.lbr(id) == 0 {
            PiBody::NonDep
        } else {
            PiBody::DepMaybeBeta
        }
    }

    #[inline]
    fn is_definitely_non_zero_sort(&mut self, id: Expr) -> bool {
        matches!(self.st.ex.get(id), E::Sort(l) if !level_is_always_zero_store(self.st, l, 0))
    }
}

// --- Backend 3: plain `.olean` `Ref<'a, lean::Expr>` ---

struct OleanExpr<'a, 'b, C: Core> {
    rt: &'b mut Rt<H<C>>,
    wk: &'b WellKnown,
    caches: &'b mut Stage1Caches,
    name_cache: &'b mut FxHashMap<usize, Option<Name>>,
    _marker: std::marker::PhantomData<&'a ()>,
}

impl<'a, C: Core> StaticExpr for OleanExpr<'a, '_, C> {
    type Id = Ref<'a, lean::Expr>;

    #[inline]
    fn wk(&self) -> &WellKnown {
        self.wk
    }

    fn sources(&self) -> (&Store, &Env, &crate::info::Info) {
        let m = &self.rt.host.elab_ref().m;
        (m.st_ref(), m.env(), m.info())
    }

    #[inline]
    fn const_static_info(&mut self, c: Name) -> ConstStaticInfo {
        if let Some(&v) = self.caches.consts.get(&c) {
            return v;
        }
        let meta = &self.rt.host.elab_ref().m;
        let v = compute_const_static_info(meta.st_ref(), meta.env(), meta.info(), self.wk, c);
        self.caches.consts.insert(c, v);
        v
    }

    #[inline]
    fn const_definitely_not_prop(&mut self, c: Name) -> bool {
        if let Some(&v) = self.caches.not_prop.get(&c) {
            return v;
        }
        let meta = &self.rt.host.elab_ref().m;
        let v = compute_const_not_prop(meta.st_ref(), meta.env(), c);
        self.caches.not_prop.insert(c, v);
        v
    }

    #[inline]
    fn peel_pi(&mut self, id: Ref<'a, lean::Expr>) -> Option<(Ref<'a, lean::Expr>, Ref<'a, lean::Expr>)> {
        match id.view(self.rt).ok()? {
            ExprView::ForallE(v) => Some((v.binder_type(self.rt).ok()?, v.body(self.rt).ok()?)),
            _ => None,
        }
    }

    #[inline]
    fn peel_app(&mut self, id: Ref<'a, lean::Expr>) -> Option<(Ref<'a, lean::Expr>, Ref<'a, lean::Expr>)> {
        match id.view(self.rt).ok()? {
            ExprView::App(v) => Some((v.fn_(self.rt).ok()?, v.arg(self.rt).ok()?)),
            _ => None,
        }
    }

    #[inline]
    fn proj_struct(&mut self, id: Ref<'a, lean::Expr>) -> Option<Ref<'a, lean::Expr>> {
        match id.view(self.rt).ok()? {
            ExprView::Proj(p) => p.struct_(self.rt).ok(),
            _ => None,
        }
    }

    #[inline]
    fn head_kind(&mut self, id: Ref<'a, lean::Expr>) -> HeadKind {
        let Ok(v) = id.view(self.rt) else {
            return HeadKind::Fallback;
        };
        match v {
            ExprView::Bvar(b) => match b.de_bruijn_index(self.rt).ok().and_then(|n| n.to_machine::<u32>()) {
                Some(i) => HeadKind::BVar(i),
                None => HeadKind::Fallback,
            },
            ExprView::Const(c) => {
                let Ok(name) = c.decl_name(self.rt) else {
                    return HeadKind::Fallback;
                };
                let addr = name.addr();
                let resolved = *self.name_cache.entry(addr).or_insert_with(|| {
                    find_lean_name(&self.rt.host.elab_ref().m.st_ref().names, name)
                });
                HeadKind::Const(resolved)
            }
            ExprView::Lit(_) => HeadKind::Lit,
            ExprView::Sort(_) => HeadKind::Sort,
            ExprView::ForallE(_) => HeadKind::Pi,
            ExprView::Lam(_) => HeadKind::Lam,
            ExprView::Mdata(_) | ExprView::LetE(_) | ExprView::Proj(_) => {
                HeadKind::Fallback
            }
            ExprView::App(_) | ExprView::Fvar(_) | ExprView::Mvar(_) => HeadKind::Other,
        }
    }

    fn classify_pi_body(&mut self, id: Ref<'a, lean::Expr>) -> PiBody {
        let mut stack = [(id, 0u32); 64];
        let mut sp = 1usize;
        let mut steps = 0usize;
        let mut has_bvar0 = false;
        let mut has_lam = false;
        while sp > 0 {
            steps += 1;
            if steps > 256 {
                return PiBody::DepMaybeBeta;
            }
            sp -= 1;
            let (cur, depth) = stack[sp];
            let Ok(v) = cur.view(self.rt) else {
                return PiBody::DepMaybeBeta;
            };
            match v {
                ExprView::Bvar(b) => {
                    if b.de_bruijn_index(self.rt).ok().and_then(|n| n.to_machine::<u32>()) == Some(depth) {
                        has_bvar0 = true;
                        if has_lam {
                            return PiBody::DepMaybeBeta;
                        }
                    }
                }
                ExprView::App(a) => {
                    if sp + 2 > stack.len() { return PiBody::DepMaybeBeta; }
                    let (Ok(f), Ok(arg)) = (a.fn_(self.rt), a.arg(self.rt)) else { return PiBody::DepMaybeBeta };
                    stack[sp] = (arg, depth);
                    stack[sp + 1] = (f, depth);
                    sp += 2;
                }
                ExprView::ForallE(p) => {
                    if sp + 2 > stack.len() { return PiBody::DepMaybeBeta; }
                    let (Ok(d), Ok(b)) = (p.binder_type(self.rt), p.body(self.rt)) else { return PiBody::DepMaybeBeta };
                    stack[sp] = (b, depth + 1);
                    stack[sp + 1] = (d, depth);
                    sp += 2;
                }
                ExprView::Lam(p) => {
                    has_lam = true;
                    if has_bvar0 { return PiBody::DepMaybeBeta; }
                    if sp + 2 > stack.len() { return PiBody::DepMaybeBeta; }
                    let (Ok(d), Ok(b)) = (p.binder_type(self.rt), p.body(self.rt)) else { return PiBody::DepMaybeBeta };
                    stack[sp] = (b, depth + 1);
                    stack[sp + 1] = (d, depth);
                    sp += 2;
                }
                ExprView::LetE(l) => {
                    if sp + 3 > stack.len() { return PiBody::DepMaybeBeta; }
                    let (Ok(t), Ok(val), Ok(b)) = (l.type_(self.rt), l.value(self.rt), l.body(self.rt)) else { return PiBody::DepMaybeBeta };
                    stack[sp] = (b, depth + 1);
                    stack[sp + 1] = (val, depth);
                    stack[sp + 2] = (t, depth);
                    sp += 3;
                }
                ExprView::Proj(p) => {
                    if sp + 1 > stack.len() { return PiBody::DepMaybeBeta; }
                    let Ok(y) = p.struct_(self.rt) else { return PiBody::DepMaybeBeta };
                    stack[sp] = (y, depth);
                    sp += 1;
                }
                ExprView::Mdata(m) => {
                    if sp + 1 > stack.len() { return PiBody::DepMaybeBeta; }
                    let Ok(y) = m.expr(self.rt) else { return PiBody::DepMaybeBeta };
                    stack[sp] = (y, depth);
                    sp += 1;
                }
                _ => {}
            }
        }
        if !has_bvar0 {
            PiBody::NonDep
        } else if !has_lam {
            PiBody::DepNoLam
        } else {
            PiBody::DepMaybeBeta
        }
    }
    #[inline]
    fn is_definitely_non_zero_sort(&mut self, id: Ref<'a, lean::Expr>) -> bool {
        let Ok(ExprView::Sort(s)) = id.view(self.rt) else {
            return false;
        };
        let Ok(u) = s.u(self.rt) else {
            return false;
        };
        matches!(u.view(self.rt), Ok(lean::LevelView::Succ(_) | lean::LevelView::Param(_)))
    }
}

#[inline]
fn unwind_app<B: StaticExpr>(b: &mut B, mut id: B::Id, rev_args: &mut Vec<B::Id>) -> B::Id {
    rev_args.clear();
    while let Some((f, a)) = b.peel_app(id) {
        rev_args.push(a);
        id = f;
    }
    id
}

fn eq_type_definitely_not_prop<B: StaticExpr>(
    b: &mut B,
    ty_id: B::Id,
    pi_doms: &[B::Id],
    scratch: &mut Vec<B::Id>,
) -> bool {
    let head = unwind_app(b, ty_id, scratch);
    match b.head_kind(head) {
        HeadKind::Sort => true,
        HeadKind::BVar(idx) => {
            let Some(pos) = pi_doms.len().checked_sub(1 + idx as usize) else {
                return false;
            };
            let nargs = scratch.len();
            let mut dom = pi_doms[pos];
            let mut n_pi = 0usize;
            while let Some((_, body)) = b.peel_pi(dom) {
                dom = body;
                n_pi += 1;
            }
            nargs <= n_pi && b.is_definitely_non_zero_sort(dom)
        }
        HeadKind::Const(Some(c)) => b.const_definitely_not_prop(c),
        HeadKind::Pi => {
            let mut cur = ty_id;
            let mut extra = 0usize;
            while let Some((_, body)) = b.peel_pi(cur) {
                cur = body;
                extra += 1;
            }
            let inner_head = unwind_app(b, cur, scratch);
            match b.head_kind(inner_head) {
                HeadKind::Sort => true,
                HeadKind::Const(Some(c)) => b.const_definitely_not_prop(c),
                HeadKind::BVar(idx) => {
                    let Some(orig_idx) = (idx as usize).checked_sub(extra) else {
                        return false;
                    };
                    let Some(pos) = pi_doms.len().checked_sub(1 + orig_idx) else {
                        return false;
                    };
                    scratch.is_empty() && b.is_definitely_non_zero_sort(pi_doms[pos])
                }
                _ => false,
            }
        }
        _ => false,
    }
}

enum AliasTy {
    Const(Name, u32),
    Arrow,
    Other,
    Arg(u32),
}

fn pi_body_is_nondep(root: Expr, get: &impl Fn(Expr) -> E) -> Option<bool> {
    let mut stack = [(root, 0u32); 64];
    let mut sp = 1usize;
    let mut steps = 0usize;
    let mut has_bvar0 = false;
    let mut has_lam = false;
    while sp > 0 {
        steps += 1;
        if steps > 256 {
            return None;
        }
        sp -= 1;
        let (cur, depth) = stack[sp];
        match get(cur) {
            E::BVar(i) if i == depth => {
                has_bvar0 = true;
                if has_lam {
                    return None;
                }
            }
            E::App(f, a) => {
                if sp + 2 > stack.len() { return None; }
                stack[sp] = (a, depth);
                stack[sp + 1] = (f, depth);
                sp += 2;
            }
            E::Pi(_, _, d, b) => {
                if sp + 2 > stack.len() { return None; }
                stack[sp] = (b, depth + 1);
                stack[sp + 1] = (d, depth);
                sp += 2;
            }
            E::Lam(_, _, d, b) => {
                has_lam = true;
                if has_bvar0 || sp + 2 > stack.len() { return None; }
                stack[sp] = (b, depth + 1);
                stack[sp + 1] = (d, depth);
                sp += 2;
            }
            E::Let(_, t, v, b, _) => {
                if sp + 3 > stack.len() { return None; }
                stack[sp] = (b, depth + 1);
                stack[sp + 1] = (v, depth);
                stack[sp + 2] = (t, depth);
                sp += 3;
            }
            E::Proj(_, _, y) | E::MData(_, y) => {
                if sp + 1 > stack.len() { return None; }
                stack[sp] = (y, depth);
                sp += 1;
            }
            _ => {}
        }
    }
    Some(!has_bvar0)
}

fn fixed_ty_result(mut value: Expr, nargs: u32, get: impl Fn(Expr) -> E) -> Option<AliasTy> {
    let mut rem = nargs;
    let mut peeled = 0u32;
    while let E::Lam(_, _, _, body) = get(value) {
        rem = rem.checked_sub(1)?;
        peeled += 1;
        value = body;
    }
    let mut extra = rem;
    while let E::App(f, _) = get(value) {
        extra = extra.checked_add(1)?;
        value = f;
    }
    match get(value) {
        E::Const(c, _) => Some(AliasTy::Const(c, extra)),
        E::Sort(_) if extra == 0 => Some(AliasTy::Other),
        E::Pi(_, _, _, body) if extra == 0 => {
            if pi_body_is_nondep(body, &get)? {
                Some(AliasTy::Arrow)
            } else {
                Some(AliasTy::Other)
            }
        }
        E::BVar(k) if extra == 0 && k < peeled => Some(AliasTy::Arg(k)),
        _ => None,
    }
}

fn alias_ty_result<B: StaticExpr>(b: &B, c: Name, nargs: u32) -> Option<AliasTy> {
    let (st, env, info) = b.sources();
    if !matches!(info.red.get(&c), Some(Red::Reducible))
        || info.projections.contains_key(&c)
        || info.matchers.contains_key(&c)
        || info.aux_recursors.contains(&c)
        || b.wk().native_ops.contains(&c)
    {
        return None;
    }
    let i = env.unseen_index_of(c)?;
    if let Some((m, row)) = env.unmaterialized_source(i) {
        let sec = env.mapped_module(m).section();
        let body = Expr(sec.definition_node(row as usize)?);
        match fixed_ty_result(body, nargs, |e| sec.expr_view(e.0))? {
            AliasTy::Const(n, k) => Some(AliasTy::Const(sec.find_name(n.0, &st.names)?, k)),
            other => Some(other),
        }
    } else {
        let d = env.at(st, i);
        match d.kind {
            Kind::Def { value, partial: false, .. } if !d.unsafe_ => {
                fixed_ty_result(value, nargs, |e| st.ex.get(e))
            }
            _ => None,
        }
    }
}

fn is_special_nat_ty(wk: &WellKnown, c: Name, nargs: u32) -> bool {
    (wk.nat_zero == Some(c) && nargs == 0)
        || (wk.nat_succ == Some(c) && nargs == 1)
        || (wk.of_nat == Some(c) && nargs == 3)
        || (wk.nat_add == Some(c) && nargs == 2)
        || (wk.add_add == Some(c) && nargs == 4)
        || (wk.hadd_hadd == Some(c) && nargs == 6)
}

fn classify_eq_ty<B: StaticExpr>(b: &mut B, id: B::Id, scratch: &mut Vec<B::Id>) -> TyClass {
    classify_eq_ty_depth(b, id, scratch, 0)
}

fn classify_eq_ty_depth<B: StaticExpr>(
    b: &mut B,
    id: B::Id,
    scratch: &mut Vec<B::Id>,
    depth: u8,
) -> TyClass {
    if depth >= 8 {
        return TyClass::Fallback;
    }
    let head = unwind_app(b, id, scratch);
    let nargs = scratch.len() as u32;
    match b.head_kind(head) {
        HeadKind::BVar(_) => TyClass::Exact(TyKey::Star),
        HeadKind::Sort => TyClass::Exact(TyKey::Other),
        HeadKind::Pi if nargs == 0 => {
            let Some((_, body)) = b.peel_pi(head) else {
                return TyClass::Fallback;
            };
            match b.classify_pi_body(body) {
                PiBody::NonDep => TyClass::Exact(TyKey::Arrow),
                PiBody::DepNoLam => TyClass::Exact(TyKey::Other),
                PiBody::DepMaybeBeta => TyClass::ArrowAndOther,
            }
        }
        HeadKind::Fallback => {
            if let Some(s_arg) = b.proj_struct(head)
                && is_stuck_non_ctor(b, s_arg, 0)
            {
                return TyClass::Exact(TyKey::Proj);
            }
            TyClass::Fallback
        }
        HeadKind::Const(Some(c)) => {
            if b.is_rigid_const(c) {
                return if is_special_nat_ty(b.wk(), c, nargs) {
                    TyClass::Fallback
                } else {
                    TyClass::Exact(TyKey::Const(c, nargs))
                };
            }
            if let Some(nparams) = b.non_class_proj_nparams(c)
                && nargs > nparams
            {
                let struct_arg = scratch[(nargs - 1 - nparams) as usize];
                if is_stuck_non_ctor(b, struct_arg, 0) {
                    return TyClass::Exact(TyKey::Proj);
                }
            } else if let Some(nparams) = b.class_proj_nparams(c)
                && nargs > nparams
            {
                let struct_arg = scratch[(nargs - 1 - nparams) as usize];
                if is_stuck_at_instances(b, struct_arg, 0) {
                    return TyClass::Exact(TyKey::Proj);
                }
            }
            let mut cur_c = c;
            let mut cur_n = nargs;
            for step in 0..8 {
                let Some(res) = alias_ty_result(b, cur_c, cur_n) else {
                    return TyClass::Fallback;
                };
                match res {
                    AliasTy::Const(n, k) => {
                        if b.is_rigid_const(n) {
                            return if is_special_nat_ty(b.wk(), n, k) {
                                TyClass::Fallback
                            } else {
                                TyClass::Exact(TyKey::Const(n, k))
                            };
                        }
                        cur_c = n;
                        cur_n = k;
                    }
                    AliasTy::Arrow => return TyClass::Exact(TyKey::Arrow),
                    AliasTy::Other => return TyClass::Exact(TyKey::Other),
                    AliasTy::Arg(k) if step == 0 => {
                        let arg_id = scratch[k as usize];
                        return classify_eq_ty_depth(b, arg_id, scratch, depth + 1);
                    }
                    AliasTy::Arg(_) => return TyClass::Fallback,
                }
            }
            TyClass::Fallback
        }
        _ => TyClass::Fallback,
    }
}

fn definitely_not_numeral<B: StaticExpr>(b: &mut B, id: B::Id, scratch: &mut Vec<B::Id>) -> bool {
    let head = unwind_app(b, id, scratch);
    let nargs = scratch.len();
    match b.head_kind(head) {
        HeadKind::BVar(_) | HeadKind::Sort | HeadKind::Pi => true,
        HeadKind::Const(Some(c)) => {
            let wk = b.wk();
            !(wk.nat_zero == Some(c) && nargs == 0)
                && !(wk.nat_succ == Some(c) && nargs == 1)
                && !(wk.of_nat == Some(c) && nargs == 3)
        }
        _ => false,
    }
}

fn classify_subterm<B: StaticExpr>(b: &mut B, id: B::Id, scratch: &mut Vec<B::Id>) -> SubClass {
    let head = unwind_app(b, id, scratch);
    let nargs = scratch.len() as u32;
    let last_arg = scratch.first().copied();
    match b.head_kind(head) {
        HeadKind::BVar(_) => SubClass::Star,
        HeadKind::Lit => SubClass::Exact(SubKey::Lit),
        HeadKind::Sort => SubClass::Exact(SubKey::Other),
        HeadKind::Lam if nargs == 0 => SubClass::Exact(SubKey::Other),
        HeadKind::Pi if nargs == 0 => {
            if let Some((_, body)) = b.peel_pi(head) {
                match b.classify_pi_body(body) {
                    PiBody::NonDep => SubClass::Exact(SubKey::Arrow),
                    PiBody::DepNoLam => SubClass::Exact(SubKey::Other),
                    PiBody::DepMaybeBeta => SubClass::ArrowAndOther,
                }
            } else {
                SubClass::Fallback
            }
        }
        HeadKind::Const(Some(c)) => {
            let (is_zero, is_succ, is_of_nat, is_add, is_nat_add) = {
                let wk = b.wk();
                (
                    wk.nat_zero == Some(c) && nargs == 0,
                    wk.nat_succ == Some(c) && nargs == 1,
                    wk.of_nat == Some(c) && nargs == 3,
                    (wk.add_add == Some(c) && nargs == 4) || (wk.hadd_hadd == Some(c) && nargs == 6),
                    wk.nat_add == Some(c) && nargs == 2,
                )
            };
            if is_zero {
                return SubClass::Exact(SubKey::Lit);
            }
            if is_succ {
                return SubClass::LitAndStar;
            }
            if is_of_nat {
                return if b.is_rigid_const(c) {
                    SubClass::ConstAndLit(c, 3)
                } else {
                    SubClass::Fallback
                };
            }
            if is_add {
                if !b.is_rigid_const(c) {
                    return SubClass::Fallback;
                }
                if let Some(arg) = last_arg
                    && definitely_not_numeral(b, arg, scratch)
                {
                    return SubClass::Exact(SubKey::Const(c, nargs));
                }
                return SubClass::ConstAndStar(c, nargs);
            }
            if is_nat_add {
                if let Some(arg) = last_arg
                    && definitely_not_numeral(b, arg, scratch)
                {
                    return SubClass::Exact(SubKey::Const(c, 2));
                }
                return SubClass::ConstAndStar(c, 2);
            }
            if !b.is_rigid_const(c) {
                // Non-class `@[reducible]` structure projection (e.g. `Array.toList`, `Fin.val`, `Prod.fst`, `Subtype.val`):
                // unfolds to `.proj S i s` and does NOT reduce further when `s` is stuck.
                if let Some(nparams) = b.non_class_proj_nparams(c) {
                    if nargs > nparams {
                        let struct_arg = scratch[(nargs - 1 - nparams) as usize];
                        if is_stuck_non_ctor(b, struct_arg, 0) {
                            return SubClass::Exact(SubKey::Proj);
                        }
                    }
                    return SubClass::Fallback;
                }
                if let Some(nparams) = b.class_proj_nparams(c) {
                    if nargs > nparams {
                        let struct_arg = scratch[(nargs - 1 - nparams) as usize];
                        if is_stuck_at_instances(b, struct_arg, 0) {
                            return SubClass::Exact(SubKey::Proj);
                        }
                    }
                    return SubClass::Fallback;
                }
                match alias_result(b, c, nargs) {
                    Some(AliasRoot::StopHere) => return SubClass::Exact(SubKey::Other),
                    Some(AliasRoot::Key(RootKey::Const(n, k))) if b.is_rigid_const(n) => {
                        let wk = b.wk();
                        let special = (wk.nat_zero == Some(n) && k == 0)
                            || (wk.nat_succ == Some(n) && k == 1)
                            || (wk.of_nat == Some(n) && k == 3)
                            || (wk.add_add == Some(n) && k == 4)
                            || (wk.hadd_hadd == Some(n) && k == 6)
                            || (wk.nat_add == Some(n) && k == 2);
                        if !special {
                            return SubClass::Exact(SubKey::Const(n, k));
                        }
                    }
                    Some(AliasRoot::ArgApp { arg_idx, .. }) if (arg_idx as usize) < scratch.len() => {
                        let arg = scratch[scratch.len() - 1 - arg_idx as usize];
                        let a_head = unwind_app(b, arg, scratch);
                        if matches!(b.head_kind(a_head), HeadKind::BVar(_)) {
                            return SubClass::Star;
                        }
                    }
                    _ => {}
                }
                return SubClass::Fallback;
            }
            SubClass::Exact(SubKey::Const(c, nargs))
        }
        HeadKind::Fallback => {
            if let Some(s_arg) = b.proj_struct(head)
                && is_stuck_non_ctor(b, s_arg, 0)
            {
                return SubClass::Exact(SubKey::Proj);
            }
            SubClass::Fallback
        }
        _ => SubClass::Fallback,
    }
}

fn classify_eq<B: StaticExpr>(
    b: &mut B,
    buckets: &mut BucketStore,
    entry: BucketEntry,
    ty_id: B::Id,
    lhs_id: B::Id,
    rhs_id: B::Id,
    pi_doms: &[B::Id],
    scratch: &mut Vec<B::Id>,
) {
    let ty_keys: smallvec::SmallVec<[TyKey; 2]> = match classify_eq_ty(b, ty_id, scratch) {
        TyClass::Exact(tk) => smallvec::smallvec![tk],
        TyClass::ArrowAndOther => smallvec::smallvec![TyKey::Arrow, TyKey::Other],
        TyClass::Fallback => {
            buckets.eq_fallback.push(entry);
            return;
        }
    };
    if !eq_type_definitely_not_prop(b, ty_id, pi_doms, scratch) {
        for tk in ty_keys {
            buckets.push_eq_unknown_sides(tk, entry);
        }
        return;
    }

    let lhs_cls = classify_subterm(b, lhs_id, scratch);
    let rhs_cls = matches!(lhs_cls, SubClass::Star | SubClass::LitAndStar | SubClass::ConstAndStar(_, _))
        .then(|| classify_subterm(b, rhs_id, scratch));

    for ty_key in ty_keys {
        let push_rhs_as_star_lhs = |buckets: &mut BucketStore| match rhs_cls.unwrap() {
            SubClass::Fallback => buckets.push_eq_unknown_sides(ty_key, entry),
            SubClass::Exact(rk) => buckets.push_eq_star_rhs(ty_key, rk, entry),
            SubClass::ArrowAndOther => {
                buckets.push_eq_star_rhs(ty_key, SubKey::Arrow, entry);
                buckets.push_eq_star_rhs(ty_key, SubKey::Other, entry);
            }
            SubClass::ConstAndLit(c, n) => {
                buckets.push_eq_star_rhs(ty_key, SubKey::Const(c, n), entry);
                buckets.push_eq_star_rhs(ty_key, SubKey::Lit, entry);
            }
            SubClass::LitAndStar => {
                buckets.push_eq_star_rhs(ty_key, SubKey::Lit, entry);
                buckets.push_eq_star_star(ty_key, entry);
            }
            SubClass::ConstAndStar(c, n) => {
                buckets.push_eq_star_rhs(ty_key, SubKey::Const(c, n), entry);
                buckets.push_eq_star_star(ty_key, entry);
            }
            SubClass::Star => buckets.push_eq_star_star(ty_key, entry),
        };

        match lhs_cls {
            SubClass::Fallback => buckets.push_eq_unknown_sides(ty_key, entry),
            SubClass::Exact(lk) => buckets.push_eq_ty_lhs(ty_key, lk, entry),
            SubClass::ArrowAndOther => {
                buckets.push_eq_ty_lhs(ty_key, SubKey::Arrow, entry);
                buckets.push_eq_ty_lhs(ty_key, SubKey::Other, entry);
            }
            SubClass::ConstAndLit(c, n) => {
                buckets.push_eq_ty_lhs(ty_key, SubKey::Const(c, n), entry);
                buckets.push_eq_ty_lhs(ty_key, SubKey::Lit, entry);
            }
            SubClass::LitAndStar => {
                buckets.push_eq_ty_lhs(ty_key, SubKey::Lit, entry);
                push_rhs_as_star_lhs(buckets);
            }
            SubClass::ConstAndStar(c, n) => {
                buckets.push_eq_ty_lhs(ty_key, SubKey::Const(c, n), entry);
                push_rhs_as_star_lhs(buckets);
            }
            SubClass::Star => push_rhs_as_star_lhs(buckets),
        }
    }
}

#[derive(PartialEq, Eq, Debug)]
enum AliasRoot {
    Key(RootKey),
    StopHere,
    /// Unfolds to argument `arg_idx` (0-indexed from the first argument of the call)
    /// applied to `extra` arguments.
    ArgApp { arg_idx: u32, extra: u32 },
}

/// A definition whose result head is independent of every argument.
/// Substitution cannot change a constant head or the outer Pi. A Pi can
/// become nondependent, so use the bucket visited for both Pi keys.
/// A non-eta lambda stops `reduceUntilBadKey` at the alias itself.
fn fixed_result(mut value: Expr, mut nargs: u32, get: impl Fn(Expr) -> E) -> Option<AliasRoot> {
    let mut peeled = 0u32;
    while let E::Lam(_, _, _, body) = get(value) {
        if nargs == 0 {
            // `Expr.etaExpandedStrict?` strips all leading lambdas then requires the innermost
            // body to end in `App(_, BVar(0))`.
            let mut inner = body;
            while let E::Lam(_, _, _, b2) = get(inner) {
                inner = b2;
            }
            let maybe_eta = matches!(get(inner), E::App(_, arg) if matches!(get(arg), E::BVar(0)));
            return (!maybe_eta).then_some(AliasRoot::StopHere);
        }
        nargs -= 1;
        peeled += 1;
        value = body;
    }
    let mut extra = nargs;
    while let E::App(f, _) = get(value) {
        extra = extra.checked_add(1)?;
        value = f;
    }
    match get(value) {
        E::Const(c, _) => Some(AliasRoot::Key(RootKey::Const(c, extra))),
        E::Pi(..) if extra == 0 => Some(AliasRoot::Key(RootKey::Other)),
        E::BVar(k) if k < peeled => Some(AliasRoot::ArgApp { arg_idx: peeled - 1 - k, extra }),
        _ => None,
    }
}

fn alias_result<B: StaticExpr>(b: &B, c: Name, nargs: u32) -> Option<AliasRoot> {
    let (st, env, info) = b.sources();
    if !matches!(info.red.get(&c), Some(Red::Reducible))
        || info.projections.contains_key(&c)
        || info.matchers.contains_key(&c)
        || info.aux_recursors.contains(&c)
        || b.wk().native_ops.contains(&c)
    {
        return None;
    }
    let i = env.unseen_index_of(c)?;
    if let Some((m, row)) = env.unmaterialized_source(i) {
        let sec = env.mapped_module(m).section();
        let body = Expr(sec.definition_node(row as usize)?);
        match fixed_result(body, nargs, |e| sec.expr_view(e.0))? {
            AliasRoot::Key(RootKey::Const(n, k)) => Some(AliasRoot::Key(RootKey::Const(sec.find_name(n.0, &st.names)?, k))),
            other => Some(other),
        }
    } else {
        let d = env.at(st, i);
        match d.kind {
            Kind::Def { value, partial: false, .. } if !d.unsafe_ => fixed_result(value, nargs, |e| st.ex.get(e)),
            _ => None,
        }
    }
}

/// Keep each possible stopping point of reduceUntilBadKey. Only follow
/// direct constant heads in safe definitions. Eq and Iff need their
/// argument keys too, so leave those and computed heads unclassified.
fn index_alias<B: StaticExpr>(
    b: &mut B,
    buckets: &mut BucketStore,
    e: BucketEntry,
    mut c: Name,
    mut nargs: u32,
    init_args: &[B::Id],
    scratch: &mut Vec<B::Id>,
) {
    let mut step = 0usize;
    loop {
        match alias_result(b, c, nargs) {
            Some(AliasRoot::StopHere) => {
                buckets.push_root(RootKey::Const(c, nargs), e);
                break;
            }
            Some(AliasRoot::Key(RootKey::Const(n, k))) if b.wk().eq != Some(n) && b.wk().iff != Some(n) => {
                buckets.push_root(RootKey::Const(c, nargs), e);
                if b.is_rigid_const(n) {
                    buckets.push_root(RootKey::Const(n, k), e);
                    break;
                }
                (c, nargs) = (n, k);
            }
            Some(AliasRoot::Key(RootKey::Other)) => {
                buckets.push_root(RootKey::Const(c, nargs), e);
                buckets.push_root(RootKey::Other, e);
                break;
            }
            Some(AliasRoot::ArgApp { arg_idx, extra })
                if step == 0 && (arg_idx as usize) < init_args.len() =>
            {
                let arg = init_args[init_args.len() - 1 - arg_idx as usize];
                let a_head = unwind_app(b, arg, scratch);
                let a_nargs = scratch.len() as u32;
                match b.head_kind(a_head) {
                    HeadKind::BVar(_) => {
                        buckets.push_root(RootKey::Const(c, nargs), e);
                        buckets.root_star.push(e);
                    }
                    HeadKind::Const(Some(n))
                        if b.is_rigid_const(n)
                            && b.wk().eq != Some(n)
                            && b.wk().iff != Some(n) =>
                    {
                        if let Some(total) = a_nargs.checked_add(extra) {
                            buckets.push_root(RootKey::Const(c, nargs), e);
                            buckets.push_root(RootKey::Const(n, total), e);
                        } else {
                            buckets.root_fallback.push(e);
                        }
                    }
                    HeadKind::Lit if a_nargs == 0 && extra == 0 => {
                        buckets.push_root(RootKey::Const(c, nargs), e);
                        buckets.push_root(RootKey::Lit, e);
                    }
                    HeadKind::Sort | HeadKind::Pi if a_nargs == 0 && extra == 0 => {
                        buckets.push_root(RootKey::Const(c, nargs), e);
                        buckets.push_root(RootKey::Other, e);
                    }
                    HeadKind::Fallback => {
                        if let Some(s_arg) = b.proj_struct(a_head)
                            && is_stuck_non_ctor(b, s_arg, 0)
                        {
                            buckets.push_root(RootKey::Const(c, nargs), e);
                            buckets.push_root(RootKey::Proj, e);
                        } else {
                            buckets.root_fallback.push(e);
                        }
                    }
                    _ => {
                        buckets.root_fallback.push(e);
                    }
                }
                break;
            }
            _ => {
                buckets.root_fallback.push(e);
                break;
            }
        }
        step += 1;
        if step >= 16 {
            buckets.root_fallback.push(e);
            break;
        }
    }
}

/// True when `id` cannot reduce to a structure constructor even at `TransparencyMode.instances`
/// (used by `unfoldDefault` when `backward.whnf.reducibleClassField` unfolds a `@[reducible]` class
/// field), so projecting from `id` stays stuck at `Proj`.
fn is_stuck_at_instances<B: StaticExpr>(b: &mut B, id: B::Id, depth: u8) -> bool {
    if depth >= 6 {
        return false;
    }
    let mut local_scratch: Vec<B::Id> = Vec::new();
    let head = unwind_app(b, id, &mut local_scratch);
    let nargs = local_scratch.len() as u32;
    match b.head_kind(head) {
        HeadKind::BVar(_) => true,
        HeadKind::Const(Some(sc)) => {
            if b.is_rigid_non_ctor_at_instances(sc) {
                return true;
            }
            if let Some(np) = b.any_proj_nparams(sc)
                && nargs > np
            {
                let inner = local_scratch[(nargs - 1 - np) as usize];
                return is_stuck_at_instances(b, inner, depth + 1);
            }
            false
        }
        HeadKind::Fallback => {
            if let Some(inner) = b.proj_struct(head) {
                return is_stuck_at_instances(b, inner, depth + 1);
            }
            false
        }
        _ => false,
    }
}

/// True when `id` cannot reduce to a structure constructor under reducible transparency, so a
/// non-class projection applied to `id` stays stuck at `RootKey::Proj`.
fn is_stuck_non_ctor<B: StaticExpr>(b: &mut B, id: B::Id, depth: u8) -> bool {
    if depth >= 6 {
        return false;
    }
    let mut local_scratch: Vec<B::Id> = Vec::new();
    let head = unwind_app(b, id, &mut local_scratch);
    let nargs = local_scratch.len() as u32;
    match b.head_kind(head) {
        HeadKind::BVar(_) => true,
        HeadKind::Const(Some(sc)) => {
            if b.is_rigid_non_ctor_const(sc) {
                return true;
            }
            if let Some(np) = b.non_class_proj_nparams(sc) && nargs > np {
                let inner = local_scratch[(nargs - 1 - np) as usize];
                return is_stuck_non_ctor(b, inner, depth + 1);
            }
            if let Some(np) = b.class_proj_nparams(sc) && nargs > np {
                let inner = local_scratch[(nargs - 1 - np) as usize];
                return is_stuck_at_instances(b, inner, depth + 1);
            }
            false
        }
        HeadKind::Fallback => {
            if let Some(inner) = b.proj_struct(head) {
                return is_stuck_non_ctor(b, inner, depth + 1);
            }
            false
        }
        _ => false,
    }
}

/// Head of an `@[reducible]` definition's body after consuming `nargs` lambdas and any outer
/// `forall` / `let` binders that `forallTelescopeReducing` peels (`Rewrites.addImport`).
fn fixed_rewrites_result(mut value: Expr, mut nargs: u32, get: impl Fn(Expr) -> E) -> Option<RootKey> {
    loop {
        match get(value) {
            E::MData(_, inner) => value = inner,
            E::Lam(_, _, _, body) => {
                nargs = nargs.checked_sub(1)?;
                value = body;
            }
            E::Pi(_, _, _, body) | E::Let(_, _, _, body, _) if nargs == 0 => {
                value = body;
            }
            _ => break,
        }
    }
    loop {
        match get(value) {
            E::MData(_, inner) => value = inner,
            E::App(f, _) => {
                nargs = nargs.checked_add(1)?;
                value = f;
            }
            _ => break,
        }
    }
    match get(value) {
        E::Const(c, _) => Some(RootKey::Const(c, nargs)),
        E::Sort(_) => Some(RootKey::Other),
        E::Nat(_) | E::BigNat(_) | E::Str(_) => Some(RootKey::Lit),
        _ => None,
    }
}

fn rewrites_alias_result<B: StaticExpr>(b: &B, c: Name, nargs: u32) -> Option<RootKey> {
    let (st, env, info) = b.sources();
    if !matches!(info.red.get(&c), Some(Red::Reducible))
        || info.projections.contains_key(&c)
        || info.matchers.contains_key(&c)
        || info.aux_recursors.contains(&c)
        || b.wk().native_ops.contains(&c)
    {
        return None;
    }
    let i = env.unseen_index_of(c)?;
    if let Some((m, row)) = env.unmaterialized_source(i) {
        let sec = env.mapped_module(m).section();
        let body = Expr(sec.definition_node(row as usize)?);
        match fixed_rewrites_result(body, nargs, |e| sec.expr_view(e.0))? {
            RootKey::Const(n, k) => Some(RootKey::Const(sec.find_name(n.0, &st.names)?, k)),
            k => Some(k),
        }
    } else {
        let d = env.at(st, i);
        match d.kind {
            Kind::Def { value, partial: false, .. } if !d.unsafe_ => {
                fixed_rewrites_result(value, nargs, |e| st.ex.get(e))
            }
            _ => None,
        }
    }
}

/// True when a non-rigid outer head reduces along safe reducible aliases (peeling `Lam`/`Pi`/`Let`
/// as `forallTelescopeReducing` does) directly to a rigid non-`Eq`, non-`Iff` head (`False`,
/// `LE.le`, `Sort`, literal, etc.), so `Rewrites.addImport` can never match `Eq` or `Iff`.
fn alias_chain_skips_rewrites<B: StaticExpr>(b: &mut B, mut c: Name, mut nargs: u32) -> bool {
    for _ in 0..16 {
        match rewrites_alias_result(b, c, nargs) {
            Some(RootKey::Const(n, k)) if b.wk().eq != Some(n) && b.wk().iff != Some(n) => {
                if b.is_rigid_const(n) {
                    return true;
                }
                (c, nargs) = (n, k);
            }
            Some(RootKey::Other | RootKey::Lit) => return true,
            _ => return false,
        }
    }
    false
}

/// Cases where withNewLocalInstancesImp can classify a binder without
/// reducing its type. Opening the telescope replaces bound variables by
/// local declarations, which cannot reduce. A rigid constant cannot
/// unfold at reducible transparency, but must be visible to the search.
fn quick_domain<B: StaticExpr>(b: &mut B, mut dom: B::Id) -> bool {
    while let Some((_, body)) = b.peel_pi(dom) { dom = body; }
    while let Some((f, _)) = b.peel_app(dom) { dom = f; }
    match b.head_kind(dom) {
        HeadKind::Sort | HeadKind::BVar(_) | HeadKind::Lit => true,
        HeadKind::Const(Some(c)) => b.is_rigid_const(c),
        _ => false,
    }
}

fn classify_root<B: StaticExpr>(
    b: &mut B,
    buckets: &mut BucketStore,
    entry: BucketEntry,
    id: B::Id,
    pi_doms: &[B::Id],
    allow_iff_sub: bool,
    scratch: &mut Vec<B::Id>,
) {
    let head = unwind_app(b, id, scratch);
    let nargs = scratch.len() as u32;
    match b.head_kind(head) {
        HeadKind::BVar(_) => {
            buckets.root_star.push(entry);
            // A whole declaration headed by a telescope variable has a
            // single terminal .star. Iff directions still need the other
            // entries, and a reducing domain can report an import error.
            if allow_iff_sub && !entry.is_olean() && pi_doms.iter().all(|&d| quick_domain(b, d)) {
                buckets.terminal_stars.insert(entry);
            }
        }
        HeadKind::Lit => buckets.push_root(RootKey::Lit, entry),
        HeadKind::Sort => buckets.push_root(RootKey::Other, entry),
        HeadKind::Lam if nargs == 0 => buckets.push_root(RootKey::Other, entry),
        HeadKind::Pi if nargs == 0 => {
            if let Some((_, body)) = b.peel_pi(head) {
                match b.classify_pi_body(body) {
                    PiBody::NonDep => buckets.push_root(RootKey::Arrow, entry),
                    PiBody::DepNoLam => buckets.push_root(RootKey::Other, entry),
                    PiBody::DepMaybeBeta => {
                        buckets.push_root(RootKey::Arrow, entry);
                        buckets.push_root(RootKey::Other, entry);
                    }
                }
            } else {
                buckets.root_fallback.push(entry);
            }
        }
        HeadKind::Const(Some(c)) => {
            if !b.is_rigid_const(c) {
                if let Some(nparams) = b.non_class_proj_nparams(c) {
                    if nargs > nparams {
                        let struct_arg = scratch[(nargs - 1 - nparams) as usize];
                        if is_stuck_non_ctor(b, struct_arg, 0) {
                            buckets.push_root(RootKey::Proj, entry);
                            return;
                        }
                    }
                    buckets.root_fallback.push(entry);
                    return;
                }
                if let Some(nparams) = b.class_proj_nparams(c) {
                    if nargs > nparams {
                        let struct_arg = scratch[(nargs - 1 - nparams) as usize];
                        if is_stuck_at_instances(b, struct_arg, 0) {
                            buckets.push_root(RootKey::Proj, entry);
                            return;
                        }
                    }
                    buckets.root_fallback.push(entry);
                    return;
                }
                let init_args: smallvec::SmallVec<[B::Id; 8]> = scratch.iter().copied().collect();
                index_alias(b, buckets, entry, c, nargs, &init_args, scratch);
                return;
            }
            let is_eq = b.wk().eq == Some(c) && nargs == 3;
            if is_eq {
                let rhs_id = scratch[0];
                let lhs_id = scratch[1];
                let ty_id = scratch[2];
                classify_eq(b, buckets, entry, ty_id, lhs_id, rhs_id, pi_doms, scratch);
                return;
            }
            buckets.push_root(RootKey::Const(c, nargs), entry);
            let is_iff = allow_iff_sub && b.wk().iff == Some(c) && nargs == 2;
            if is_iff {
                let q = scratch[0];
                let p = scratch[1];
                classify_root(b, buckets, entry, p, pi_doms, false, scratch);
                classify_root(b, buckets, entry, q, pi_doms, false, scratch);
            }
        }
        HeadKind::Fallback => {
            if let Some(s_arg) = b.proj_struct(head) {
                if is_stuck_non_ctor(b, s_arg, 0) {
                    buckets.push_root(RootKey::Proj, entry);
                    return;
                }
            }
            buckets.root_fallback.push(entry);
        }
        _ => buckets.root_fallback.push(entry),
    }
}

fn classify_constant_type<B: StaticExpr>(
    b: &mut B,
    buckets: &mut BucketStore,
    entry: BucketEntry,
    mut ty: B::Id,
    pi_doms: &mut Vec<B::Id>,
    scratch: &mut Vec<B::Id>,
) {
    pi_doms.clear();
    while let Some((dom, body)) = b.peel_pi(ty) {
        pi_doms.push(dom);
        ty = body;
    }
    classify_root(b, buckets, entry, ty, pi_doms, true, scratch);
}

/// Stage 1 classifier for `Lean.Meta.Rewrites.addImport` (`Rewrites.lean:58-66`):
/// only constants whose reduced body is `Eq _ lhs rhs` or `Iff lhs rhs` produce entries
/// (indexing `lhs` for forward and `rhs` for backward). Non-`Eq`/`Iff` rigid heads,
/// telescope variables, sorts, and literals cannot reduce to `Eq`/`Iff` under `withReducible`.
/// Sides headed by a bound variable land in `root_star` and are never materialized for `Rewrites`,
/// because `Rewrites.droppedKeys` removes `[.star]`.
fn classify_rewrites_constant_type<B: StaticExpr>(
    b: &mut B,
    buckets: &mut BucketStore,
    entry: BucketEntry,
    mut ty: B::Id,
    pi_doms: &mut Vec<B::Id>,
    scratch: &mut Vec<B::Id>,
    sub_scratch: &mut Vec<B::Id>,
) {
    pi_doms.clear();
    while let Some((dom, body)) = b.peel_pi(ty) {
        pi_doms.push(dom);
        ty = body;
    }
    let head = unwind_app(b, ty, scratch);
    let nargs = scratch.len() as u32;
    match b.head_kind(head) {
        HeadKind::Const(Some(c)) => {
            if (b.wk().eq == Some(c) && nargs == 3) || (b.wk().iff == Some(c) && nargs == 2) {
                let rhs_id = scratch[0];
                let lhs_id = scratch[1];
                classify_root(b, buckets, entry, lhs_id, pi_doms, false, sub_scratch);
                classify_root(b, buckets, entry, rhs_id, pi_doms, false, sub_scratch);
            } else if b.is_rigid_const(c) {
                // Rigid non-Eq/non-Iff constant cannot unfold under withReducible.
            } else if let Some(nparams) = b.non_class_proj_nparams(c)
                && nargs > nparams
                && is_stuck_non_ctor(b, scratch[(nargs - 1 - nparams) as usize], 0)
            {
                // Stuck non-class projection reduces to `.proj`, never `Eq` or `Iff`.
            } else if let Some(nparams) = b.class_proj_nparams(c)
                && nargs > nparams
                && is_stuck_at_instances(b, scratch[(nargs - 1 - nparams) as usize], 0)
            {
                // Stuck class projection reduces to `.proj`, never `Eq` or `Iff`.
            } else if !alias_chain_skips_rewrites(b, c, nargs) {
                buckets.root_fallback.push(entry);
            }
        }
        HeadKind::BVar(_) | HeadKind::Sort | HeadKind::Lit => {}
        _ => buckets.root_fallback.push(entry),
    }
}

fn classify_for_kind<B: StaticExpr>(
    kind: SearchKind,
    b: &mut B,
    buckets: &mut BucketStore,
    entry: BucketEntry,
    ty: B::Id,
    pi_doms: &mut Vec<B::Id>,
    scratch: &mut Vec<B::Id>,
    sub_scratch: &mut Vec<B::Id>,
) {
    match kind {
        SearchKind::LibrarySearch => classify_constant_type(b, buckets, entry, ty, pi_doms, scratch),
        SearchKind::Rewrites => classify_rewrites_constant_type(b, buckets, entry, ty, pi_doms, scratch, sub_scratch),
    }
}

// ---------------------------------------------------------------------------
// Stage 1 builder: scans `env.header.moduleData` once per imported header
// ---------------------------------------------------------------------------

fn ensure_stage1<C: Core>(
    rt: &mut Rt<H<C>>,
    kind: SearchKind,
    header: Ref<'_, lean::EnvironmentHeader>,
) -> R<()> {
    let module_data = header.module_data();
    let n_mods = module_data.len();
    let cached = match kind {
        SearchKind::LibrarySearch => rt.host.exts.library_search.as_ref().map(|c| &c.index),
        SearchKind::Rewrites => rt.host.exts.rewrites.as_ref().map(|c| &c.0),
    };
    if let Some(index) = cached
        && index.header.borrow().same(header)
        && index.module_data_len == n_mods
    {
        return Ok(());
    }

    let is_module_env = header.is_module();
    let eff_modules = header.modules();
    let mut index = SearchIndex::empty(header.to_owned(), n_mods);

    // A module imported for its IR alone (`hasData` false) has the `.ir` part as its `ModuleData`, which has no
    // constants: Lean's scan finds none in it.
    let mut mod_infos: Vec<Option<(Option<(Name, bool)>, bool)>> = Vec::with_capacity(n_mods);
    for mod_idx in 0..n_mods {
        let eff = eff_modules.get(mod_idx).expect("an effective import per module");
        if !eff.has_data() {
            mod_infos.push(None);
            continue;
        }
        let mdata = module_data.get(mod_idx).expect("module_data index");
        let k_info = super::env::module_data_info(rt, mdata);
        mod_infos.push(Some((k_info, eff.to_import().import_all())));
    }

    let wk = WellKnown::lookup(&rt.host.elab_ref().m.st_ref().names);
    let mut caches = Stage1Caches::default();
    let mut sec_pi_doms: Vec<u32> = Vec::new();
    let mut sec_scratch: Vec<u32> = Vec::new();
    let mut sec_sub_scratch: Vec<u32> = Vec::new();
    let mut store_pi_doms: Vec<Expr> = Vec::new();
    let mut store_scratch: Vec<Expr> = Vec::new();
    let mut store_sub_scratch: Vec<Expr> = Vec::new();
    let mut lean_name_cache: FxHashMap<usize, Option<Name>> = FxHashMap::default();

    for (mod_idx, info) in mod_infos.into_iter().enumerate() {
        let mod_idx_u32 = mod_idx as u32;
        let Some((k_info, import_all)) = info else {
            index.mod_meta.push(ModOrderMeta::Olean);
            continue;
        };
        if let Some((module, private)) = k_info {
            index.mod_meta.push(if private {
                ModOrderMeta::Private { module, ranks: None }
            } else {
                ModOrderMeta::Public
            });
            let meta = &rt.host.elab_ref().m;
            let forms = meta.module_part_forms(module, private);
            let st = meta.st_ref();
            let env = meta.env();
            let info = meta.info();
            let mut cur_mapped: Option<(u32, FxHashMap<u32, Option<Name>>)> = None;
            for (env_idx, is_axiom) in forms {
                let name = env.name_at(env_idx);
                let blacklisted = match kind {
                    SearchKind::LibrarySearch => {
                        is_blacklisted_native(&st.names, &wk, name, is_module_env, import_all)
                    }
                    SearchKind::Rewrites => is_rewrites_blacklisted_native(&st.names, name),
                };
                if blacklisted
                    || info.aux_recursors.contains(&name)
                    || info.no_confusion.contains(&name)
                    || info.matchers.contains_key(&name)
                {
                    continue;
                }
                let entry = BucketEntry::env(mod_idx_u32, env_idx, is_axiom);
                match env.unmaterialized_source(env_idx) {
                    Some((mapped_mod, row)) => {
                        let sec = env.mapped_module(mapped_mod).section();
                        let (ty_node, flags) = sec.const_type_and_flags(row as usize);
                        if (flags & (1 << 8)) != 0 || (!is_axiom && (flags & 0xff) == 7) {
                            continue;
                        }
                        if cur_mapped.as_ref().is_none_or(|(m, _)| *m != mapped_mod) {
                            cur_mapped = Some((mapped_mod, FxHashMap::default()));
                        }
                        let name_cache = &mut cur_mapped.as_mut().unwrap().1;
                        let mut backend = SectionExpr {
                            sec,
                            st,
                            env,
                            info,
                            wk: &wk,
                            caches: &mut caches,
                            name_cache,
                        };
                        classify_for_kind(
                            kind,
                            &mut backend,
                            &mut index.buckets,
                            entry,
                            ty_node,
                            &mut sec_pi_doms,
                            &mut sec_scratch,
                            &mut sec_sub_scratch,
                        );
                    }
                    None => {
                        let c = env.at(st, env_idx);
                        if c.unsafe_ || (!is_axiom && matches!(c.kind, Kind::Rec { .. })) {
                            continue;
                        }
                        let mut backend = StoreExpr {
                            st,
                            env,
                            info,
                            wk: &wk,
                            caches: &mut caches,
                        };
                        classify_for_kind(
                            kind,
                            &mut backend,
                            &mut index.buckets,
                            entry,
                            c.ty,
                            &mut store_pi_doms,
                            &mut store_scratch,
                            &mut store_sub_scratch,
                        );
                    }
                }
            }
        } else {
            index.mod_meta.push(ModOrderMeta::Olean);
            let mdata = module_data.get(mod_idx).expect("module_data index");
            let consts = mdata.constants();
            let mut lean_pi_doms: Vec<Ref<'_, lean::Expr>> = Vec::new();
            let mut lean_scratch: Vec<Ref<'_, lean::Expr>> = Vec::new();
            let mut lean_sub_scratch: Vec<Ref<'_, lean::Expr>> = Vec::new();
            for pos in 0..consts.len() {
                let cinfo = consts.get(pos).expect("mdata.constants index");
                let (cval, is_unsafe, is_rec) = match cinfo.view() {
                    ConstantInfoView::AxiomInfo(v) => (v.val().to_constant_val(), v.val().is_unsafe(), false),
                    ConstantInfoView::DefnInfo(v) => {
                        (v.val().to_constant_val(), v.val().safety() == 0, false)
                    }
                    ConstantInfoView::ThmInfo(v) => (v.val().to_constant_val(), false, false),
                    ConstantInfoView::OpaqueInfo(v) => (v.val().to_constant_val(), v.val().is_unsafe(), false),
                    ConstantInfoView::QuotInfo(v) => (v.val().to_constant_val(), false, false),
                    ConstantInfoView::InductInfo(v) => (v.val().to_constant_val(), v.val().is_unsafe(), false),
                    ConstantInfoView::CtorInfo(v) => (v.val().to_constant_val(), v.val().is_unsafe(), false),
                    ConstantInfoView::RecInfo(v) => (v.val().to_constant_val(), v.val().is_unsafe(), true),
                };
                if is_unsafe || is_rec {
                    continue;
                }
                let cname = cval.name();
                let blacklisted = match kind {
                    SearchKind::LibrarySearch => is_blacklisted_lean(cname, is_module_env, import_all),
                    SearchKind::Rewrites => is_rewrites_blacklisted_lean(cname),
                };
                if blacklisted {
                    continue;
                }
                let entry = BucketEntry::olean(mod_idx_u32, pos);
                let mut backend = OleanExpr {
                    rt,
                    wk: &wk,
                    caches: &mut caches,
                    name_cache: &mut lean_name_cache,
                    _marker: std::marker::PhantomData,
                };
                classify_for_kind(
                    kind,
                    &mut backend,
                    &mut index.buckets,
                    entry,
                    cval.type_(),
                    &mut lean_pi_doms,
                    &mut lean_scratch,
                    &mut lean_sub_scratch,
                );
            }
        }
    }

    match kind {
        SearchKind::LibrarySearch => {
            rt.host.exts.library_search = Some(LibrarySearchCache { index, stars: Stars::default() });
        }
        SearchKind::Rewrites => {
            rt.host.exts.rewrites = Some(RewritesCache(index));
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Stage 2: bucket selection, exact sorting, Lean materialization & matching
// ---------------------------------------------------------------------------

fn matching_ty_keys(q: QuerySubKey) -> [Option<TyKey>; 3] {
    match q {
        QuerySubKey::Const(c, n) => [Some(TyKey::Star), Some(TyKey::Const(c, n)), None],
        QuerySubKey::Arrow => [Some(TyKey::Star), Some(TyKey::Arrow), Some(TyKey::Other)],
        QuerySubKey::Other => [Some(TyKey::Star), Some(TyKey::Other), None],
        QuerySubKey::Proj => [Some(TyKey::Star), Some(TyKey::Proj), None],
        _ => [Some(TyKey::Star), None, None],
    }
}

fn matching_sub_keys(q: QuerySubKey) -> [Option<SubKey>; 2] {
    match q {
        QuerySubKey::Const(c, n) => [Some(SubKey::Const(c, n)), None],
        QuerySubKey::Lit => [Some(SubKey::Lit), None],
        QuerySubKey::Arrow => [Some(SubKey::Arrow), Some(SubKey::Other)],
        QuerySubKey::Other => [Some(SubKey::Other), None],
        QuerySubKey::Proj => [Some(SubKey::Proj), None],
        _ => [None, None],
    }
}

fn collect_entries_for_query(buckets: &BucketStore, qk: QueryKey) -> Vec<BucketEntry> {
    let mut out = Vec::new();
    let mut extend_opt = |v: Option<&Vec<BucketEntry>>| {
        if let Some(slice) = v {
            out.extend_from_slice(slice);
        }
    };
    match qk {
        QueryKey::Const(Some(c), n) => {
            extend_opt(buckets.root_buckets.get(&RootKey::Const(c, n)));
            out.extend_from_slice(&buckets.root_fallback);
        }
        QueryKey::ConstSub { c, nargs, ty, v0, v1 } => {
            if let Some(Some(sub)) = buckets.const_sub.get(&(c, nargs))
                && !(sub.plan.val_pos[0].is_some() && v0 == QuerySubKey::Star)
                && !(sub.plan.val_pos[1].is_some() && v1 == QuerySubKey::Star)
            {
                let ty_keys = matching_ty_keys(ty);
                let v0_keys = matching_sub_keys(v0);
                let v1_keys = matching_sub_keys(v1);
                for tk in ty_keys.into_iter().flatten() {
                    for k0 in v0_keys.into_iter().flatten() {
                        for k1 in v1_keys.into_iter().flatten() {
                            extend_opt(sub.by_ty_v0_v1.get(&(tk, k0, k1)));
                        }
                        extend_opt(sub.by_ty_v0_star.get(&(tk, k0)));
                    }
                    for k1 in v1_keys.into_iter().flatten() {
                        extend_opt(sub.by_ty_star_v1.get(&(tk, k1)));
                    }
                    extend_opt(sub.by_ty_star_star.get(&tk));
                }
                out.extend_from_slice(&sub.fallback);
            } else {
                extend_opt(buckets.root_buckets.get(&RootKey::Const(c, nargs)));
            }
            out.extend_from_slice(&buckets.root_fallback);
        }
        QueryKey::Const(None, _) => {
            out.extend_from_slice(&buckets.root_fallback);
        }
        QueryKey::Arrow => {
            extend_opt(buckets.root_buckets.get(&RootKey::Arrow));
            extend_opt(buckets.root_buckets.get(&RootKey::Other));
            out.extend_from_slice(&buckets.root_fallback);
        }
        QueryKey::Other => {
            extend_opt(buckets.root_buckets.get(&RootKey::Other));
            out.extend_from_slice(&buckets.root_fallback);
        }
        QueryKey::Lit => {
            extend_opt(buckets.root_buckets.get(&RootKey::Lit));
            out.extend_from_slice(&buckets.root_fallback);
        }
        QueryKey::Proj => {
            extend_opt(buckets.root_buckets.get(&RootKey::Proj));
            out.extend_from_slice(&buckets.root_fallback);
        }
        QueryKey::Fvar => {
            out.extend_from_slice(&buckets.root_fallback);
        }
        QueryKey::Star => {}
        QueryKey::Eq { ty, lhs, rhs } => {
            let ty_keys = matching_ty_keys(ty);
            let lhs_keys = matching_sub_keys(lhs);
            let rhs_keys = matching_sub_keys(rhs);
            for tk in ty_keys.into_iter().flatten() {
                for lk in lhs_keys.into_iter().flatten() {
                    if rhs != QuerySubKey::Star
                        && let Some(sub) = buckets.eq_rhs_sub.get(&(tk, lk))
                    {
                        for rk in rhs_keys.into_iter().flatten() {
                            extend_opt(sub.by_rhs.get(&rk));
                        }
                        extend_opt(Some(&sub.rhs_star));
                    } else {
                        extend_opt(buckets.eq_ty_lhs.get(&(tk, lk)));
                    }
                }
                for rk in rhs_keys.into_iter().flatten() {
                    extend_opt(buckets.eq_star_rhs.get(&(tk, rk)));
                }
                if tk != TyKey::Star {
                    extend_opt(buckets.eq_star_star_ty.get(&tk));
                }
            }
            out.extend_from_slice(&buckets.eq_fallback);
            out.extend_from_slice(&buckets.root_fallback);
        }
    }
    out
}

fn collect_entries_for_star_lemmas(buckets: &BucketStore) -> Vec<BucketEntry> {
    let mut out = Vec::with_capacity(
        buckets.root_star.len()
            + buckets.eq_star_star_star.len()
            + buckets.eq_fallback.len()
            + buckets.root_fallback.len(),
    );
    out.extend_from_slice(&buckets.root_star);
    out.extend_from_slice(&buckets.eq_star_star_star);
    out.extend_from_slice(&buckets.eq_fallback);
    out.extend_from_slice(&buckets.root_fallback);
    out
}

/// Whole-root-bucket superset for `LEAP_VERIFY_LS_INDEX`: when a query narrows inside `Eq` or
/// `ConstSub`, returns every entry in that root bucket (plus fallbacks) so verification can check
/// that sub-bucket selection loses no match and changes no order or score.
fn collect_whole_root_bucket_entries(buckets: &BucketStore, qk: QueryKey) -> Option<Vec<BucketEntry>> {
    match qk {
        QueryKey::Eq { .. } => {
            let mut out = Vec::new();
            for v in buckets.eq_ty_lhs.values() {
                out.extend_from_slice(v);
            }
            for v in buckets.eq_star_rhs.values() {
                out.extend_from_slice(v);
            }
            for v in buckets.eq_star_star_ty.values() {
                out.extend_from_slice(v);
            }
            out.extend_from_slice(&buckets.eq_star_star_star);
            out.extend_from_slice(&buckets.eq_fallback);
            out.extend_from_slice(&buckets.root_fallback);
            Some(out)
        }
        QueryKey::ConstSub { c, nargs, .. } => {
            let mut out = Vec::new();
            if let Some(slice) = buckets.root_buckets.get(&RootKey::Const(c, nargs)) {
                out.extend_from_slice(slice);
            }
            out.extend_from_slice(&buckets.root_fallback);
            Some(out)
        }
        _ => None,
    }
}

fn mod_meta_ref<C: Core>(rt: &Rt<H<C>>, kind: SearchKind) -> &[ModOrderMeta] {
    &index_ref(rt, kind).mod_meta
}

fn mod_meta_mut<C: Core>(rt: &mut Rt<H<C>>, kind: SearchKind) -> &mut [ModOrderMeta] {
    &mut index_mut(rt, kind).mod_meta
}

fn sort_entries<C: Core, T>(
    rt: &mut Rt<H<C>>,
    kind: SearchKind,
    entries: &mut [T],
    key: impl Fn(&T) -> BucketEntry,
) {
    if entries.len() <= 1 {
        return;
    }

    entries.sort_by_key(|v| key(v).id());
    let mut i = 0usize;
    while i < entries.len() {
        let mod_idx = key(&entries[i]).mod_idx;
        let mut j = i + 1;
        while j < entries.len() && key(&entries[j]).mod_idx == mod_idx {
            j += 1;
        }
        if j - i >= 2 {
            let mode = match &mod_meta_ref(rt, kind)[mod_idx as usize] {
                ModOrderMeta::Olean => 0u8,
                ModOrderMeta::Public => 1u8,
                ModOrderMeta::Private { ranks: Some(_), .. } => 2u8,
                ModOrderMeta::Private { module, ranks: None } => {
                    let module = *module;
                    let meta = &rt.host.elab_ref().m;
                    let mod_consts = meta.module_part_constant_names(module, true);
                    let ranks = compute_phm_ranks(&meta.st_ref().names, &mod_consts);
                    if let ModOrderMeta::Private { ranks: slot, .. } = &mut mod_meta_mut(rt, kind)[mod_idx as usize] {
                        *slot = Some(ranks);
                    }
                    2u8
                }
            };
            match mode {
                0 => {}
                1 => {
                    let meta = &rt.host.elab_ref().m;
                    let names = &meta.st_ref().names;
                    let env = meta.env();
                    entries[i..j].sort_by(|a, b| {
                        name_quick_cmp_native(names, env.name_at(key(a).idx()), env.name_at(key(b).idx()))
                    });
                }
                _ => {
                    let ModOrderMeta::Private { ranks: Some(ranks), .. } = &mod_meta_ref(rt, kind)[mod_idx as usize] else {
                        unreachable!()
                    };
                    let env = rt.host.elab_ref().m.env();
                    entries[i..j].sort_by_key(|e| {
                        ranks.get(&env.name_at(key(e).idx())).copied().unwrap_or(u32::MAX)
                    });
                }
            }
        }
        i = j;
    }
}

fn add_import_closure<C: Core>(rt: &mut Rt<H<C>>, name: &str) -> R<Obj<Any>> {
    let fid = rt
        .find_str(name)
        .ok_or_else(|| Trap(format!("missing {name}")))?;
    super::closure(rt, fid)
}

fn key_to_query_subkey<C: Core>(rt: &Rt<H<C>>, k: Ref<'_, lean::LazyDiscrKey>) -> QuerySubKey {
    let names = &rt.host.elab_ref().m.st_ref().names;
    match k.view() {
        LazyDiscrKeyView::Const(c) => {
            let Some(nargs) = c.field1().to_machine::<u32>() else {
                return QuerySubKey::Unknown;
            };
            match find_lean_name(names, c.field0()) {
                Some(n) => QuerySubKey::Const(n, nargs),
                None => QuerySubKey::Unknown,
            }
        }
        LazyDiscrKeyView::Lit(_) => QuerySubKey::Lit,
        LazyDiscrKeyView::Arrow => QuerySubKey::Arrow,
        LazyDiscrKeyView::Other => QuerySubKey::Other,
        LazyDiscrKeyView::Proj(_) => QuerySubKey::Proj,
        LazyDiscrKeyView::Fvar(_) => QuerySubKey::Fvar,
        LazyDiscrKeyView::Star => QuerySubKey::Star,
    }
}

fn mctx_with_reducible<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<'_, lean::MetaContext>,
) -> R<Obj<lean::MetaContext>> {
    if mctx.keyed_config().config().transparency() == 2 {
        return Ok(mctx.to_owned());
    }
    let kc = calls::config_set_transparency(rt, 2, mctx.keyed_config().to_owned())?;
    let mut m = mctx.to_owned().into_mut();
    m.set_keyed_config(kc);
    Ok(m.into_obj())
}

fn begin_search<C: Core>(
    rt: &mut Rt<H<C>>,
    kind: SearchKind,
    env: Ref<'_>,
    cctx: Ref<'_, lean::CoreContext>,
    cstate: Ref<'_, StRef<lean::CoreState>>,
) -> R<()> {
    // findImportMatches splits the outer generator even on a warm match.
    let child = split_generator(rt, cstate)?;
    if index_ref(rt, kind).matches.tree.is_some() {
        return Ok(());
    }
    let ctx = calls::lazy_discr_create_tree_ctx(rt, cctx.to_owned())?;
    let context = ImportContext {
        env: super::env::FrozenEnvironment::capture(rt, env)?,
        ctx: super::env::retain_value(rt, ctx.borrow())?,
        ngen: super::env::retain_value(rt, child.borrow())?,
    };
    index_mut(rt, kind).context = Some(context);
    Ok(())
}

type Pieces = Array<Prod<Nat, lean::LazyPreDiscrTree<Any>>>;
type ImportBatch = (Obj<Pieces>, Obj<Array<lean::LazyImportFailure>>);

type ImportTree = lean::LazyDiscrTree<Prod<Nat, Any>>;

fn populate<C: Core>(
    rt: &mut Rt<H<C>>,
    kind: SearchKind,
    entries: &[BucketEntry],
    header: Ref<'_, lean::EnvironmentHeader>,
    act: Obj<Any>,
    base: Option<Obj<ImportTree>>,
) -> R<(Obj<ImportTree>, Obj<Array<lean::LazyImportFailure>>)> {
    let (env, ctx, ngen) = {
        let context = index_ref(rt, kind).context.as_ref().expect("first search");
        (context.env.clone(), context.ctx.clone(), context.ngen.clone())
    };
    let pair = calls::ngen_mk_child(rt, ngen)?;
    index_mut(rt, kind).context.as_mut().expect("first search").ngen = pair.borrow().snd().to_owned();
    let child = pair.borrow().fst().to_owned();
    env.with(rt, |rt, env| {
        let (extra, failures) = populate_batch(rt, kind, entries, header, env, act, child, ctx)?;
        let prev = base.as_ref().map_or_else(|| Ref::scalar(0), |b| b.borrow().erase());
        let base_opt = base.as_ref().map_or_else(Obj::none, |b| Obj::some(b.clone()));
        let tree = calls::extend_library_tree(rt, Erased, base_opt, extra.borrow())?;
        // Imported pending entries can hold local variables opened by
        // forallTelescope. Own them before leaving the import's context.
        let tree = super::env::retain_updated_value(rt, tree.borrow(), prev)?;
        let failures = super::env::retain_value(rt, failures.borrow())?;
        Ok((tree, failures))
    })
}

/// Lean's import tasks populate the index from ModuleData.constants. Only that construction
/// belongs to the import. The caller selects the entries, splits the name generator, extracts
/// the dropped keys and performs the match against its goal.
#[allow(clippy::too_many_arguments)]
fn populate_batch<C: Core>(
    rt: &mut Rt<H<C>>,
    kind: SearchKind,
    entries: &[BucketEntry],
    header: Ref<'_, lean::EnvironmentHeader>,
    env: Obj<Any>,
    act: Obj<Any>,
    child_ngen: Obj<lean::NameGenerator>,
    tree_cctx: Obj<lean::CoreContext>,
) -> R<ImportBatch> {
    let errors_ref: Obj<lean::LazyImportData> = rt.new_ref(Obj::<Array<lean::LazyImportFailure>>::empty());
    let cache_init = calls::lazy_discr_cache_empty(rt, child_ngen)?;
    let cache_ref: Obj<StRef<lean::LazyImportCache>> = rt.new_ref(cache_init);
    let empty_ctx = Obj::pair(super::state::lctx_empty_obj(), Obj::<Array<lean::LocalInstance>>::empty());
    let empty = calls::lazy_discr_pre_empty(rt, Erased)?;
    let mut pieces = Obj::<Pieces>::empty().reserve(entries.len());

    let module_data = header.module_data();
    let eff_modules = header.modules();
    let mut cached_mod_idx = u32::MAX;
    let mut cached_mod_name: Option<Obj<lean::Name>> = None;

    // In the public scope even a rigid binder type can come from a private
    // import. Let forallTelescope report the failed lookup and omit the entry.
    let all_imports_visible = !super::env::exporting(env.borrow());
    for &e in entries {
        if kind == SearchKind::LibrarySearch
            && all_imports_visible
            && index_ref(rt, SearchKind::LibrarySearch).buckets.terminal_stars.contains(&e)
        {
            let name = rt.host.elab_ref().m.env().name_at(e.idx());
            let name = super::syntax::lean_name_owned(&mut rt.host, name);
            if calls::lazy_discr_blacklist(rt, env.clone(), name.clone())?
                || calls::library_deprecated(rt, env.clone(), name.clone())?
            {
                continue;
            }
            // evalLazyEntry never opens the saved context when todo is
            // empty. Insert at this position so extractKeys keeps its order.
            let value: Obj<DeclModEntry> = Obj::pair(name, Obj::scalar(0));
            let item = Obj::pair(Obj::<Array<lean::Expr>>::empty(), Obj::pair(empty_ctx.clone(), value.erase()));
            let tree = calls::lazy_discr_pre_push(rt, Erased, empty.clone(), Obj::<lean::LazyDiscrKey>::star(), item)?;
            pieces = pieces.push(Obj::pair(Obj::<Nat>::of_u64(e.id()), tree));
            continue;
        }
        if e.mod_idx != cached_mod_idx {
            cached_mod_idx = e.mod_idx;
            let mn = eff_modules
                .get(e.mod_idx as usize)
                .map(|eff| eff.to_import().module().to_owned())
                .unwrap_or_else(Obj::<lean::Name>::anonymous_impl);
            cached_mod_name = Some(mn);
        }
        let mod_name = cached_mod_name.as_ref().unwrap().clone();
        let cinfo: Obj<lean::ConstantInfo> = if e.is_olean() {
            module_data
                .get(e.mod_idx as usize)
                .expect("module_data index")
                .constants()
                .get(e.idx())
                .expect("mdata.constants index")
                .to_owned()
        } else {
            super::env::indexed_constant_obj(&mut rt.host, e.idx(), e.is_axiom())
        };
        let async_ci = calls::async_constant_info_of(rt, cinfo)?;
        let tree = calls::lazy_discr_add_const_import_data(
            rt,
            Erased,
            tree_cctx.clone(),
            env.clone(),
            mod_name,
            errors_ref.borrow(),
            cache_ref.borrow(),
            empty.clone(),
            act.clone(),
            async_ci,
            Erased,
        )?;
        pieces = pieces.push(Obj::pair(Obj::<Nat>::of_u64(e.id()), tree));
    }
    Ok((pieces, errors_ref.borrow().get(rt).to_owned()))
}

fn split_generator<C: Core>(rt: &mut Rt<H<C>>, cstate: Ref<'_, StRef<lean::CoreState>>) -> R<Obj<lean::NameGenerator>> {
    let cur_ngen = cstate.get(rt).ngen().to_owned();
    let pair = calls::ngen_mk_child(rt, cur_ngen)?;
    let child = pair.borrow().fst().to_owned();
    let next = pair.borrow().snd().to_owned();
    cstate.modify(rt, |cs| {
        let mut cs = cs.into_mut();
        cs.set_ngen(next);
        (cs.into_obj(), ())
    })?;
    Ok(child)
}

fn push_import_matches<C: Core>(
    rt: &mut Rt<H<C>>,
    out: &mut Vec<Obj<DeclModEntry>>,
    buckets: Ref<'_, MatchBuckets>,
) -> R<()> {
    // The score and traversal order of the groups come from getMatch. A terminal
    // can contain values discovered by different queries. Restore declaration
    // order within that terminal, preserving the order of one declaration's values.
    let mut group = smallvec::SmallVec::<[(BucketEntry, Ref<'_, DeclModEntry>); 8]>::new();
    for terminal in match_groups(buckets) {
        group.clear();
        for entry in terminal.iter() {
            let pair = entry.downcast::<Prod<Nat, DeclModEntry>>().map_err(Trap)?;
            let id = pair.fst().to_machine::<u64>().expect("import entry");
            group.push((BucketEntry::from_id(id), pair.snd()));
        }
        sort_entries(rt, SearchKind::LibrarySearch, &mut group, |&(e, _)| e);
        out.extend(group.iter().map(|(_, v)| (*v).to_owned()));
    }
    Ok(())
}

/// Exact port of `Lean.Meta.Rewrites.incPrio` (`Rewrites.lean:113-117`):
/// `.forward` (tag 0) -> `(nm, false, 2 * score)`, `.backward` (tag 1) -> `(nm, true, score)`.
#[inline]
fn apply_rw_inc_prio(score: usize, pair: Ref<'_, DeclModEntry>) -> Obj<RwResultEntry> {
    let nm = pair.fst().to_owned();
    let is_backward = pair.snd().unbox() != 0;
    let symm = Obj::scalar(usize::from(is_backward));
    let prio = if is_backward { score as u64 } else { (score as u64).saturating_mul(2) };
    Obj::pair(nm, Obj::pair(symm, Obj::<Nat>::of_u64(prio)))
}

fn push_rw_local_matches(out: &mut Vec<Obj<RwResultEntry>>, buckets: Ref<'_, MatchBuckets>) -> R<()> {
    for (score, group) in buckets.iter().enumerate().rev() {
        for terminal in group.iter() {
            for entry in terminal.iter() {
                let pair = entry.downcast::<DeclModEntry>().map_err(Trap)?;
                out.push(apply_rw_inc_prio(score, pair));
            }
        }
    }
    Ok(())
}

fn push_rw_import_matches<C: Core>(
    rt: &mut Rt<H<C>>,
    out: &mut Vec<Obj<RwResultEntry>>,
    buckets: Ref<'_, MatchBuckets>,
) -> R<()> {
    let mut group = smallvec::SmallVec::<[(BucketEntry, Ref<'_, DeclModEntry>); 8]>::new();
    for (score, score_group) in buckets.iter().enumerate().rev() {
        for terminal in score_group.iter() {
            group.clear();
            for entry in terminal.iter() {
                let pair = entry.downcast::<Prod<Nat, DeclModEntry>>().map_err(Trap)?;
                let id = pair.fst().to_machine::<u64>().expect("import entry");
                group.push((BucketEntry::from_id(id), pair.snd()));
            }
            sort_entries(rt, SearchKind::Rewrites, &mut group, |&(e, _)| e);
            for &(_, v) in &group {
                out.push(apply_rw_inc_prio(score, v));
            }
        }
    }
    Ok(())
}

fn classify_query<C: Core>(
    rt: &mut Rt<H<C>>,
    kind: SearchKind,
    header: Ref<'_, lean::EnvironmentHeader>,
    ty: Obj<lean::Expr>,
    mctx: Ref<'_, lean::MetaContext>,
    mstate: Ref<'_, StRef<lean::MetaState>>,
    cctx: Ref<'_, lean::CoreContext>,
    cstate: Ref<'_, StRef<lean::CoreState>>,
) -> R<Result<QueryKey, Obj<Any>>> {
    let mctx_red = mctx_with_reducible(rt, mctx)?;
    let key_out = calls::lazy_discr_get_key_args(
        rt,
        ty,
        true,
        true,
        mctx_red.borrow(),
        mstate,
        cctx,
        cstate,
        Erased,
    )?;
    let (root_key, root_args) = match key_out.into_result() {
        Ok(pair) => (pair.borrow().fst().to_owned(), pair.borrow().snd().to_owned()),
        Err(exc) => return Ok(Err(exc)),
    };

    let eq_name = rt.host.elab_ref().m.st_ref().names.find_str(Name::ANON, "Eq");
    let query_key = match root_key.borrow().view() {
        LazyDiscrKeyView::Const(c) => {
            let nargs = c.field1().to_machine::<u32>().unwrap_or(u32::MAX);
            let cname = find_lean_name(&rt.host.elab_ref().m.st_ref().names, c.field0());
            if eq_name.is_some() && cname == eq_name && nargs == 3 && root_args.borrow().len() == 3 {
                let rhs_expr = root_args.borrow().get(0).expect("rhs").to_owned();
                let lhs_expr = root_args.borrow().get(1).expect("lhs").to_owned();
                let ty_expr = root_args.borrow().get(2).expect("ty").to_owned();

                let mut sub = |expr: Obj<lean::Expr>| -> R<Result<QuerySubKey, Obj<Any>>> {
                    let out = calls::lazy_discr_get_key_args(
                        rt,
                        expr,
                        true,
                        false,
                        mctx_red.borrow(),
                        mstate,
                        cctx,
                        cstate,
                        Erased,
                    )?;
                    match out.into_result() {
                        Ok(p) => Ok(Ok(key_to_query_subkey(rt, p.borrow().fst()))),
                        Err(exc) => Ok(Err(exc)),
                    }
                };
                let ty_q = match sub(ty_expr)? {
                    Ok(k) => k,
                    Err(exc) => return Ok(Err(exc)),
                };
                let lhs_q = match sub(lhs_expr)? {
                    Ok(k) => k,
                    Err(exc) => return Ok(Err(exc)),
                };
                let rhs_q = match sub(rhs_expr)? {
                    Ok(k) => k,
                    Err(exc) => return Ok(Err(exc)),
                };
                ensure_eq_rhs_sub_indices(rt, kind, header, ty_q, lhs_q);
                QueryKey::Eq { ty: ty_q, lhs: lhs_q, rhs: rhs_q }
            } else if let Some(cn) = cname
                && root_args.borrow().len() == nargs as usize
                && let Some(plan) = ensure_const_sub_index(rt, kind, header, cn, nargs)
            {
                let mut sub = |pos: Option<u32>| -> R<Result<QuerySubKey, Obj<Any>>> {
                    let Some(p) = pos else {
                        return Ok(Ok(QuerySubKey::Star));
                    };
                    let expr = root_args.borrow().get((nargs - 1 - p) as usize).expect("arg").to_owned();
                    let out = calls::lazy_discr_get_key_args(
                        rt,
                        expr,
                        true,
                        false,
                        mctx_red.borrow(),
                        mstate,
                        cctx,
                        cstate,
                        Erased,
                    )?;
                    match out.into_result() {
                        Ok(pair) => Ok(Ok(key_to_query_subkey(rt, pair.borrow().fst()))),
                        Err(exc) => Ok(Err(exc)),
                    }
                };
                let ty_q = match sub(plan.ty_pos)? {
                    Ok(k) => k,
                    Err(exc) => return Ok(Err(exc)),
                };
                let v0_q = match sub(plan.val_pos[0])? {
                    Ok(k) => k,
                    Err(exc) => return Ok(Err(exc)),
                };
                let v1_q = match sub(plan.val_pos[1])? {
                    Ok(k) => k,
                    Err(exc) => return Ok(Err(exc)),
                };
                QueryKey::ConstSub { c: cn, nargs, ty: ty_q, v0: v0_q, v1: v1_q }
            } else {
                QueryKey::Const(cname, nargs)
            }
        }
        LazyDiscrKeyView::Arrow => QueryKey::Arrow,
        LazyDiscrKeyView::Other => QueryKey::Other,
        LazyDiscrKeyView::Lit(_) => QueryKey::Lit,
        LazyDiscrKeyView::Proj(_) => QueryKey::Proj,
        LazyDiscrKeyView::Fvar(_) => QueryKey::Fvar,
        LazyDiscrKeyView::Star => QueryKey::Star,
    };
    Ok(Ok(query_key))
}

fn match_groups<'a>(buckets: Ref<'a, MatchBuckets>) -> impl Iterator<Item = Ref<'a, Array<Any>>> {
    buckets.iter().rev().flat_map(|group| group.iter())
}

fn build_local_tree<C: Core>(
    rt: &mut Rt<H<C>>,
    act: Obj<Any>,
    dropped_keys: Ref<'_, List<List<lean::LazyDiscrKey>>>,
    mctx: Ref<'_, lean::MetaContext>,
    mstate: Ref<'_, StRef<lean::MetaState>>,
    cctx: Ref<'_, lean::CoreContext>,
    cstate: Ref<'_, StRef<lean::CoreState>>,
) -> R<Result<(Obj<Array<DeclModEntry>>, Obj<lean::LazyDiscrTree<Any>>), Obj<Any>>> {
    let local_out = calls::lazy_discr_create_module_tree(rt, Erased, act, cctx, cstate, Erased)?;
    let local_tree = match local_out.into_result() {
        Ok(t) => t,
        Err(exc) => return Ok(Err(exc)),
    };
    let extracted_out = calls::lazy_discr_extract_keys(
        rt,
        Erased,
        local_tree,
        dropped_keys,
        mctx,
        mstate,
        cctx,
        cstate,
        Erased,
    )?;
    match extracted_out.into_result() {
        Ok(pair) => {
            let dropped = pair
                .borrow()
                .fst()
                .to_owned()
                .downcast_elements::<DeclModEntry>()
                .map_err(Trap)?;
            let tree = pair.borrow().snd().to_owned();
            Ok(Ok((dropped, tree)))
        }
        Err(exc) => Ok(Err(exc)),
    }
}

fn lean_name_to_string(n: Ref<'_, lean::Name>) -> String {
    fn go(n: Ref<'_, lean::Name>, out: &mut String) {
        match n.view() {
            NameView::Anonymous => {}
            NameView::Str(v) => {
                let pre = v.pre();
                if !matches!(pre.view(), NameView::Anonymous) {
                    go(pre, out);
                    out.push('.');
                }
                out.push_str(v.str().as_str());
            }
            NameView::Num(v) => {
                let pre = v.pre();
                if !matches!(pre.view(), NameView::Anonymous) {
                    go(pre, out);
                    out.push('.');
                }
                if let Some(k) = v.i().to_machine::<u64>() {
                    out.push_str(&k.to_string());
                } else {
                    out.push_str("<bignum>");
                }
            }
        }
    }
    let mut out = String::new();
    go(n, &mut out);
    out
}

/// Canonical `(score, decl_name, mod_tag)` sequence produced by `push_import_matches` /
/// `push_rw_import_matches`, used by `LEAP_VERIFY_LS_INDEX` to compare narrowed vs whole-root-bucket
/// matches without mutating elaboration state.
fn canonical_match_entries<C: Core>(
    rt: &mut Rt<H<C>>,
    kind: SearchKind,
    buckets: Ref<'_, MatchBuckets>,
) -> R<Vec<(usize, String, usize)>> {
    let mut out = Vec::new();
    let mut group = smallvec::SmallVec::<[(BucketEntry, Ref<'_, DeclModEntry>); 8]>::new();
    for (score, score_group) in buckets.iter().enumerate().rev() {
        for terminal in score_group.iter() {
            group.clear();
            for entry in terminal.iter() {
                let pair = entry.downcast::<Prod<Nat, DeclModEntry>>().map_err(Trap)?;
                let id = pair.fst().to_machine::<u64>().expect("import entry");
                group.push((BucketEntry::from_id(id), pair.snd()));
            }
            sort_entries(rt, kind, &mut group, |&(e, _)| e);
            for &(_, v) in &group {
                let name = lean_name_to_string(v.fst());
                let tag = v.snd().unbox();
                out.push((score, name, tag));
            }
        }
    }
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn verify_query_against_whole_bucket<C: Core>(
    rt: &mut Rt<H<C>>,
    kind: SearchKind,
    query_key: QueryKey,
    narrowed_buckets: Ref<'_, MatchBuckets>,
    header: Ref<'_, lean::EnvironmentHeader>,
    act: Obj<Any>,
    dropped_keys: Ref<'_, List<List<lean::LazyDiscrKey>>>,
    ty: Obj<lean::Expr>,
    mctx: Ref<'_, lean::MetaContext>,
    mstate: Ref<'_, StRef<lean::MetaState>>,
    cctx: Ref<'_, lean::CoreContext>,
    cstate: Ref<'_, StRef<lean::CoreState>>,
) -> R<()> {
    let verify_key = match query_key {
        QueryKey::Eq { .. } => VerifyRootKey::Eq,
        QueryKey::ConstSub { c, nargs, .. } => VerifyRootKey::Const(c, nargs),
        _ => return Ok(()),
    };
    let tmp_mstate: Obj<StRef<lean::MetaState>> = rt.new_ref(mstate.get(rt).to_owned());
    let tmp_cstate: Obj<StRef<lean::CoreState>> = rt.new_ref(cstate.get(rt).to_owned());
    let cached_tree = index_ref(rt, kind).verify_trees.get(&verify_key).cloned();
    let whole_res: R<Result<(Obj<MatchBuckets>, Obj<ImportTree>), Obj<Any>>> = (|| {
        let mut prev_whole = cached_tree.clone();
        let tree = if let Some(t) = cached_tree {
            t.erase().downcast::<lean::LazyDiscrTree<Any>>().map_err(Trap)?
        } else {
            let Some(mut whole_entries) = collect_whole_root_bucket_entries(&index_ref(rt, kind).buckets, query_key) else {
                unreachable!()
            };
            if kind == SearchKind::LibrarySearch {
                whole_entries.extend(collect_entries_for_star_lemmas(&index_ref(rt, kind).buckets));
            }
            sort_entries(rt, kind, &mut whole_entries, |&e| e);
            whole_entries.dedup();
            let (tree, _failures) = super::env::import_work(rt, |rt| {
                populate(rt, kind, &whole_entries, header, act, None)
            })?;
            prev_whole = Some(tree.clone());
            let tree = tree.erase().downcast::<lean::LazyDiscrTree<Any>>().map_err(Trap)?;
            match kind {
                SearchKind::LibrarySearch => {
                    let extracted = calls::lazy_discr_extract_keys(
                        rt, Erased, tree, dropped_keys, mctx, tmp_mstate.borrow(), cctx, tmp_cstate.borrow(), Erased,
                    )?;
                    match extracted.into_result() {
                        Ok(pair) => pair.borrow().snd().to_owned(),
                        Err(exc) => return Ok(Err(exc)),
                    }
                }
                SearchKind::Rewrites => {
                    let dropped = calls::lazy_discr_drop_keys(
                        rt, Erased, tree, dropped_keys.to_owned(), mctx, tmp_mstate.borrow(), cctx, tmp_cstate.borrow(), Erased,
                    )?;
                    match dropped.into_result() {
                        Ok(t) => t,
                        Err(exc) => return Ok(Err(exc)),
                    }
                }
            }
        };
        let out = calls::lazy_discr_get_match(
            rt, Erased, tree, ty, mctx, tmp_mstate.borrow(), cctx, tmp_cstate.borrow(), Erased,
        )?;
        match out.into_result() {
            Ok(pair) => {
                let buckets = pair.borrow().fst().to_owned();
                let new_tree_ref = pair.borrow().snd();
                let new_tree = if prev_whole.as_ref().is_some_and(|p| p.borrow().erase().same(new_tree_ref.erase())) {
                    prev_whole.unwrap()
                } else {
                    let prev = prev_whole.as_ref().map_or_else(|| Ref::scalar(0), |p| p.borrow().erase());
                    super::env::retain_updated_value(rt, new_tree_ref, prev)?
                        .erase()
                        .downcast::<ImportTree>()
                        .map_err(Trap)?
                };
                Ok(Ok((buckets, new_tree)))
            }
            Err(exc) => Ok(Err(exc)),
        }
    })();

    let (whole_buckets, updated_whole_tree) = match whole_res? {
        Ok(pair) => pair,
        Err(_) => {
            return Err(Trap(format!(
                "LEAP_VERIFY_LS_INDEX: whole-root-bucket match threw exception on {kind:?} {query_key:?}"
            )));
        }
    };
    index_mut(rt, kind).verify_trees.insert(verify_key, updated_whole_tree);
    let narrowed = canonical_match_entries(rt, kind, narrowed_buckets)?;
    let whole = canonical_match_entries(rt, kind, whole_buckets.borrow())?;
    if narrowed != whole {
        let narrowed_set: FxHashSet<_> = narrowed.iter().collect();
        let whole_set: FxHashSet<_> = whole.iter().collect();
        let missing: Vec<_> = whole.iter().filter(|x| !narrowed_set.contains(x)).take(10).collect();
        let extra: Vec<_> = narrowed.iter().filter(|x| !whole_set.contains(x)).take(10).collect();
        return Err(Trap(format!(
            "LEAP_VERIFY_LS_INDEX mismatch on {kind:?} {query_key:?}: narrowed={} whole={} missing={missing:?} extra={extra:?}",
            narrowed.len(),
            whole.len(),
        )));
    }
    Ok(())
}

/// Shared Stage 2 import search: selects the Stage 1 buckets for `ty`, materializes only newly
/// reached declarations into the growing `LazyDiscrTree`, extracts/drops `dropped_keys`, runs
/// `getMatch`, and commits the updated tree and query coverage on success.
#[allow(clippy::too_many_arguments)]
fn query_import_matches<C: Core>(
    rt: &mut Rt<H<C>>,
    kind: SearchKind,
    env: Ref<'_>,
    header: Ref<'_, lean::EnvironmentHeader>,
    act: Obj<Any>,
    dropped_keys: Ref<'_, List<List<lean::LazyDiscrKey>>>,
    ty: Obj<lean::Expr>,
    mctx: Ref<'_, lean::MetaContext>,
    mstate: Ref<'_, StRef<lean::MetaState>>,
    cctx: Ref<'_, lean::CoreContext>,
    cstate: Ref<'_, StRef<lean::CoreState>>,
) -> R<Result<Obj<MatchBuckets>, Obj<Any>>> {
    begin_search(rt, kind, env, cctx, cstate)?;

    let query_key = match classify_query(rt, kind, header, ty.clone(), mctx, mstate, cctx, cstate)? {
        Ok(qk) => qk,
        Err(exc) => return Ok(Err(exc)),
    };

    // A failed getMatch leaves the last successful import tree in the
    // reference. Commit its query and declaration coverage with that tree.
    let verify = verify_ls_index();
    let act_for_verify = verify.then(|| act.clone());
    let index = index_ref(rt, kind);
    let matches = &index.matches;
    let first = matches.tree.is_none();
    let mut entries = if matches.queries.contains(&query_key) {
        Vec::new()
    } else {
        collect_entries_for_query(&index.buckets, query_key)
    };
    if kind == SearchKind::LibrarySearch && first {
        entries.extend(collect_entries_for_star_lemmas(&index.buckets));
    }
    entries.retain(|e| !matches.inserted.contains(e));
    let mut prev_retained = matches.tree.clone();
    let base = prev_retained.clone();
    let tree = if entries.is_empty() && base.is_some() {
        base.unwrap().erase().downcast::<lean::LazyDiscrTree<Any>>().map_err(Trap)?
    } else {
        sort_entries(rt, kind, &mut entries, |&e| e);
        entries.dedup();
        let (tree, failures) = super::env::import_work(rt, |rt| {
            populate(rt, kind, &entries, header, act, base)
        })?;
        prev_retained = Some(tree.clone());
        if !failures.borrow().is_empty() {
            let out = calls::log_library_failures(rt, failures.borrow(), mctx, mstate, cctx, cstate, Erased)?;
            if let Err(exc) = out.into_result() {
                return Ok(Err(exc));
            }
        }
        let tree = tree.erase().downcast::<lean::LazyDiscrTree<Any>>().map_err(Trap)?;
        match kind {
            SearchKind::LibrarySearch => {
                // Lean extracts the dropped paths from the whole imported tree
                // before matching. Bring each new portion up to the same point,
                // including the two extra directions contributed by iff lemmas.
                let extracted = calls::lazy_discr_extract_keys(
                    rt, Erased, tree, dropped_keys, mctx, mstate, cctx, cstate, Erased,
                )?;
                let pair = match extracted.into_result() {
                    Ok(pair) => pair,
                    Err(exc) => return Ok(Err(exc)),
                };
                // The first pass selects all potential dropped declarations.
                if first {
                    let mut stars = Obj::<Array<DeclModEntry>>::empty().reserve(pair.borrow().fst().len());
                    for item in pair.borrow().fst().iter() {
                        let tagged = item.downcast::<Prod<Nat, DeclModEntry>>().map_err(Trap)?;
                        stars = stars.push(tagged.snd().to_owned());
                    }
                    let stars = super::env::retain_value(rt, stars.borrow())?;
                    rt.host.exts.library_search.as_mut().expect("import index").stars.append(stars);
                }
                pair.borrow().snd().to_owned()
            }
            SearchKind::Rewrites => {
                let dropped = calls::lazy_discr_drop_keys(
                    rt, Erased, tree, dropped_keys.to_owned(), mctx, mstate, cctx, cstate, Erased,
                )?;
                match dropped.into_result() {
                    Ok(t) => t,
                    Err(exc) => return Ok(Err(exc)),
                }
            }
        }
    };
    let import_match_out = calls::lazy_discr_get_match(
        rt, Erased, tree, ty.clone(), mctx, mstate, cctx, cstate, Erased,
    )?;
    match import_match_out.into_result() {
        Ok(pair) => {
            let buckets = pair.borrow().fst().to_owned();
            let new_tree = pair.borrow().snd();
            let updated_tree = if prev_retained.as_ref().is_some_and(|p| p.borrow().erase().same(new_tree.erase())) {
                prev_retained.unwrap()
            } else {
                let prev = prev_retained.as_ref().map_or_else(|| Ref::scalar(0), |p| p.borrow().erase());
                super::env::retain_updated_value(rt, new_tree, prev)?.erase().downcast().map_err(Trap)?
            };
            let matches = &mut index_mut(rt, kind).matches;
            matches.tree = Some(updated_tree);
            matches.queries.insert(query_key);
            matches.inserted.extend(entries);
            if let Some(verify_act) = act_for_verify {
                verify_query_against_whole_bucket(
                    rt, kind, query_key, buckets.borrow(), header, verify_act, dropped_keys, ty, mctx, mstate, cctx, cstate,
                )?;
            }
            Ok(Ok(buckets))
        }
        Err(exc) => Ok(Err(exc)),
    }
}

// ---------------------------------------------------------------------------
// Overrides
// ---------------------------------------------------------------------------

lean_rt::prim! {
    /// Two-level lazy-bucket `Lean.Meta.LibrarySearch.libSearchFindDecls`.
    fn lib_search_find_decls[C: Core](rt: H<C>) for lean_rt::overrides::LibrarySearchFindDecls
        => (ty, mctx, mstate, cctx, cstate, w) -> Obj<IoResult<Array<DeclModEntry>>>
    {
        if !super::boundary::elaborates_in(rt, cstate) {
            return rt.fallback_fn((ty, mctx, mstate, cctx, cstate, w));
        }
        let act = add_import_closure(rt, ADD_IMPORT_NAME)?;
        let dropped_keys = calls::library_search_dropped_keys(rt)?;

        // createModuleTreeRef appends this module’s dropped entries before matching.
        let (local_dropped, local_tree) = match build_local_tree(rt, act.clone(), dropped_keys.borrow(), mctx, mstate, cctx, cstate)? {
            Ok(pair) => pair,
            Err(exc) => return Ok(Obj::<IoResult<Array<DeclModEntry>>>::error(exc)),
        };
        let env = cstate.get(rt).env().to_owned();
        let header = calls::env_header(rt, env.borrow())?;
        ensure_stage1(rt, SearchKind::LibrarySearch, header.borrow())?;
        let local_dropped = super::env::retain_value(rt, local_dropped.borrow())?;
        rt.host.exts.library_search.as_mut().expect("import index").stars.append(local_dropped);
        let local_match_out = calls::lazy_discr_get_match(
            rt,
            Erased,
            local_tree,
            ty.clone(),
            mctx,
            mstate,
            cctx,
            cstate,
            Erased,
        )?;
        let local_buckets = match local_match_out.into_result() {
            Ok(pair) => pair.borrow().fst().to_owned(),
            Err(exc) => return Ok(Obj::<IoResult<Array<DeclModEntry>>>::error(exc)),
        };

        let import_buckets = match query_import_matches(
            rt, SearchKind::LibrarySearch, env.borrow(), header.borrow(), act, dropped_keys.borrow(), ty, mctx, mstate, cctx, cstate,
        )? {
            Ok(b) => b,
            Err(exc) => return Ok(Obj::<IoResult<Array<DeclModEntry>>>::error(exc)),
        };

        // Concatenate local then imported matches in exact `MatchResult.appendResults` order.
        let mut combined = Vec::new();
        for group in match_groups(local_buckets.borrow()) {
            for entry in group.iter() {
                combined.push(entry.downcast::<DeclModEntry>().map_err(Trap)?.to_owned());
            }
        }
        push_import_matches(rt, &mut combined, import_buckets.borrow())?;
        let out = Obj::<Array<DeclModEntry>>::array_of(combined.into_iter());
        Ok(Obj::<IoResult<Array<DeclModEntry>>>::ok(out))
    }
}

lean_rt::prim! {
    /// Two-level lazy-bucket `Lean.Meta.LibrarySearch.getStarLemmas`.
    fn get_star_lemmas[C: Core](rt: H<C>) for lean_rt::overrides::LibrarySearchGetStarLemmas
        => (mctx, mstate, cctx, cstate, w) -> Obj<IoResult<Array<DeclModEntry>>>
    {
        if !super::boundary::elaborates_in(rt, cstate) {
            return rt.fallback_fn((mctx, mstate, cctx, cstate, w));
        }
        let env = cstate.get(rt).env().to_owned();
        let header = calls::env_header(rt, env.borrow())?;
        ensure_stage1(rt, SearchKind::LibrarySearch, header.borrow())?;
        if rt.host.exts.library_search.as_ref().expect("import index").stars.entries.is_none() {
            // getStarLemmas initializes the cache through an ordinary query for True.
            let goal = calls::expr_const(rt, Obj::<lean::Name>::of_str("True"), Obj::list_of(std::iter::empty()))?;
            let result = calls::library_search_find_decls(rt, goal, mctx, mstate, cctx, cstate, Erased)?;
            if let Err(exc) = result.into_result() {
                return Ok(Obj::<IoResult<Array<DeclModEntry>>>::error(exc));
            }
        }
        let index = rt.host.exts.library_search.as_ref().expect("import index");
        let stars = index.stars.entries.clone().unwrap_or_else(Obj::empty);
        Ok(Obj::<IoResult<Array<DeclModEntry>>>::ok(stars))
    }
}

lean_rt::prim! {
    /// Two-level lazy-bucket `Lean.Meta.Rewrites.rwFindDecls`.
    fn rw_find_decls[C: Core](rt: H<C>) for lean_rt::overrides::RewritesFindDecls
        => (module_ref, ty, mctx, mstate, cctx, cstate, w) -> Obj<IoResult<Array<RwResultEntry>>>
    {
        if !super::boundary::elaborates_in(rt, cstate) {
            return rt.fallback_fn((module_ref, ty, mctx, mstate, cctx, cstate, w));
        }
        let local_tree_typed = module_ref.borrow().get_owned();
        let local_tree = Obj::<lean::LazyDiscrTree<Any>>::new(
            local_tree_typed.borrow().tries().to_owned(),
            local_tree_typed.borrow().roots().to_owned(),
        );
        let local_out = calls::lazy_discr_get_match(
            rt,
            Erased,
            local_tree,
            ty.clone(),
            mctx,
            mstate,
            cctx,
            cstate,
            Erased,
        )?;
        let local_buckets = match local_out.into_result() {
            Ok(pair) => {
                let buckets = pair.borrow().fst().to_owned();
                let updated_erased = pair.borrow().snd();
                let updated = Obj::<lean::LazyDiscrTree<Prod<lean::Name, Any>>>::new(
                    updated_erased.tries().to_owned(),
                    updated_erased.roots().to_owned(),
                );
                let _ = module_ref.borrow().swap(rt, updated)?;
                buckets
            }
            Err(exc) => return Ok(Obj::<IoResult<Array<RwResultEntry>>>::error(exc)),
        };

        let act = add_import_closure(rt, ADD_REWRITES_IMPORT_NAME)?;
        let dropped_keys = calls::rewrites_dropped_keys(rt)?;
        let env = cstate.get(rt).env().to_owned();
        let header = calls::env_header(rt, env.borrow())?;
        ensure_stage1(rt, SearchKind::Rewrites, header.borrow())?;

        let import_buckets = match query_import_matches(
            rt, SearchKind::Rewrites, env.borrow(), header.borrow(), act, dropped_keys.borrow(), ty, mctx, mstate, cctx, cstate,
        )? {
            Ok(b) => b,
            Err(exc) => return Ok(Obj::<IoResult<Array<RwResultEntry>>>::error(exc)),
        };

        let mut combined = Vec::new();
        push_rw_local_matches(&mut combined, local_buckets.borrow())?;
        push_rw_import_matches(rt, &mut combined, import_buckets.borrow())?;
        let out = Obj::<Array<RwResultEntry>>::array_of(combined.into_iter());
        Ok(Obj::<IoResult<Array<RwResultEntry>>>::ok(out))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig::<lean_rt::overrides::LibrarySearchFindDecls>(lib_search_find_decls::<C>());
    rt.over_sig::<lean_rt::overrides::LibrarySearchGetStarLemmas>(get_star_lemmas::<C>());
    rt.over_sig::<lean_rt::overrides::RewritesFindDecls>(rw_find_decls::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::typed::Fun;

    fn lean_name_to_string(n: Ref<'_, lean::Name>) -> String {
        match n.view() {
            NameView::Anonymous => String::new(),
            NameView::Str(v) => {
                let pre = lean_name_to_string(v.pre());
                if pre.is_empty() {
                    v.str().as_str().to_owned()
                } else {
                    format!("{pre}.{}", v.str().as_str())
                }
            }
            NameView::Num(v) => {
                let pre = lean_name_to_string(v.pre());
                let k = v.i().to_u64_wrapping();
                if pre.is_empty() {
                    format!("{k}")
                } else {
                    format!("{pre}.{k}")
                }
            }
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn module_data_order_matches_lean_public_and_private() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(
                crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()),
                crate::info::Info::default(),
            ));
            let mut native_names = Vec::new();
            for i in 0..250u64 {
                let n = if i % 5 == 0 {
                    let pre = elab.m.st.names.of(&format!("TestMod.Sub{}", i % 17));
                    elab.m.st.names.num(pre, i)
                } else {
                    elab.m.st.names.of(&format!("TestMod.Decl_{i}_x{}", (i * 37) % 101))
                };
                native_names.push(n);
            }
            use crate::elab::lean_meta::lend::Lend as _;
            layer.rt.with_test_elab(&mut elab, |rt| {
                let lean_objs: Vec<Obj<lean::Name>> = native_names
                    .iter()
                    .map(|&n| super::super::syntax::lean_name_owned(&mut rt.host, n))
                    .collect();
                let lean_arr = Obj::<Array<lean::Name>>::array_of(lean_objs.into_iter());
                let f_id = rt.find_str("Leap.moduleDataOrder").expect("Leap.moduleDataOrder");
                let f: Fun<(Obj<Array<lean::Name>>, bool), Obj<Array<lean::Name>>> = rt.typed_fn(f_id);

                let lean_pub = rt.call_fn(f, (lean_arr.clone(), false)).unwrap();
                let lean_pub_names: Vec<String> = (0..lean_pub.borrow().len())
                    .map(|k| lean_name_to_string(lean_pub.borrow().get(k).unwrap()))
                    .collect();
                let mut rust_pub = native_names.clone();
                {
                    let names = &rt.host.elab_ref().m.st_ref().names;
                    rust_pub.sort_unstable_by(|&a, &b| name_quick_cmp_native(names, a, b));
                }
                let rust_pub_names: Vec<String> = rust_pub
                    .iter()
                    .map(|&n| rt.host.elab_ref().m.st_ref().names.display(n))
                    .collect();
                assert_eq!(rust_pub_names, lean_pub_names, "public quickCmp order mismatch");

                let lean_priv = rt.call_fn(f, (lean_arr, true)).unwrap();
                let lean_priv_names: Vec<String> = (0..lean_priv.borrow().len())
                    .map(|k| lean_name_to_string(lean_priv.borrow().get(k).unwrap()))
                    .collect();
                let ranks = compute_phm_ranks(&rt.host.elab_ref().m.st_ref().names, &native_names);
                let mut rust_priv = native_names.clone();
                rust_priv.sort_unstable_by_key(|n| ranks[n]);
                let rust_priv_names: Vec<String> = rust_priv
                    .iter()
                    .map(|&n| rt.host.elab_ref().m.st_ref().names.display(n))
                    .collect();
                assert_eq!(rust_priv_names, lean_priv_names, "private PHM fold order mismatch");
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    fn alias_heads_account_for_the_telescope_and_remaining_arguments() {
        let mut st = Store::empty();
        let nat = st.names.of("Nat");
        let ty = st.cnst(nat, &[]);
        let add = st.names.of("Nat.add");
        let f = st.cnst(add, &[]);
        let var = st.bvar(0);
        let body = st.app(f, var);
        let fixed = st.lam(Name::ANON, crate::expr::BI::Default, ty, body);
        let id = st.lam(Name::ANON, crate::expr::BI::Default, ty, var);
        let nested = st.app(f, body);
        let non_eta = st.lam(Name::ANON, crate::expr::BI::Default, ty, nested);
        let b2 = st.bvar(2);
        let b1 = st.bvar(1);
        let b0 = st.bvar(0);
        let gx = st.app(b1, b0);
        let fgx = st.app(b2, gx);
        let comp = st.lam(Name::ANON, crate::expr::BI::Default, ty, fgx);
        let comp = st.lam(Name::ANON, crate::expr::BI::Default, ty, comp);
        let comp = st.lam(Name::ANON, crate::expr::BI::Default, ty, comp);
        let fb1 = st.app(f, b1);
        let eta2_body = st.app(fb1, b0);
        let eta2 = st.lam(Name::ANON, crate::expr::BI::Default, ty, eta2_body);
        let eta2 = st.lam(Name::ANON, crate::expr::BI::Default, ty, eta2);
        let result = |e, n| fixed_result(e, n, |x| st.get(x));
        assert!(result(fixed, 0).is_none());
        assert!(result(eta2, 0).is_none());
        assert_eq!(result(fixed, 2), Some(AliasRoot::Key(RootKey::Const(add, 2))));
        assert_eq!(result(id, 1), Some(AliasRoot::ArgApp { arg_idx: 0, extra: 0 }));
        assert_eq!(result(id, 2), Some(AliasRoot::ArgApp { arg_idx: 0, extra: 1 }));
        assert_eq!(result(comp, 3), Some(AliasRoot::ArgApp { arg_idx: 0, extra: 1 }));
        assert_eq!(result(comp, 4), Some(AliasRoot::ArgApp { arg_idx: 0, extra: 2 }));
        assert_eq!(result(non_eta, 0), Some(AliasRoot::StopHere));
    }

    #[test]
    fn name_blacklist_predicates_match_lean_rules() {
        let mut names = Names::new();
        let wk = WellKnown::lookup(&names);
        let lean_foo = names.of("Lean.Meta.foo");
        let my_tactic = names.of("Mathlib.Tactic.Ring.foo");
        let user_thm = names.of("Nat.add_comm");
        let eq_1 = names.of("Foo.bar.eq_1");
        let eq_word = names.of("Foo.bar.eq_self");
        let inj = names.of("Foo.inj");
        let priv_n = names.of("_private.Mod.0.Foo.bar");
        let priv_internal = names.of("_private.Mod.0.Foo._aux");

        assert!(is_blacklisted_native(&names, &wk, lean_foo, false, false));
        assert!(is_blacklisted_native(&names, &wk, my_tactic, false, false));
        assert!(!is_blacklisted_native(&names, &wk, user_thm, false, false));
        assert!(is_blacklisted_native(&names, &wk, eq_1, false, false));
        assert!(!is_blacklisted_native(&names, &wk, eq_word, false, false));
        assert!(is_blacklisted_native(&names, &wk, inj, false, false));
        // Private name: blacklisted unless module system with importAll
        assert!(is_blacklisted_native(&names, &wk, priv_n, false, false));
        assert!(is_blacklisted_native(&names, &wk, priv_n, true, false));
        assert!(!is_blacklisted_native(&names, &wk, priv_n, true, true));
        // Private name with another `_` component: always blacklisted by isInternalNameModuloPrivate
        assert!(is_blacklisted_native(&names, &wk, priv_internal, true, true));

        // Rewrites blacklist: keeps eq_1 / sorryAx / inj / _private, rejects injEq / sizeOf_spec / _inj / _inj' / meta / internal
        let inj_eq = names.of("Foo.injEq");
        let size_of_spec = names.of("Foo.sizeOf_spec");
        let bar_inj = names.of("Foo.bar_inj");
        let bar_inj_prime = names.of("Foo.bar_inj'");
        assert!(!is_rewrites_blacklisted_native(&names, eq_1));
        assert!(!is_rewrites_blacklisted_native(&names, inj));
        assert!(!is_rewrites_blacklisted_native(&names, priv_n));
        assert!(!is_rewrites_blacklisted_native(&names, user_thm));
        assert!(is_rewrites_blacklisted_native(&names, inj_eq));
        assert!(is_rewrites_blacklisted_native(&names, size_of_spec));
        assert!(is_rewrites_blacklisted_native(&names, bar_inj));
        assert!(is_rewrites_blacklisted_native(&names, bar_inj_prime));
        assert!(is_rewrites_blacklisted_native(&names, lean_foo));
        assert!(is_rewrites_blacklisted_native(&names, my_tactic));
        assert!(is_rewrites_blacklisted_native(&names, priv_internal));
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn forget_terms_preserves_the_owned_import_index() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(
                crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()),
                crate::info::Info::default(),
            ));
            elab.m.st.set_checkpoint();
            let nat = elab.m.st.names.of("Nat");
            let nat_e = elab.m.st.cnst(nat, &[]);
            let fv_e = elab.m.st.fvar(1);
            let app_e = elab.m.st.app(nat_e, fv_e);
            assert!(!elab.m.st.ex.is_lasting(app_e), "app_e should be a local Expr");

            use crate::elab::lean_meta::lend::Lend as _;
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env = super::super::env::environment(rt, Name::ANON).unwrap().into_obj();
                let header = calls::env_header(rt, env.borrow()).unwrap();

                // A local handle is retired while immutable imported entries survive.
                let _local_expr = super::super::handles::term(&mut rt.host, app_e);
                let mut cache = LibrarySearchCache {
                    index: SearchIndex::empty(header.clone(), 1),
                    stars: Stars::default(),
                };
                let typed = BucketEntry::env(0, 4, false);
                let untyped = BucketEntry::env(0, 5, false);
                cache.index.buckets.push_eq_unknown_sides(TyKey::Const(nat, 0), typed);
                cache.index.buckets.push_eq_unknown_sides(TyKey::Star, untyped);
                let candidates = |ty| collect_entries_for_query(&cache.index.buckets, QueryKey::Eq {
                    ty, lhs: QuerySubKey::Other, rhs: QuerySubKey::Other,
                });
                assert!(candidates(QuerySubKey::Const(nat, 0)) == [typed, untyped]);
                assert!(candidates(QuerySubKey::Arrow) == [untyped]);
                assert!(collect_entries_for_star_lemmas(&cache.index.buckets) == [untyped]);

                cache.index.buckets.root_star.push(BucketEntry::env(0, 7, false));
                let pre = calls::lazy_discr_pre_empty(rt, Erased).unwrap();
                let tree = calls::lazy_discr_pre_to_lazy(rt, Erased, pre).unwrap();
                cache.index.matches.queries.insert(QueryKey::Other);
                cache.index.matches.tree = Some(tree.erase().downcast().unwrap());
                let star_name = super::super::syntax::lean_name_owned(&mut rt.host, nat);
                let star_entry: Obj<DeclModEntry> = Obj::pair(star_name.clone(), Obj::scalar(0));
                let stars: Obj<Array<DeclModEntry>> = Obj::array_of([star_entry].into_iter());
                super::super::handles::make_lasting(&mut rt.host, stars.borrow().erase(), Ref::scalar(0)).unwrap();
                cache.stars.append(stars);
                rt.host.exts.library_search = Some(cache);

                rt.host.exts.forget_terms();
                rt.host.hs.end_declaration();
                assert_eq!(rt.host.hs.local_count(), 0);
                rt.host.hs.collect_lasting();

                let cache = rt.host.exts.library_search.as_ref().expect("header cache preserved");
                assert!(cache.index.header.borrow().same(header.borrow()));
                assert!(cache.index.matches.queries.contains(&QueryKey::Other));
                assert!(cache.index.matches.tree.is_some());
                assert_eq!(cache.index.buckets.root_star.len(), 1, "Stage 1 buckets must survive forget_terms");
                let stars = cache.stars.entries.as_ref().expect("star lemmas preserved");
                assert_eq!(stars.borrow().len(), 1);
                let entry = stars.borrow().get(0).unwrap();
                assert!(entry.fst().same(star_name.borrow()));

                // Regression: `add_import_closure` must use the boxed consuming entry point (`._boxed`)
                // so `addConstImportData`'s closure application does not leak `Core.Context`/`Meta.Context`/refs.
                let act = add_import_closure(rt, ADD_IMPORT_NAME).expect("addImport closure");
                let fn_id = act.borrow().closure().expect("closure").fun_id();
                let fn_name = rt.name_of(fn_id);
                assert!(
                    fn_name.ends_with("._boxed"),
                    "addImport closure must resolve to boxed wrapper, got {fn_name}"
                );
                let rw_act = add_import_closure(rt, ADD_REWRITES_IMPORT_NAME).expect("rewrites addImport closure");
                let rw_fn_id = rw_act.borrow().closure().expect("closure").fun_id();
                let rw_fn_name = rt.name_of(rw_fn_id);
                assert!(
                    rw_fn_name.ends_with("._boxed"),
                    "rewrites addImport closure must resolve to boxed wrapper, got {rw_fn_name}"
                );
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    fn bucket_entry_bit_packing_round_trips() {
        let e1 = BucketEntry::env(42, 123_456, false);
        assert!(!e1.is_olean() && !e1.is_axiom() && e1.idx() == 123_456 && e1.mod_idx == 42);
        let e2 = BucketEntry::env(7, 999_999, true);
        assert!(!e2.is_olean() && e2.is_axiom() && e2.idx() == 999_999 && e2.mod_idx == 7);
        let e3 = BucketEntry::olean(3, 55_555);
        assert!(e3.is_olean() && e3.idx() == 55_555 && e3.mod_idx == 3);
    }

    #[test]
    fn const_sub_plan_identifies_type_and_non_prop_explicit_args() {
        use crate::env::{Const, Kind};
        use crate::expr::BI;
        use crate::level::Level;

        let mut st = Store::empty();
        let u = st.names.of("u");
        let lu = st.lv.param(u);
        let succ_u = st.lv.succ(lu);
        let type_u = st.sort(succ_u);
        let sort_u = st.sort(lu);
        let succ_0 = st.lv.succ(Level(0));
        let type_0 = st.sort(succ_0);
        let prop = st.prop();

        let nat = st.names.of("Nat");
        let hadd_cls = st.names.of("HAdd");
        let hadd = st.names.of("HAdd.hAdd");
        let poly_rel = st.names.of("PolyRel");
        let nat_add = st.names.of("Nat.add");

        // HAdd.hAdd : {α : Type u} -> {β : Type u} -> {γ : Type u} -> [HAdd α β γ] -> α -> β -> γ
        let hadd_cls_e = st.cnst(hadd_cls, &[lu, lu, lu]);
        let hadd_inst = {
            let b2 = st.bvar(2);
            let b1 = st.bvar(1);
            let b0 = st.bvar(0);
            let a = st.app(hadd_cls_e, b2);
            let a = st.app(a, b1);
            st.app(a, b0)
        };
        let b2_ret = st.bvar(2);
        let b4_arg = st.bvar(4);
        let b3_arg = st.bvar(3);
        let t = st.pi(Name::ANON, BI::Default, b4_arg, b2_ret);
        let t = st.pi(Name::ANON, BI::Default, b3_arg, t);
        let t = st.pi(Name::ANON, BI::Inst, hadd_inst, t);
        let t = st.pi(Name::ANON, BI::Implicit, type_u, t);
        let t = st.pi(Name::ANON, BI::Implicit, type_u, t);
        let hadd_ty = st.pi(Name::ANON, BI::Implicit, type_u, t);

        // PolyRel : {α : Sort u} -> α -> α -> Prop (Sort u may instantiate to Prop, so value args are NOT guaranteed non-proof)
        let b1 = st.bvar(1);
        let b0 = st.bvar(0);
        let t = st.pi(Name::ANON, BI::Default, b1, prop);
        let t = st.pi(Name::ANON, BI::Default, b0, t);
        let poly_ty = st.pi(Name::ANON, BI::Implicit, sort_u, t);

        // Nat.add : Nat -> Nat -> Nat
        let nat_e = st.cnst(nat, &[]);
        let t = st.pi(Name::ANON, BI::Default, nat_e, nat_e);
        let nat_add_ty = st.pi(Name::ANON, BI::Default, nat_e, t);

        let mk_const = |name, ty, kind| Const { name, lparams: Default::default(), ty, kind, unsafe_: false };
        let env = Env::new(vec![
            mk_const(nat, type_0, Kind::Axiom),
            mk_const(hadd, hadd_ty, Kind::Axiom),
            mk_const(poly_rel, poly_ty, Kind::Axiom),
            mk_const(nat_add, nat_add_ty, Kind::Axiom),
        ]);
        let info = crate::info::Info::default();
        let wk = WellKnown::lookup(&st.names);

        let p_hadd = build_const_sub_plan(&st, &env, &info, &wk, hadd, 6).expect("HAdd plan");
        assert_eq!(p_hadd.ty_pos, Some(0));
        assert_eq!(p_hadd.val_pos, [Some(4), Some(5)]);

        let p_poly = build_const_sub_plan(&st, &env, &info, &wk, poly_rel, 3).expect("PolyRel plan");
        assert_eq!(p_poly.ty_pos, Some(0));
        assert_eq!(p_poly.val_pos, [None, None]);

        let p_nat = build_const_sub_plan(&st, &env, &info, &wk, nat_add, 2).expect("Nat.add plan");
        assert_eq!(p_nat.ty_pos, None);
        assert_eq!(p_nat.val_pos, [Some(0), Some(1)]);
    }

    #[test]
    fn stage1_classifies_dep_pi_projection_chains_and_max_levels() {
        use crate::env::{Block, Const, Kind};
        use crate::expr::BI;
        use crate::info::ProjInfo;
        use crate::level::Level;

        let mut st = Store::empty();
        let u = st.names.of("u");
        let v = st.names.of("v");
        let lu = st.lv.param(u);
        let lv = st.lv.param(v);
        let lmax = st.lv.max(lu, lv);
        let lzero = Level(0);
        let lmax0 = st.lv.max(lzero, lzero);
        let limax0 = st.lv.imax(lu, lzero);
        let limaxu = st.lv.imax(lzero, lu);
        assert!(level_is_always_zero_store(&st, lzero, 0));
        assert!(level_is_always_zero_store(&st, lmax0, 0));
        assert!(level_is_always_zero_store(&st, limax0, 0));
        assert!(!level_is_always_zero_store(&st, lu, 0));
        assert!(!level_is_always_zero_store(&st, lmax, 0));
        assert!(!level_is_always_zero_store(&st, limaxu, 0));

        let prop = st.prop();
        let sort_max = st.sort(lmax);
        let eq = st.names.of("Eq");
        let iff = st.names.of("Iff");
        let cls_a = st.names.of("ClsA.mk");
        let cls_b = st.names.of("ClsB.mk");
        let proj_to_a = st.names.of("ClsB.toClsA");
        let proj_coe = st.names.of("ClsA.coe");
        let inst_def = st.names.of("myInst");
        let semi_def = st.names.of("mySemi");
        let rigid_p = st.names.of("P");

        let mk_const = |name, ty, kind| Const { name, lparams: Default::default(), ty, kind, unsafe_: false };
        let env = Env::new(vec![
            mk_const(eq, prop, Kind::Induct { nparams: 2, nindices: 1, all: Default::default(), ctors: Default::default(), is_rec: false, reflexive: false, nnested: 0 }),
            mk_const(iff, prop, Kind::Induct { nparams: 2, nindices: 0, all: Default::default(), ctors: Default::default(), is_rec: false, reflexive: false, nnested: 0 }),
            mk_const(proj_to_a, prop, Kind::Def { value: prop, hints: crate::env::Hints::Opaque, all: Block::Alone, partial: false }),
            mk_const(proj_coe, prop, Kind::Def { value: prop, hints: crate::env::Hints::Opaque, all: Block::Alone, partial: false }),
            mk_const(inst_def, prop, Kind::Def { value: prop, hints: crate::env::Hints::Opaque, all: Block::Alone, partial: false }),
            mk_const(semi_def, prop, Kind::Def { value: prop, hints: crate::env::Hints::Opaque, all: Block::Alone, partial: false }),
            mk_const(rigid_p, prop, Kind::Axiom),
        ]);
        let mut info = crate::info::Info::default();
        info.red.insert(proj_to_a, Red::Reducible);
        info.red.insert(proj_coe, Red::Reducible);
        info.red.insert(inst_def, Red::InstanceReducible);
        info.projections.insert(proj_to_a, ProjInfo { ctor: cls_b, nparams: 0, i: 0, from_class: true });
        info.projections.insert(proj_coe, ProjInfo { ctor: cls_a, nparams: 0, i: 0, from_class: true });
        let wk = WellKnown::lookup(&st.names);
        let mut caches = Stage1Caches::default();

        let b0 = st.bvar(0);
        let coe_c = st.cnst(proj_coe, &[]);
        let to_a_c = st.cnst(proj_to_a, &[]);
        let inst_c = st.cnst(inst_def, &[]);
        let semi_c = st.cnst(semi_def, &[]);
        let p_c = st.cnst(rigid_p, &[]);
        let to_a_bvar = st.app(to_a_c, b0);
        let coe_chain = st.app(coe_c, to_a_bvar);
        let coe_inst = st.app(coe_c, inst_c);
        let coe_semi = st.app(coe_c, semi_c);
        let dep_pi = st.pi(Name::ANON, BI::Default, prop, b0);
        let eq_c = st.cnst(eq, &[]);
        let eq_ty = st.app(eq_c, b0);
        let eq_lhs = st.app(eq_ty, p_c);
        let eq_full = st.app(eq_lhs, p_c);
        let thm_ty = st.pi(Name::ANON, BI::Implicit, sort_max, eq_full);
        let inner_eq_ty = st.app(eq_c, b0);
        let inner_eq_lhs = st.app(inner_eq_ty, p_c);
        let inner_eq = st.app(inner_eq_lhs, b0);
        let outer_eq_ty = st.app(eq_c, prop);
        let outer_eq_lhs = st.app(outer_eq_ty, p_c);
        let outer_eq_prop = st.app(outer_eq_lhs, inner_eq);
        let outer_thm = st.pi(Name::ANON, BI::Implicit, sort_max, outer_eq_prop);

        let mut backend = StoreExpr { st: &st, env: &env, info: &info, wk: &wk, caches: &mut caches };

        // Class projection chain ending in BVar or semireducible non-ctor is stuck at `.instances`;
        // an `InstanceReducible` instance is NOT stuck and must fall back.
        assert!(is_stuck_at_instances(&mut backend, to_a_bvar, 0));
        assert!(is_stuck_at_instances(&mut backend, semi_c, 0));
        assert!(!is_stuck_at_instances(&mut backend, inst_c, 0));

        let mut buckets = BucketStore::default();
        let mut scratch = Vec::new();
        let mut pi_doms = Vec::new();
        let e1 = BucketEntry::env(0, 1, false);
        let e2 = BucketEntry::env(0, 2, false);
        let e3 = BucketEntry::env(0, 3, false);
        classify_root(&mut backend, &mut buckets, e1, coe_chain, &pi_doms, false, &mut scratch);
        classify_root(&mut backend, &mut buckets, e2, coe_semi, &pi_doms, false, &mut scratch);
        classify_root(&mut backend, &mut buckets, e3, coe_inst, &pi_doms, false, &mut scratch);
        assert_eq!(buckets.root_buckets.get(&RootKey::Proj).map(Vec::as_slice), Some(&[e1, e2][..]));
        assert_eq!(buckets.root_fallback, vec![e3]);

        // Dependent Pi (DepMaybeBeta in StoreExpr) indexes into Arrow + Other, never root_fallback.
        let e4 = BucketEntry::env(0, 4, false);
        buckets.root_fallback.clear();
        classify_root(&mut backend, &mut buckets, e4, dep_pi, &pi_doms, false, &mut scratch);
        assert!(buckets.root_fallback.is_empty());
        assert_eq!(buckets.root_buckets.get(&RootKey::Arrow).map(Vec::as_slice), Some(&[e4][..]));
        assert_eq!(buckets.root_buckets.get(&RootKey::Other).map(Vec::as_slice), Some(&[e4][..]));

        // `Eq (α : Sort (max u v)) (P) (P)` is non-Prop and classifies under `(TyKey::Star, Const(P, 0))`.
        let e5 = BucketEntry::env(0, 5, false);
        classify_constant_type(&mut backend, &mut buckets, e5, thm_ty, &mut pi_doms, &mut scratch);
        assert!(buckets.eq_fallback.is_empty());
        assert_eq!(
            buckets.eq_ty_lhs.get(&(TyKey::Star, SubKey::Const(rigid_p, 0))).map(Vec::as_slice),
            Some(&[e5][..]),
        );

        // Stuck class projection as outer head in Rewrites produces no Eq/Iff entry and skips fallback.
        let mut rw_buckets = BucketStore::default();
        let mut sub_scratch = Vec::new();
        let e6 = BucketEntry::env(0, 6, false);
        classify_rewrites_constant_type(&mut backend, &mut rw_buckets, e6, coe_chain, &mut pi_doms, &mut scratch, &mut sub_scratch);
        assert!(rw_buckets.root_fallback.is_empty());
        assert!(rw_buckets.root_buckets.is_empty());

        // In Rewrites, an outer `Eq Prop P (Eq α P y)` peels the outer `Eq` and indexes the inner
        // `Eq`'s `rhs` (`y`, BVar -> `rhs_star`), not the outer `Eq`'s `rhs` (`Eq α P y`).
        let e7 = BucketEntry::env(0, 7, false);
        let mut eq_rhs_sub = EqRhsSubIndex::default();
        let mut outer_s = Vec::new();
        let mut app_s = Vec::new();
        index_eq_rhs_entry(SearchKind::Rewrites, &mut backend, &mut eq_rhs_sub, e7, outer_thm, &mut outer_s, &mut app_s, &mut sub_scratch);
        assert_eq!(eq_rhs_sub.rhs_star, vec![e7]);
        assert!(eq_rhs_sub.by_rhs.is_empty());
    }
}
