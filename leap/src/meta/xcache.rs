//! Instance answers reused across declarations. Lean caches `synthInstance?` per declaration, keyed by the
//! goal and the local instances; across declarations the same problem comes back with other free variables
//! and metavariables. Here a problem is keyed by its goal and local instances with free variables and
//! metavariables numbered by first occurrence, the types and values of those variables, the instance scope,
//! the options that change unification, and the synthPending depth. Keys and answers are serialized, since
//! a declaration's terms are discarded after it.
//!
//! A declaration must not see its target, which is hidden. An answer is stored with the constants the
//! declaration that found it had looked up (by then or later, with all their prefixes), which include all its
//! search consulted directly or through the declaration's own caches, and a declaration whose target is among
//! them does not read it: a search elsewhere depends on an instance only by trying it, which looks it up. A
//! search that tried to look up its own declaration's target is not stored, nor one that had a hidden instance
//! among its candidates, which elsewhere it would have had. Nor is a search that started others inside it
//! (`synthPending` while unifying): those read and filled the declaration's own cache, whose answers Lean reuses
//! for later goals equal up to binder names, binder names included, which an answer replayed elsewhere would skip.
//!
//! The key assumes the instances, unification hints and reducibility statuses the answers were found under. A change
//! to the instances or the hints clears every answer, as it drops stock's persistent tier (`Environment.synthCache`).
//! A change to a constant's reducibility keeps the answers stored before that constant was added, which no search could
//! have observed, as stock keeps an entry whose logged declaration changes are all about later declarations
//! (`Environment.checkDeclChangeLog`); any other change to the reducibility statuses clears them.
use super::Meta;
use super::synth::Cached;
use crate::expr::{BI, E, Expr};
use crate::level::{LNode, Level};
use crate::name::Name;
use rustc_hash::FxHashMap;
use std::rc::Rc;

/// Append-only set backed by a shared base (`Arc`) and a small local overlay, so cloning for view switches
/// (`XCache::environment`) or mutating in a forked lane never clones or CoWs the inherited base table.
#[derive(Clone, Default)]
struct LayeredSet {
    base: std::sync::Arc<rustc_hash::FxHashSet<Name>>,
    own: im::HashSet<Name, rustc_hash::FxBuildHasher>,
    frozen: bool,
}

impl LayeredSet {
    #[inline]
    fn contains(&self, key: &Name) -> bool {
        self.base.contains(key) || (!self.own.is_empty() && self.own.contains(key))
    }

    #[inline]
    fn insert(&mut self, key: Name) {
        if self.contains(&key) { return; }
        if !self.frozen && self.own.is_empty() && let Some(base) = std::sync::Arc::get_mut(&mut self.base) {
            base.insert(key);
        } else {
            self.own.insert(key);
        }
    }

    fn freeze_for_lane(&mut self) {
        self.frozen = true;
    }
}

/// The instance registrations at a command boundary.
/// Answers, in-progress search keys and dependency tracking stay in the evaluator.
#[derive(Clone)]
pub(super) struct Registrations {
    inst_prefixes: LayeredSet,
    scoped: LayeredSet,
}

impl Registrations {
    pub(super) fn cache(&self) -> XCache {
        XCache { inst_prefixes: self.inst_prefixes.clone(),
            scoped: self.scoped.clone(), ..XCache::default() }
    }
}

/// An answer, with the class-head mask of subgoals touched in its subtree (`u64::MAX` if not reusable as a subgoal
/// inside a larger search), and the environment size and write sequence number at the time of storage.
#[derive(Clone)]
struct Answer {
    result: Option<XAnswer>,
    subtree_classes: u64,
    consts: u32,
    stored: u64,
}

/// An answer of a finished declaration, with the constants that declaration looked up. Its key and its terms are the
/// same in every runtime that shares the store's published prefix.
struct Sealed {
    answer: Answer,
    found: std::sync::Arc<super::FoundSet>,
    /// The answer this one replaced on an open branch, which the environment the branch left still has.
    replaced: Option<std::sync::Arc<Sealed>>,
}

/// The answers a published signature's environment has, for a proof that runs in another runtime.
#[derive(Clone)]
pub(crate) struct Answers {
    sealed: SealedAnswers,
    settings: Option<AnswerSettings>,
    /// The last write number the answers can have.
    stored: u64,
}

type SealedAnswers = im::HashMap<std::sync::Arc<[u32]>, std::sync::Arc<Sealed>, rustc_hash::FxBuildHasher>;

/// The settings instance answers are found under. Lean keeps the answers of an environment with the generation of the
/// extensions they depend on, and reads none under another (`Environment.synthCache`). Its generations are counters of
/// one environment branch. Here equal versions are the same entries on every branch.
#[derive(Clone)]
pub(crate) struct AnswerSettings {
    registrations: crate::info::Registrations,
    red: u64,
    hints: u64,
    scope: crate::info::InstanceScope,
    hint_scope: crate::info::UnificationHintScopes,
    hint_overlay: Option<std::sync::Arc<super::unification_hint::Overlay>>,
}

/// The answers of the environment an asynchronous proof branches from (`Meta::begin_answer_branch`).
pub(crate) struct AnswerBranch {
    sealed: SealedAnswers,
    settings: AnswerSettings,
    stored: u64,
    /// The number of constants in the signature's environment.
    consts: usize,
    /// The enclosing branch's start.
    outer: Option<u64>,
    /// The header's own answers. The proof starts with fresh `Meta` caches, as `Core.wrapAsync` passes on none.
    header: super::synth::DeclarationAnswers,
}

#[derive(Clone)]
pub struct XCache {
    /// The answers of finished declarations, a persistent map: the environment versions that share it are cheap.
    sealed: SealedAnswers,
    /// The answers the declaration with looked-up constants `finder` has found, not sealed yet.
    open: FxHashMap<Vec<u32>, Answer>,
    finder: Option<super::Found>,
    /// What the answers were found under, which every read compares with the settings in force
    /// (`Meta::settle_answers`). `None`: there are none.
    settings: Option<AnswerSettings>,
    /// The write number through which the cache has none of the answers that ended with their branch.
    checked: u64,
    /// The hidden target last checked, and whether it is an instance or a prefix of one.
    hidden_inst: Option<(Name, bool)>,
    /// The instances' names and all their prefixes.
    inst_prefixes: LayeredSet,
    /// The serialized local instances of the contexts met in this declaration (see `xkey`), exact (`[0]`) and alpha (`[1]`).
    inst_blocks: [FxHashMap<Vec<u32>, Rc<InstBlock>>; 2],
    /// The shapes of the terms keys met in this declaration (`None`: a term no key writes), exact (`[0]`) and alpha (`[1]`).
    shaped: [FxHashMap<Expr, Option<Shaped>>; 2],
    /// The declaration `inst_blocks` and `shaped` belong to, by its set of looked-up constants, and the first term
    /// made after the checkpoint then (a term before it is written by its id).
    blocks_of: (super::Found, u32, u64),
    shape_toks: Vec<u32>,
    /// The namespaces that have scoped instances.
    scoped: LayeredSet,
    pub hits: u64,
    pub stores: u64,
    /// Answers not read because the declaration that found them looked up the hidden target.
    pub refused: u64,
}

impl Default for XCache {
    fn default() -> Self {
        Self {
            sealed: Default::default(), open: Default::default(), finder: None, settings: None, checked: 0,
            hidden_inst: None, inst_prefixes: Default::default(), inst_blocks: Default::default(),
            shaped: Default::default(), blocks_of: Default::default(), shape_toks: Vec::new(), scoped: Default::default(),
            hits: 0, stores: 0, refused: 0,
        }
    }
}

/// A block's tokens, variables, universe metavariables, and how many more tokens it has written as a tree.
type InstBlock = (Vec<u32>, Vec<(bool, u32)>, Vec<u32>, i64);

impl XCache {
    /// Whether namespace `ns` has scoped instances.
    pub(super) fn has_scoped(&self, ns: &Name) -> bool {
        self.scoped.contains(ns)
    }
    /// Keep only the answers stored while the environment had at most `index` constants: those found before the constant
    /// at `index` was added, which no search they came from could have observed. A change to that constant's
    /// reducibility leaves them valid, as stock's persistent tier keeps an entry whose logged declaration changes are
    /// all about declarations added after it (`Environment.checkDeclChangeLog`).
    pub(crate) fn keep_older_than(&mut self, index: usize) {
        self.retain(|answer| answer.consts as usize <= index);
    }
    /// An answer that a dropped one replaced on an open branch takes its place where `keep` keeps that.
    fn retain(&mut self, keep: impl Fn(&Answer) -> bool) {
        self.open.retain(|_, answer| keep(answer));
        let gone: Vec<_> = self.sealed.iter().filter(|(_, sealed)| !keep(&sealed.answer))
            .map(|(key, sealed)| {
                let mut kept = sealed.replaced.clone();
                while let Some(sealed) = &kept && !keep(&sealed.answer) { kept = sealed.replaced.clone(); }
                (key.clone(), kept)
            }).collect();
        for (key, kept) in gone {
            match kept {
                Some(sealed) => { self.sealed.insert(key, sealed); }
                None => { self.sealed.remove(&key); }
            }
        }
    }
    /// The answers hold under `settings` too.
    pub(super) fn restamp(&mut self, settings: AnswerSettings) {
        if self.settings.is_some() { self.settings = Some(settings); }
    }
    /// The answers `finder` found are those of a finished declaration, or of its published signature. An answer it
    /// replaces stays behind it when it was written by `branch`, the start of the innermost open branch.
    fn seal(&mut self, branch: Option<u64>) {
        let Some(finder) = self.finder.take() else { return };
        if self.open.is_empty() { return; }
        let found = std::sync::Arc::new(finder.borrow().clone());
        for (key, answer) in self.open.drain() {
            let key: std::sync::Arc<[u32]> = key.into();
            let replaced = branch.and_then(|start| {
                let old = self.sealed.get(&key)?;
                if old.answer.stored <= start { Some(old.clone()) } else { old.replaced.clone() }
            });
            self.sealed.insert(key, std::sync::Arc::new(Sealed { answer, found: found.clone(), replaced }));
        }
    }
    /// Drop the answers kept for later declarations.
    pub fn clear_answers(&mut self) {
        self.sealed = Default::default();
        crate::shared::clear_map(&mut self.open);
        self.finder = None;
        self.settings = None;
        for b in &mut self.inst_blocks { crate::shared::clear_map(b); }
        for s in &mut self.shaped { crate::shared::clear_map(s); }
    }
}

#[derive(Clone)]
struct XAnswer {
    expr: Vec<u32>,
    num_mvars: u32,
    lparams: Vec<Name>,
    size: u32,
}

/// A problem's key, and its variables in key order: free variables and metavariables (`true` for free
/// variables), and universe metavariables.
pub struct XKey {
    pub(super) alpha: bool,
    toks: Vec<u32>,
    vars: Vec<(bool, u32)>,
    lvars: Vec<u32>,
}

/// A term's shape: its tokens as a tree (`ser`) with its variables and universe metavariables numbered by first
/// occurrence in it and each subterm written by its shape and where its variables are in the term's, named by the
/// hash of those tokens (`shape_id`). Up to collisions of that 128-bit hash, two terms' trees are equal under a numbering when their shapes are equal
/// and their variables are numbered alike: a key writes a term by its shape and the numbers of its variables, as long
/// as a key with the tree.
#[derive(Clone)]
struct Shaped {
    id: u128,
    /// Its tree's number of tokens, and where in it the last subterm starts.
    len: u64,
    last: u64,
    vars: Option<Rc<[(bool, u32)]>>,
    lvars: Option<Rc<[u32]>>,
}

fn shape_id(toks: &[u32]) -> u128 {
    let fold = |x: u64, k: u64| {
        let p = x as u128 * k as u128;
        p as u64 ^ (p >> 64) as u64
    };
    let (mut a, mut b) = (0x243f_6a88_85a3_08d3_u64, 0x1319_8a2e_0370_7344_u64);
    for &t in toks {
        a = fold(a ^ t as u64, 0x9e37_79b9_7f4a_7c15).wrapping_add(0xa409_3822_299f_31d0);
        b = fold(b ^ t as u64, 0xc2b2_ae3d_27d4_eb4f).wrapping_add(0x082e_fa98_ec4e_6c89);
    }
    (a as u128) << 64 | (b ^ toks.len() as u64) as u128
}

fn id_toks(id: u128) -> [u32; 4] {
    [id as u32, (id >> 32) as u32, (id >> 64) as u32, (id >> 96) as u32]
}

/// The tag of a term written by its shape.
const SHAPE: u32 = 16;

const TC_FVAR_BASE: u32 = 0xF000_0000;

/// The most tokens a key has: a larger problem's answer is not shared across declarations.
const MAX_KEY_TOKENS: usize = 1 << 20;

impl Meta {
    /// The indexes of the environment's instances that sharing across declarations consults; built with the
    /// environment, as they depend only on it.
    pub fn prepare_instance_indexes(&mut self) {
        let registered = self.info.instances.len() - self.local.local_count;
        for i in self.local.base..registered {
            let i = self.info.instances.at(i);
            let mut n = i.name;
            while n != Name::ANON && !self.xcache.inst_prefixes.contains(&n) {
                self.xcache.inst_prefixes.insert(n);
                n = self.st.names.prefix(n);
            }
            if let Some(ns) = i.scope && !self.xcache.scoped.contains(&ns) { self.xcache.scoped.insert(ns); }
        }
        self.prepare_instance_lparams();
        self.prepare_local_instances(registered);
    }

    /// Count `n` and its prefixes among the instances' names, for a local instance.
    pub(super) fn note_instance_name(&mut self, n: Name) {
        let mut n = n;
        while n != Name::ANON && !self.xcache.inst_prefixes.contains(&n) {
            self.xcache.inst_prefixes.insert(n);
            n = self.st.names.prefix(n);
        }
        self.xcache.hidden_inst = None;
    }

    /// Starts a computation whose result may be shared with later declarations (see `shared_end`).
    pub fn shared_begin(&mut self) -> bool {
        self.searching += 1;
        self.searched_hidden.replace(false)
    }
    /// Ends the computation `shared_begin` started, given its mark: the constants this declaration has looked
    /// up, by then or later, under which the result may be shared, or `None` when it tried to look up the hidden
    /// target.
    pub fn shared_end(&mut self, outer: bool) -> Option<super::Found> {
        self.searching -= 1;
        let hidden = self.searched_hidden.replace(outer || self.searched_hidden.get());
        (!hidden).then(|| self.found.clone())
    }
    /// Whether a result shared under `found` may be used in this declaration: no hidden constant is among them,
    /// and the declaration that stored it did not read an auxiliary declaration of its own.
    pub fn shared_readable(&self, found: &super::Found) -> bool {
        !found.borrow().aux && self.shared_readable_without_aux(found)
    }
    /// [`Meta::shared_readable`] for a result whose computation read no auxiliary declaration of the declaration that
    /// made it (`shared_end` gives none for one that did), so that one it read later does not matter.
    pub fn shared_readable_without_aux(&self, found: &super::Found) -> bool {
        self.found_readable(&found.borrow())
    }
    fn found_readable(&self, f: &super::FoundSet) -> bool {
        !self.hidden_names().any(|h| f.contains(h))
            && (!self.branch_viewing || !self.branch_view.keys().any(|&n| f.contains(n)))
    }

    /// Whether a hidden constant is an instance or a prefix of one, so that it may hide instances.
    pub(crate) fn hidden_may_be_instance(&mut self) -> bool {
        let Some(h) = self.hidden else { return false };
        if let Some((n, inst)) = self.xcache.hidden_inst
            && n == h
        {
            return inst;
        }
        let inst = self.hidden_names().any(|h| self.xcache.inst_prefixes.contains(&h));
        self.xcache.hidden_inst = Some((h, inst));
        inst
    }

    pub(crate) fn xkey(&mut self, key_ty: Expr, insts: &[u32], alpha_ok: bool) -> Option<XKey> {
        // Stock 4.36 persists and normalizes `.noMVars` top-level queries (no expression/level metavariables before
        // out-param erasure, and no let-bound fvars) with `BEq` (alpha-equivalence, ignoring binder names/info and fvar
        // BinderInfo). Match that tier with alpha keys, and keep exact binder keys for queries stock does not normalize.
        if alpha_ok {
            if let Some(k) = self.xkey_mode(key_ty, insts, true) {
                return Some(k);
            }
        }
        self.xkey_mode(key_ty, insts, false)
    }

    fn xkey_mode(&mut self, key_ty: Expr, insts: &[u32], alpha: bool) -> Option<XKey> {
        // The local instances and the variables they mention, the same for every problem in this context, then
        // the goal and the variables it adds.
        // The key is the tree's tokens with each term written by its shape (`Shaped`); `extra` counts the tokens the
        // tree has more (or fewer), for its size limit.
        let checkpoint = self.st.ex.checkpoint_lens().0;
        let alias_ver = self.st.fvar_alias_ver;
        if !Rc::ptr_eq(&self.xcache.blocks_of.0, &self.found)
            || self.xcache.blocks_of.1 != checkpoint
            || self.xcache.blocks_of.2 != alias_ver
        {
            for b in &mut self.xcache.inst_blocks { b.clear(); }
            for s in &mut self.xcache.shaped { s.clear(); }
            self.xcache.blocks_of = (self.found.clone(), checkpoint, alias_ver);
        }
        let slot = alpha as usize;
        let aliased = !self.st.fvar_alias.is_empty();
        let (mut toks, mut vars, mut lvars, mut extra) = match (!aliased).then(|| self.xcache.inst_blocks[slot].get(insts)).flatten() {
            Some(b) => (b.0.clone(), b.1.clone(), b.2.clone(), b.3),
            None => {
                let mut toks = Vec::with_capacity(64);
                let mut vars: Vec<(bool, u32)> = if aliased {
                    insts.iter().map(|&x| (true, self.st.fvar_root(x))).collect()
                } else {
                    insts.iter().map(|&x| (true, x)).collect()
                };
                let mut lvars: Vec<u32> = Vec::new();
                let mut extra = 0;
                self.ser_vars(0, &mut toks, &mut vars, &mut lvars, &mut extra, alpha)?;
                if alpha && (!lvars.is_empty() || vars.iter().any(|v| !v.0)) {
                    return None;
                }
                // Types with metavariables may change; others are fixed for the declaration.
                if !aliased && lvars.is_empty() && vars.iter().all(|v| v.0) {
                    self.xcache.inst_blocks[slot].insert(insts.to_vec(), Rc::new((toks.clone(), vars.clone(), lvars.clone(), extra)));
                }
                (toks, vars, lvars, extra)
            }
        };
        toks.push(u32::MAX - 2);
        let from = vars.len();
        self.ser_key(key_ty, &mut toks, &mut vars, &mut lvars, &mut extra, alpha)?;
        self.ser_vars(from, &mut toks, &mut vars, &mut lvars, &mut extra, alpha)?;
        if alpha && (!lvars.is_empty() || vars.iter().any(|v| !v.0)) {
            return None;
        }
        toks.push(u32::MAX);
        for &u in &lvars {
            toks.push(self.depth.saturating_sub(self.lmvars[u as usize].depth));
        }
        // Level normalization orders metavariables by creation order. A goal renamed by first
        // occurrence can reuse an answer only when the renaming also preserves that order.
        if lvars.len() > 1 {
            let mut order: smallvec::SmallVec<[u32; 4]> = (0..lvars.len() as u32).collect();
            order.sort_unstable_by_key(|&i| lvars[i as usize]);
            toks.extend(order);
        }
        toks.push(u32::MAX - 1);
        toks.push(self.synth.pending_depth);
        // Whether synthPending may nest further depends on the option as well as the depth.
        toks.push(self.opts.max_synth_pending_depth as u32);
        toks.push(self.cfg.bits());
        // Whether a let variable of the context unfolds.
        toks.push(self.zeta_delta as u32);
        toks.push(self.opts.synth_options_key() as u32);
        // Stock keys its cache by the size limit and by whether `Meta.synthInstance` traces, so that a traced search
        // is not answered by one that was not.
        toks.extend([self.opts.synth_max_size as u32, (self.opts.synth_max_size >> 32) as u32]);
        toks.push(self.opts.trace_meta.enabled(super::trace::Class::Synth) as u32);
        // Effective scope events in activation order with their `after` positions relative to module-local instance
        // registrations (order breaks priority ties). A `View` change clears `xcache`, so remaining entries share any
        // `View` events and are distinguished by effective `Open` (with scoped instances), `Local`, and `Erase`.
        let scoped = &self.xcache.scoped;
        let scope_len_pos = toks.len();
        toks.push(0);
        let mut seen_open: smallvec::SmallVec<[Name; 8]> = smallvec::SmallVec::new();
        let mut has_view = false;
        for event in self.local.scope.iter() {
            match &event.action {
                crate::info::InstanceScopeAction::Open(ns) => {
                    if scoped.contains(ns) && !seen_open.contains(ns) {
                        seen_open.push(*ns);
                        toks.extend([1, event.after as u32, ns.0]);
                    }
                }
                crate::info::InstanceScopeAction::Local(n, prio) => {
                    toks.extend([2, event.after as u32, n.0, prio.words().len() as u32]);
                    toks.extend_from_slice(prio.words());
                }
                crate::info::InstanceScopeAction::Erase(n) => {
                    toks.extend([3, n.0]);
                }
                crate::info::InstanceScopeAction::View(_) => {
                    has_view = true;
                }
            }
        }
        if has_view {
            toks.push(4);
            for n in &self.active_ns {
                if scoped.contains(n) {
                    toks.push(n.0);
                }
            }
            toks.push(u32::MAX - 3);
            toks.push(self.local_insts.len() as u32);
            for (n, prio) in &self.local_insts {
                toks.extend([n.0, prio.words().len() as u32]);
                toks.extend_from_slice(prio.words());
            }
            toks.push(u32::MAX - 3);
            toks.extend(self.erased_insts.iter().map(|n| n.0));
        }
        toks[scope_len_pos] = (toks.len() - scope_len_pos - 1) as u32;
        toks.push(self.public_scope() as u32);
        toks.push(alpha as u32);
        Some(XKey { alpha, toks, vars, lvars })
    }

    /// The types (and values, kinds and depths) of the variables from `vars[from]` on, adding the variables
    /// they mention.
    fn ser_vars(&mut self, from: usize, toks: &mut Vec<u32>, vars: &mut Vec<(bool, u32)>, lvars: &mut Vec<u32>, extra: &mut i64, alpha: bool) -> Option<()> {
        let mut k = from;
        while k < vars.len() {
            let (fv, i) = vars[k];
            toks.push(u32::MAX);
            if fv {
                let decl_id = if self.st.fvar_alias.is_empty() { i } else { self.local_fvar(self.lctx, i).unwrap_or(i) };
                let d = &self.fvars[decl_id as usize];
                let (ty, has_val, bi) = (d.ty, d.val.is_some(), d.bi);
                if alpha && has_val {
                    return None;
                }
                let val = if has_val { self.fvar_val(decl_id) } else { None };
                let ty = self.instantiate_mvars(ty);
                if alpha && self.st.ex.has_any_mvar(ty) {
                    return None;
                }
                let val = val.map(|v| self.instantiate_mvars(v));
                if !alpha {
                    toks.push(bi_code(bi));
                }
                self.ser_key(ty, toks, vars, lvars, extra, alpha)?;
                if let Some(v) = val {
                    self.ser_key(v, toks, vars, lvars, extra, alpha)?;
                }
            } else {
                if alpha {
                    return None;
                }
                let ty = self.mvar_ty(i);
                let d = &self.mvars[i as usize];
                let (kind, depth) = (d.kind, d.depth);
                let ty = self.instantiate_mvars(ty);
                toks.push(kind as u32);
                toks.push(self.depth.saturating_sub(depth));
                if self.assignment(i).is_some() || self.dassign.contains_key(&i) {
                    return None;
                }
                self.ser_key(ty, toks, vars, lvars, extra, alpha)?;
            }
            k += 1;
        }
        Some(())
    }

    pub(crate) fn xcache_get(&mut self, k: &XKey) -> Option<Option<Cached>> {
        self.xcache_get_sized(k).map(|(o, _)| o.map(|(c, _)| c))
    }

    pub(crate) fn xcache_get_sized(&mut self, k: &XKey) -> Option<(Option<(Cached, u32)>, u64)> {
        self.settle_answers();
        // Only searches that read no auxiliary declaration store answers (`searched_hidden`), so one the declaration
        // read before or after them does not matter.
        let (answer, readable) = if let Some(answer) = self.xcache.open.get(&k.toks) {
            (answer, self.shared_readable_without_aux(self.xcache.finder.as_ref()?))
        } else {
            let sealed = self.xcache.sealed.get(k.toks.as_slice())?;
            (&sealed.answer, self.found_readable(&sealed.found))
        };
        if !readable {
            self.xcache.refused += 1;
            return None;
        }
        let Answer { result, subtree_classes, .. } = answer.clone();
        self.xcache.hits += 1;
        Some((
            result.map(|a| {
                let mut p = 0;
                let expr = self.deser(&a.expr, &mut p, &k.vars, &k.lvars);
                (Cached { expr, num_mvars: a.num_mvars, lparams: a.lparams }, a.size)
            }),
            subtree_classes,
        ))
    }

    pub(crate) fn xcache_put(&mut self, k: XKey, v: &Option<Cached>) {
        self.xcache_put_sized(k, v, 1, u64::MAX);
    }

    pub(crate) fn xcache_put_sized(&mut self, k: XKey, v: &Option<Cached>, size: u32, subtree_classes: u64) {
        let result = match v {
            None => None,
            Some(c) => {
                // An answer mentioning a metavariable of the problem depends on how it is solved.
                if self.st.has_mvar(c.expr) {
                    return;
                }
                let mut toks = Vec::with_capacity(64);
                let mut vars = k.vars.clone();
                let mut lvars = k.lvars.clone();
                let (n, ln) = (vars.len(), lvars.len());
                // An answer mentioning variables the key does not determine is not reused.
                if self.ser(c.expr, &mut toks, &mut vars, &mut lvars, MAX_KEY_TOKENS).is_none() || vars.len() > n || lvars.len() > ln {
                    return;
                }
                Some(XAnswer { expr: toks, num_mvars: c.num_mvars, lparams: c.lparams.clone(), size })
            }
        };
        self.settle_answers();
        self.xcache.stores += 1;
        if self.xcache.finder.as_ref().is_none_or(|finder| !Rc::ptr_eq(finder, &self.found)) {
            self.xcache.seal(self.answer_branch);
            self.xcache.finder = Some(self.found.clone());
        }
        self.xcache_store_seq += 1;
        let answer = Answer { result, subtree_classes, consts: self.env.len() as u32, stored: self.xcache_store_seq };
        self.xcache.open.insert(k.toks, answer);
    }

    pub(super) fn answer_settings(&self) -> AnswerSettings {
        AnswerSettings {
            registrations: self.info.registrations, red: self.info.red.version(), hints: self.info.unification_hints.version(),
            scope: self.local.scope.clone(), hint_scope: self.unification_hint_scope.clone(), hint_overlay: self.hint_overlay.clone(),
        }
    }

    /// The answers found under `settings` that hold under those in force: the ones found while the environment had at
    /// most this many constants, `usize::MAX` for all of them and `None` for none.
    fn answers_hold(&self, settings: &AnswerSettings) -> Option<usize> {
        use crate::info::InstanceScopeAction::{Open, View};
        let same_overlay = match (&settings.hint_overlay, &self.hint_overlay) {
            (None, None) => true,
            (Some(old), Some(new)) => std::sync::Arc::ptr_eq(old, new),
            _ => false,
        };
        if settings.registrations != self.info.registrations || settings.hints != self.info.unification_hints.version()
            || !same_overlay || !self.same_hint_scope(&settings.hint_scope, &self.unification_hint_scope)
        {
            return None;
        }
        // Local instances and erasures are no change to the extension.
        let extension = |event: &&crate::info::InstanceScopeEvent| match &event.action {
            Open(namespace) => self.local.has_scoped_imports(namespace) || self.xcache.has_scoped(namespace),
            View(_) => true,
            _ => false,
        };
        if !std::sync::Arc::ptr_eq(&settings.scope, &self.local.scope)
            && !settings.scope.iter().filter(extension).eq(self.local.scope.iter().filter(extension))
        {
            return None;
        }
        // `checkDeclChangeLog`: an answer holds after changes about constants added since it was found.
        let (mut version, mut constants) = (self.info.red.version(), usize::MAX);
        while version != settings.red {
            let &(before, first) = self.red_changes.get(&version)?;
            constants = constants.min(first as usize);
            version = before;
        }
        Some(constants)
    }

    /// Every use of the answers starts here: the ones that do not hold under the settings in force leave.
    pub(super) fn settle_answers(&mut self) {
        let held = self.xcache.settings.as_ref().map(|settings| self.answers_hold(settings));
        match held {
            Some(Some(usize::MAX)) => {
                // The same scope in the allocation in force, which the next read compares by address.
                let settings = self.xcache.settings.as_mut().expect("the answers' settings");
                if !std::sync::Arc::ptr_eq(&settings.scope, &self.local.scope) { settings.scope.clone_from(&self.local.scope); }
                if !std::sync::Arc::ptr_eq(&settings.hint_scope, &self.unification_hint_scope) {
                    settings.hint_scope.clone_from(&self.unification_hint_scope);
                }
                return;
            }
            Some(Some(constants)) => self.xcache.keep_older_than(constants),
            Some(None) => self.xcache.clear_answers(),
            None => debug_assert!(self.xcache.open.is_empty() && self.xcache.sealed.is_empty()),
        }
        self.xcache.settings = Some(self.answer_settings());
    }

    /// The reducibility statuses of `changed` made the version in force from `before`.
    pub(crate) fn note_reducibility_changes(&mut self, before: u64, changed: &[Name]) {
        let version = self.info.red.version();
        if version == before { return; }
        let first = changed.iter().map(|&name| self.env.index_of(name).unwrap_or(self.env.len())).min().unwrap_or(self.env.len());
        self.red_changes.insert(version, (before, first as u32));
    }

    /// Lean keeps a persistent instance answer in the environment (`Environment.synthCache`). An asynchronous proof
    /// starts from the answers of its signature's environment, and the answers it finds end with its branch.
    pub(crate) fn begin_answer_branch(&mut self) -> AnswerBranch {
        self.sync_reducibility();
        self.settle_answers();
        self.xcache.seal(self.answer_branch);
        let stored = self.xcache_store_seq;
        AnswerBranch {
            sealed: self.xcache.sealed.clone(), settings: self.answer_settings(), stored, consts: self.env.len(),
            outer: self.answer_branch.replace(stored), header: self.synth.take_declaration(),
        }
    }

    pub(crate) fn publish_answers(&mut self) -> Answers {
        self.settle_answers();
        self.xcache.seal(self.answer_branch);
        Answers { sealed: self.xcache.sealed.clone(), settings: self.xcache.settings.clone(), stored: self.xcache_store_seq }
    }

    /// The engine of a proof's own runtime has found no answers yet.
    pub(crate) fn install_answers(&mut self, answers: Answers) {
        assert!(self.xcache.open.is_empty() && self.xcache.sealed.is_empty(), "a proof starts from its signature's answers");
        self.xcache.sealed = answers.sealed;
        self.xcache.settings = answers.settings;
        // A checkpoint keeps the answers written before it by their numbers. The proof's own follow its signature's.
        self.xcache_store_seq = self.xcache_store_seq.max(answers.stored);
    }

    /// The answers are the signature's again, whatever the proof did to its own.
    pub(crate) fn end_answer_branch(&mut self, saved: AnswerBranch) {
        self.answer_branch = saved.outer;
        self.sync_reducibility();
        // The header's own answers are for the rest of its declaration, unless a change to what they depend on stays.
        if self.answers_hold(&saved.settings).is_some_and(|constants| constants >= saved.consts) {
            self.synth.restore_declaration(saved.header);
        } else {
            self.synth.clear_declaration();
        }
        if self.xcache_store_seq != saved.stored {
            // A number of its own ends the range, so that a branch around it that writes nothing more ends later.
            self.xcache_store_seq += 1;
            while self.ended_answers.last().is_some_and(|&(start, _)| start >= saved.stored) { self.ended_answers.pop(); }
            self.ended_answers.push((saved.stored, self.xcache_store_seq));
        }
        let c = &mut self.xcache;
        crate::shared::clear_map(&mut c.open);
        c.finder = None;
        c.sealed = saved.sealed;
        c.settings = Some(saved.settings);
        c.checked = self.xcache_store_seq;
    }

    /// Answer from cache `xcache` again, which an environment kept while another was selected. A branch can have ended
    /// since then: its answers leave, wherever the cache was kept.
    pub(crate) fn resume_xcache(&mut self, mut xcache: XCache) {
        let ended = &self.ended_answers[self.ended_answers.partition_point(|&(_, end)| end <= xcache.checked)..];
        if let Some(&(_, last)) = ended.last() {
            xcache.retain(|answer| {
                ended.get(ended.partition_point(|&(_, end)| end < answer.stored)).is_none_or(|&(start, _)| answer.stored <= start)
            });
            xcache.checked = last;
        }
        self.xcache = xcache;
    }

    #[inline]
    pub(crate) fn xcache_len(&self) -> usize {
        self.xcache.open.len() + self.xcache.sealed.len()
    }

    /// `e` in a key: its shape, then the numbers in `vars` and `lvars` of its variables and universe metavariables
    /// (adding those not there); `None` where `ser` gives `None` for the tree, its size limit counting the `extra`
    /// tokens of the trees written before it.
    fn ser_key(&mut self, e: Expr, out: &mut Vec<u32>, vars: &mut Vec<(bool, u32)>, lvars: &mut Vec<u32>, extra: &mut i64, alpha: bool) -> Option<()> {
        let s = self.shape(e, alpha)?.0;
        // `ser` refuses a subterm it starts past the limit: the last one starts last.
        if out.len() as i64 + *extra + s.last as i64 > MAX_KEY_TOKENS as i64 {
            return None;
        }
        let len = s.len;
        let start = out.len();
        out.push(SHAPE);
        out.extend(id_toks(s.id));
        for &v in s.vars.iter().flat_map(|v| v.iter()) {
            out.push(number(vars, v));
        }
        for &u in s.lvars.iter().flat_map(|v| v.iter()) {
            out.push(number(lvars, u));
        }
        *extra += len as i64 - (out.len() - start) as i64;
        Some(())
    }

    /// The shape of `e` (see `Shaped`), and whether it is the same under every assignment of the universe
    /// metavariables now unassigned (the tree instantiates them); `None` where `ser` gives `None`.
    fn shape(&mut self, e: Expr, alpha: bool) -> Option<(Shaped, bool)> {
        let slot = alpha as usize;
        match self.xcache.shaped[slot].get(&e) {
            Some(None) => return None,
            Some(Some(s)) if s.lvars.iter().flat_map(|v| v.iter()).all(|&u| self.lassign[u as usize].is_none()) => {
                return Some((s.clone(), true));
            }
            _ => {}
        }
        let r = self.shape_of(e, alpha);
        match &r {
            None => {
                self.xcache.shaped[slot].insert(e, None);
            }
            Some((s, true)) => {
                self.xcache.shaped[slot].insert(e, Some(s.clone()));
            }
            Some((_, false)) => {}
        }
        r
    }

    fn shape_of(&mut self, e: Expr, alpha: bool) -> Option<(Shaped, bool)> {
        let mut toks = std::mem::take(&mut self.xcache.shape_toks);
        toks.clear();
        let leaf = |toks: Vec<u32>, vars: Option<Rc<[(bool, u32)]>>, lvars: Option<Rc<[u32]>>, clean: bool, me: &mut Self| {
            let (id, len) = (shape_id(&toks), toks.len() as u64);
            me.xcache.shape_toks = toks;
            Some((Shaped { id, len, last: 0, vars, lvars }, clean))
        };
        if self.st.ex.is_before_checkpoint(e) && !self.st.ex.has_fvar(e) && !self.st.ex.has_any_mvar(e) && (!alpha || !self.expr_has_binder(e)) {
            toks.extend([14, e.0]);
            return leaf(toks, None, None, true, self);
        }
        let (tag, fields, kids): (u32, [u32; 2], smallvec::SmallVec<[Expr; 3]>) = match self.st.get(e) {
            E::BVar(i) => {
                toks.extend([0, i]);
                return leaf(toks, None, None, true, self);
            }
            E::FVar(i) if i >= TC_FVAR_BASE - 1 => {
                toks.extend([13, i]);
                return leaf(toks, None, None, true, self);
            }
            E::FVar(i) => {
                let i = if self.st.fvar_alias.is_empty() { i } else { self.st.fvar_root(i) };
                toks.extend([1, 0]);
                return leaf(toks, Some(Rc::from([(true, i)])), None, true, self);
            }
            E::MVar(i) => {
                toks.extend([2, 0]);
                return leaf(toks, Some(Rc::from([(false, i)])), None, true, self);
            }
            E::Nat(k) => {
                toks.extend([9, k as u32, (k >> 32) as u32]);
                return leaf(toks, None, None, true, self);
            }
            E::Sort(l) => {
                toks.push(3);
                let mut lv = Vec::new();
                let clean = self.shape_level(l, &mut toks, &mut lv);
                return leaf(toks, None, (!lv.is_empty()).then(|| lv.into()), clean, self);
            }
            E::Const(n, us) => {
                let k = self.st.lv.list_get(us).len();
                toks.extend([4, n.0, k as u32]);
                let mut lv = Vec::new();
                let mut clean = true;
                for i in 0..k {
                    let l = self.st.lv.list_get(us)[i];
                    clean &= self.shape_level(l, &mut toks, &mut lv);
                }
                return leaf(toks, None, (!lv.is_empty()).then(|| lv.into()), clean, self);
            }
            E::App(f, a) => (5, [0; 2], smallvec::smallvec![f, a]),
            E::Lam(x, bi, t, b) => (6, if alpha { [0, 0] } else { [x.0, bi_code(bi)] }, smallvec::smallvec![t, b]),
            E::Pi(x, bi, t, b) => (7, if alpha { [0, 0] } else { [x.0, bi_code(bi)] }, smallvec::smallvec![t, b]),
            E::Let(x, t, v, b, nd) => (8, if alpha { [0, nd as u32] } else { [x.0, nd as u32] }, smallvec::smallvec![t, v, b]),
            E::Proj(s, i, x) if let Some(i) = i.small() => (12, [s.0, i], smallvec::smallvec![x]),
            E::Proj(..) | E::BigNat(_) | E::Str(_) | E::MData(..) => {
                self.xcache.shape_toks = toks;
                return None;
            }
        };
        self.xcache.shape_toks = toks;
        let mut shaped: smallvec::SmallVec<[Shaped; 3]> = smallvec::SmallVec::new();
        let mut clean = true;
        for &k in &kids {
            let (s, c) = self.shape(k, alpha)?;
            clean &= c;
            shaped.push(s);
        }
        let mut toks = std::mem::take(&mut self.xcache.shape_toks);
        toks.clear();
        toks.push(tag);
        let head = if tag == 5 { 1 } else { 3 };
        toks.extend_from_slice(&fields[..head - 1]);
        let (mut len, mut last) = (head as u64, 0);
        for (j, s) in shaped.iter().enumerate() {
            toks.extend(id_toks(s.id));
            if j + 1 == shaped.len() {
                last = len + s.last;
            }
            len += s.len;
        }
        // The first subterm's variables are the term's first; each later one's are numbered in the term's.
        let vars = merge(&shaped, &mut toks, |s| &s.vars);
        let lvars = merge(&shaped, &mut toks, |s| &s.lvars);
        let id = shape_id(&toks);
        self.xcache.shape_toks = toks;
        Some((Shaped { id, len, last, vars, lvars }, clean))
    }

    /// The tokens `ser_level` writes for `l` into `out`, its metavariables numbered in `lvars`, and whether
    /// instantiating it changed nothing.
    fn shape_level(&mut self, l: Level, out: &mut Vec<u32>, lvars: &mut Vec<u32>) -> bool {
        let i = self.instantiate_level(l);
        self.ser_level_go(i, out, lvars);
        i == l
    }

    /// `e` as tokens, with variables numbered by first occurrence in `vars`, and terms made before the
    /// declarations by their ids; `None` for universe metavariables, and strings and large literals of the
    /// declaration.
    pub(super) fn ser(&mut self, e: Expr, out: &mut Vec<u32>, vars: &mut Vec<(bool, u32)>, lvars: &mut Vec<u32>, max: usize) -> Option<()> {
        // A key written as a tree can be exponentially larger than its term (shared subterms, such as the let values
        // of a well-founded definition's unfolding, are written each time): past `max` tokens the problem is not
        // shared.
        if out.len() > max {
            return None;
        }
        let var = |fv: bool, i: u32, vars: &mut Vec<(bool, u32)>| match vars.iter().position(|&v| v == (fv, i)) {
            Some(k) => k as u32,
            None => {
                vars.push((fv, i));
                vars.len() as u32 - 1
            }
        };
        // A term made before the declarations is the only term of its shape, as the store is hash-consed. A
        // persisted term is written by its shape, which it had before it was persisted.
        if self.st.ex.is_before_checkpoint(e) && !self.st.ex.has_fvar(e) && !self.st.ex.has_any_mvar(e) {
            out.extend([14, e.0]);
            return Some(());
        }
        match self.st.get(e) {
            E::BVar(i) => out.extend([0, i]),
            E::FVar(i) if i >= TC_FVAR_BASE - 1 => out.extend([13, i]),
            E::FVar(i) => {
                let i = if self.st.fvar_alias.is_empty() { i } else { self.st.fvar_root(i) };
                let k = var(true, i, vars);
                out.extend([1, k]);
            }
            E::MVar(i) => {
                let k = var(false, i, vars);
                out.extend([2, k]);
            }
            E::Sort(l) => {
                out.push(3);
                self.ser_level(l, out, lvars)?;
            }
            E::Const(n, us) => {
                let k = self.st.lv.list_get(us).len();
                out.extend([4, n.0, k as u32]);
                for i in 0..k {
                    let l = self.st.lv.list_get(us)[i];
                    self.ser_level(l, out, lvars)?;
                }
            }
            E::App(f, a) => {
                out.push(5);
                self.ser(f, out, vars, lvars, max)?;
                self.ser(a, out, vars, lvars, max)?;
            }
            E::Lam(x, bi, t, b) | E::Pi(x, bi, t, b) => {
                out.extend([if matches!(self.st.get(e), E::Lam(..)) { 6 } else { 7 }, x.0, bi_code(bi)]);
                self.ser(t, out, vars, lvars, max)?;
                self.ser(b, out, vars, lvars, max)?;
            }
            E::Let(x, t, v, b, nd) => {
                out.extend([8, x.0, nd as u32]);
                self.ser(t, out, vars, lvars, max)?;
                self.ser(v, out, vars, lvars, max)?;
                self.ser(b, out, vars, lvars, max)?;
            }
            E::Nat(k) => out.extend([9, k as u32, (k >> 32) as u32]),
            E::Proj(s, i, x) => {
                out.extend([12, s.0, i.small()?]);
                self.ser(x, out, vars, lvars, max)?;
            }
            E::BigNat(_) | E::Str(_) | E::MData(..) => return None,
        }
        Some(())
    }
    fn ser_level(&mut self, l: Level, out: &mut Vec<u32>, lvars: &mut Vec<u32>) -> Option<()> {
        let l = self.instantiate_level(l);
        self.ser_level_go(l, out, lvars);
        Some(())
    }
    fn ser_level_go(&self, l: Level, out: &mut Vec<u32>, lvars: &mut Vec<u32>) {
        match self.st.lv.get(l) {
            LNode::Zero => out.push(0),
            LNode::Succ(a) => {
                out.push(1);
                self.ser_level_go(a, out, lvars);
            }
            LNode::Max(a, b) | LNode::IMax(a, b) => {
                out.push(if matches!(self.st.lv.get(l), LNode::Max(..)) { 2 } else { 3 });
                self.ser_level_go(a, out, lvars);
                self.ser_level_go(b, out, lvars);
            }
            LNode::Param(n) => out.extend([4, n.0]),
            LNode::MVar(i) => {
                let k = match lvars.iter().position(|&u| u == i) {
                    Some(k) => k,
                    None => {
                        lvars.push(i);
                        lvars.len() - 1
                    }
                };
                out.extend([5, k as u32]);
            }
        }
    }

    fn deser(&mut self, t: &[u32], p: &mut usize, vars: &[(bool, u32)], lvars: &[u32]) -> Expr {
        let tag = t[*p];
        *p += 1;
        let next = |p: &mut usize| {
            let x = t[*p];
            *p += 1;
            x
        };
        match tag {
            0 => {
                let i = next(p);
                self.st.bvar(i)
            }
            1 | 2 => {
                let (fv, i) = vars[next(p) as usize];
                if fv { self.st.fvar(i) } else { self.st.mvar(i) }
            }
            13 => {
                let i = next(p);
                self.st.fvar(i)
            }
            14 => Expr(next(p)),
            3 => {
                let l = self.deser_level(t, p, lvars);
                self.st.sort(l)
            }
            4 => {
                let n = Name(next(p));
                let k = next(p) as usize;
                let ls: Vec<Level> = (0..k).map(|_| self.deser_level(t, p, lvars)).collect();
                self.st.cnst(n, &ls)
            }
            5 => {
                let f = self.deser(t, p, vars, lvars);
                let a = self.deser(t, p, vars, lvars);
                self.st.app(f, a)
            }
            6 | 7 => {
                let x = Name(next(p));
                let bi = BI::of_code(next(p) as u8);
                let ty = self.deser(t, p, vars, lvars);
                let b = self.deser(t, p, vars, lvars);
                if tag == 6 { self.st.lam(x, bi, ty, b) } else { self.st.pi(x, bi, ty, b) }
            }
            8 => {
                let x = Name(next(p));
                let nd = next(p) != 0;
                let ty = self.deser(t, p, vars, lvars);
                let v = self.deser(t, p, vars, lvars);
                let b = self.deser(t, p, vars, lvars);
                self.st.mk(E::Let(x, ty, v, b, nd))
            }
            9 => {
                let lo = next(p) as u64;
                let hi = next(p) as u64;
                self.st.nat_lit(lo | hi << 32)
            }
            12 => {
                let s = Name(next(p));
                let i = next(p);
                let x = self.deser(t, p, vars, lvars);
                self.st.proj(s, i, x)
            }
            _ => unreachable!("instance cache: bad token"),
        }
    }
    fn deser_level(&mut self, t: &[u32], p: &mut usize, lvars: &[u32]) -> Level {
        let tag = t[*p];
        *p += 1;
        match tag {
            0 => Level(0),
            1 => {
                let a = self.deser_level(t, p, lvars);
                self.st.lv.succ(a)
            }
            2 | 3 => {
                let a = self.deser_level(t, p, lvars);
                let b = self.deser_level(t, p, lvars);
                if tag == 2 { self.st.lv.max_raw(a, b) } else { self.st.lv.imax_raw(a, b) }
            }
            4 => {
                let n = Name(t[*p]);
                *p += 1;
                self.st.lv.param(n)
            }
            _ => {
                let u = lvars[t[*p] as usize];
                *p += 1;
                self.st.lv.mvar(u)
            }
        }
    }
}

/// The number of `v` in `vars`, adding it when it is not there.
fn number<T: PartialEq + Copy>(vars: &mut Vec<T>, v: T) -> u32 {
    match vars.iter().position(|&w| w == v) {
        Some(k) => k as u32,
        None => {
            vars.push(v);
            vars.len() as u32 - 1
        }
    }
}

/// The variables of a term whose subterms have `shaped`'s (by `of`), first occurrence first, writing into `toks`
/// the numbers of each subterm's but the first's.
fn merge<T: PartialEq + Copy>(shaped: &[Shaped], toks: &mut Vec<u32>, of: impl Fn(&Shaped) -> &Option<Rc<[T]>>) -> Option<Rc<[T]>> {
    let first = of(&shaped[0]).clone();
    let mut grown: Option<Vec<T>> = None;
    for s in &shaped[1..] {
        for &v in of(s).iter().flat_map(|v| v.iter()) {
            let have = grown.as_deref().or(first.as_deref()).unwrap_or(&[]);
            match have.iter().position(|&w| w == v) {
                Some(k) => toks.push(k as u32),
                None => {
                    let g = grown.get_or_insert_with(|| first.as_deref().unwrap_or(&[]).to_vec());
                    g.push(v);
                    toks.push(g.len() as u32 - 1);
                }
            }
        }
    }
    match grown {
        Some(g) => Some(g.into()),
        None => first,
    }
}

fn bi_code(bi: BI) -> u32 {
    bi.code() as u32
}

impl XCache {
    pub(crate) fn freeze_for_lane(&mut self) {
        self.inst_prefixes.freeze_for_lane();
        self.scoped.freeze_for_lane();
    }
    /// Drop answers written after the checkpoint, including replacements of older entries.
    pub(crate) fn keep_stored_by(&mut self, stored: u64) {
        self.retain(|answer| answer.stored <= stored);
    }
    pub(super) fn registrations(&self) -> Registrations {
        Registrations { inst_prefixes: self.inst_prefixes.clone(), scoped: self.scoped.clone() }
    }
    pub(crate) fn environment(&self) -> Self {
        XCache { checked: self.checked, ..self.registrations().cache() }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Const, Env, Kind, Store};

    #[test]
    fn instance_cache_key_preserves_relative_universe_order() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let class = m.n("Class");
        let u = m.new_lmvar();
        let v = m.new_lmvar();
        let forward = m.st.cnst(class, &[u, v]);
        let reversed = m.st.cnst(class, &[v, u]);
        let u = m.new_lmvar();
        let v = m.new_lmvar();
        let fresh = m.st.cnst(class, &[u, v]);

        let forward = m.xkey(forward, &[], false).unwrap();
        let reversed = m.xkey(reversed, &[], false).unwrap();
        let fresh = m.xkey(fresh, &[], false).unwrap();
        assert_ne!(forward.toks, reversed.toks);
        assert_eq!(forward.toks, fresh.toks);
    }

    #[test]
    fn answers_of_a_proof_end_with_its_branch() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let key = |m: &mut Meta, class: &str| {
            let class = m.n(class);
            let goal = m.st.cnst(class, &[]);
            m.xkey(goal, &[], true).unwrap()
        };
        let store = |m: &mut Meta, class: &str| {
            let k = key(m, class);
            m.xcache_put(k, &None);
        };
        let known = |m: &mut Meta, k: &XKey| m.xcache_get(k).is_some();
        let (header, proof, nested) = (key(&mut m, "Header"), key(&mut m, "Proof"), key(&mut m, "Nested"));
        store(&mut m, "Header");
        let outer = m.begin_answer_branch();
        assert!(known(&mut m, &header));
        store(&mut m, "Proof");
        let inner = m.begin_answer_branch();
        assert!(known(&mut m, &proof));
        store(&mut m, "Nested");
        // An answer found again replaces the inherited one on this branch alone.
        store(&mut m, "Header");
        m.end_answer_branch(inner);
        assert!(known(&mut m, &header) && known(&mut m, &proof) && !known(&mut m, &nested));
        m.end_answer_branch(outer);
        assert!(known(&mut m, &header) && !known(&mut m, &proof));

        // A proof that changes the instances clears the answers. Those it finds afterwards leave too.
        let branch = m.begin_answer_branch();
        m.xcache.clear_answers();
        let late = key(&mut m, "Late");
        store(&mut m, "Late");
        assert!(known(&mut m, &late));
        m.end_answer_branch(branch);
        assert!(!known(&mut m, &late));
    }

    /// A key names shapes by their contents, whatever other keys its cache has written.
    #[test]
    fn published_answers_are_found_by_another_runtime() {
        let build = |m: &mut Meta, extra: bool| {
            let names: Vec<_> = ["Class", "f", "x", "y", "inst"].iter().map(|n| m.n(n)).collect();
            let prop = m.st.prop();
            if extra {
                let other = m.st.cnst(names[4], &[]);
                let other = m.st.app(other, prop);
                m.xkey(other, &[], true).unwrap();
            }
            let (class, f) = (m.st.cnst(names[0], &[]), m.st.cnst(names[1], &[]));
            let body = m.st.app(f, prop);
            let arg = m.st.lam(names[if extra { 3 } else { 2 }], BI::Default, prop, body);
            let goal = m.st.app(class, arg);
            (goal, m.st.cnst(names[4], &[]))
        };
        let mut owner = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let (goal, inst) = build(&mut owner, false);
        let key = owner.xkey(goal, &[], true).unwrap();
        owner.xcache_put(key, &Some(Cached { expr: inst, num_mvars: 0, lparams: Vec::new() }));
        let answers = owner.publish_answers();
        let info = owner.info.clone();
        let found = std::thread::spawn(move || {
            let mut reader = Meta::new(Store::empty(), Env::new(Vec::new()), info);
            // The goal differs in a binder name alone, which stock's cache ignores.
            let (goal, inst) = build(&mut reader, true);
            reader.xcache.clear_answers();
            reader.install_answers(answers);
            let known = |m: &mut Meta, goal| {
                let key = m.xkey(goal, &[], true).unwrap();
                m.xcache_get(&key).map(|answer| answer.unwrap().expr)
            };
            assert_eq!(known(&mut reader, goal), Some(inst));
            // The proof goes back to a point after its signature: the answers it had there stay.
            let saved = reader.environment_checkpoint();
            let late = reader.n("Late");
            let late = reader.st.cnst(late, &[]);
            let key = reader.xkey(late, &[], true).unwrap();
            reader.xcache_put(key, &Some(Cached { expr: inst, num_mvars: 0, lparams: Vec::new() }));
            assert_eq!(known(&mut reader, late), Some(inst));
            reader.entries_changed();
            assert!(reader.restore_environment(&saved));
            assert_eq!(known(&mut reader, late), None);
            known(&mut reader, goal) == Some(inst)
        });
        assert!(found.join().unwrap());
    }

    /// A layer the proof opens keeps the cache from before its first change, for the environments outside it, and so
    /// does a checkpoint taken there. Going back to one after the proof gives the signature's answers, also where the
    /// proof found another for its problem.
    #[test]
    fn answers_of_a_proof_leave_the_caches_its_layers_keep() {
        for checkpoint in [false, true] { check_layers_after_proof(checkpoint); }
    }

    fn check_layers_after_proof(checkpoint: bool) {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let module = m.n("Module");
        let mut modules = crate::modules::Modules::empty();
        modules.add_module(module, &[], true);
        m.modules = Some(modules);
        m.enter_module_for_restore(module, true);
        let [first, second] = ["first", "second"].map(|n| { let n = m.n(n); m.st.cnst(n, &[]) });
        let key = |m: &mut Meta, class: &str| {
            let class = m.n(class);
            let goal = m.st.cnst(class, &[]);
            m.xkey(goal, &[], true).unwrap()
        };
        let store = |m: &mut Meta, class: &str, expr| {
            let k = key(m, class);
            m.xcache_put(k, &Some(Cached { expr, num_mvars: 0, lparams: Vec::new() }));
        };
        let known = |m: &mut Meta, class: &str| {
            let k = key(m, class);
            m.xcache_get(&k).map(|answer| answer.unwrap().expr)
        };
        store(&mut m, "Header", first);
        let branch = m.begin_answer_branch();
        store(&mut m, "Header", second);
        store(&mut m, "Proof", first);
        // The proof's next declaration, whose answers are written after the ones above are sealed.
        m.found = Default::default();
        store(&mut m, "Nested", first);
        let outer = m.enter_record_layer(1);
        let aux = m.n("aux");
        m.add_held_entry(&crate::record::Record::Reducibility { name: aux, status: "reducible".into(), scope: None });
        store(&mut m, "Layer", first);
        m.leave_record_layer(outer);
        let saved = checkpoint.then(|| m.environment_checkpoint());
        m.end_answer_branch(branch);
        if let Some(saved) = saved { m.restore_environment(&saved); }
        let gone = |m: &mut Meta| {
            for class in ["Proof", "Nested", "Layer"] { assert_eq!(known(m, class), None, "{class}"); }
            assert_ne!(known(m, "Header"), Some(second));
        };
        gone(&mut m);
        assert!(m.select_record_layers(&|layer| (layer == 1).then_some(false)));
        gone(&mut m);
        // The checkpoint's journal can have lost the cache with a copy: the answer is then searched again.
        assert!(checkpoint || known(&mut m, "Header") == Some(first));
    }

    /// An answer can carry the binder names of the goal it was found for. A header's stay with the header.
    #[test]
    fn a_proof_starts_without_its_headers_own_answers() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let prop = m.st.prop();
        let class = m.n("Class");
        let class = m.st.cnst(class, &[]);
        let body = m.st.bvar(0);
        let [header, proof] = ["header", "proof"].map(|x| {
            let x = m.n(x);
            let f = m.st.lam(x, BI::Default, prop, body);
            m.st.app(class, f)
        });
        assert_eq!(m.table_key(header), m.table_key(proof));
        let representative = m.table_key(proof);
        let branch = m.begin_answer_branch();
        assert!(m.synth.cache.is_empty());
        let own = m.table_key(proof);
        assert_eq!(m.table_key(header), own);
        assert_ne!(own, representative);
        m.end_answer_branch(branch);
        assert_eq!(m.table_key(proof), representative);
    }

    /// `open Classes in` drops the persistent answers, and so does its end. A proof's stay dropped on its own branch.
    #[test]
    fn a_scope_opened_in_a_proof_keeps_the_answers_from_before_it() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let class = m.n("Class");
        let goal = m.st.cnst(class, &[]);
        let known = |m: &mut Meta| { let k = m.xkey(goal, &[], true).unwrap(); m.xcache_get(&k).is_some() };
        let k = m.xkey(goal, &[], true).unwrap();
        m.xcache_put(k, &None);
        for closes in [true, false] {
            let branch = m.begin_answer_branch();
            assert!(known(&mut m));
            let outer = m.local.scope.clone();
            let ns = m.n("Classes");
            m.xcache.scoped.insert(ns);
            m.set_scope(&[ns], &[], &[]);
            assert!(!known(&mut m));
            if closes { m.set_instance_scope(&outer); }
            m.end_answer_branch(branch);
            assert_eq!(known(&mut m), closes);
        }
    }

    /// An environment with class `Class` and its instances `first` and `second`, each in a layer of its own.
    fn two_layers() -> (Meta, Expr, [Name; 2]) {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let module = m.n("Module");
        let mut modules = crate::modules::Modules::empty();
        modules.add_module(module, &[], true);
        m.modules = Some(modules);
        m.enter_module(module);
        let class = m.n("Class");
        let prop = m.st.prop();
        let axiom = |name, ty| Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false };
        m.add_const(axiom(class, prop), crate::modules::Exported::AsIs);
        m.info.classes.insert(class, Default::default());
        let goal = m.st.cnst(class, &[]);
        let names = ["first", "second"].map(|name| m.n(name));
        for (layer, name) in (1..).zip(names) {
            m.add_const(axiom(name, goal), crate::modules::Exported::AsIs);
            let outer = m.enter_record_layer(layer);
            m.add_held_entry(&crate::record::Record::Instance {
                name, class: Some(class), priority: 1000u32.into(), scope: None, synth_order: vec![], keys: vec!["const:Class:0".into()],
            });
            m.leave_record_layer(outer);
        }
        (m, goal, names)
    }

    fn instance(m: &mut Meta, goal: Expr) -> Name {
        let answer = m.synth_instance(goal).unwrap().unwrap();
        m.st.const_name(answer).unwrap()
    }

    fn select(m: &mut Meta, only: u32) { assert!(m.select_record_layers(&|layer| Some(layer == only))); }

    fn put_none(m: &mut Meta, goal: Expr) { let k = m.xkey(goal, &[], true).unwrap(); m.xcache_put(k, &None); }

    fn has_answer(m: &mut Meta, goal: Expr) -> bool { let k = m.xkey(goal, &[], true).unwrap(); m.xcache_get(&k).is_some() }

    /// As many registrations are not the same ones.
    #[test]
    fn an_answer_holds_for_its_own_registrations() {
        let (mut m, goal, [first, second]) = two_layers();
        for _ in 0..2 {
            select(&mut m, 1);
            assert_eq!(instance(&mut m, goal), first);
            let branch = m.begin_answer_branch();
            select(&mut m, 2);
            assert_eq!(instance(&mut m, goal), second);
            m.end_answer_branch(branch);
            assert_eq!(instance(&mut m, goal), second);
        }
        for warm in [false, true] {
            select(&mut m, 1);
            if warm { assert_eq!(instance(&mut m, goal), first); }
            let entries = m.save_entries();
            let saved = m.environment_checkpoint();
            select(&mut m, 2);
            assert_eq!(instance(&mut m, goal), second);
            let other = m.environment_checkpoint();
            for _ in 0..2 {
                m.restore_environment(&saved);
                assert_eq!(instance(&mut m, goal), first);
                m.restore_environment(&other);
                assert_eq!(instance(&mut m, goal), second);
            }
            m.restore_entries(entries);
            assert_eq!(instance(&mut m, goal), first);
            m.restore_environment(&other);
        }
    }

    #[test]
    fn an_answer_holds_for_its_own_hint_overlay() {
        let (mut m, goal, _) = two_layers();
        put_none(&mut m, goal);
        let hint = m.n("hint");
        let view = crate::info::UnificationHintView { entries: vec![(hint, vec![])], active: vec![] };
        for leaves in [true, false] {
            let branch = m.begin_answer_branch();
            assert!(has_answer(&mut m, goal));
            m.enter_hint_overlay(&view);
            assert!(!has_answer(&mut m, goal));
            if leaves { m.restore_hint_overlay(None); }
            m.end_answer_branch(branch);
            assert_eq!(has_answer(&mut m, goal), leaves);
        }
    }

    /// A proof's auxiliary declarations and their statuses stay after it. The answers from before them hold.
    #[test]
    fn a_new_constants_reducibility_keeps_the_answers_from_before_it() {
        let (mut m, goal, _) = two_layers();
        m.sync_reducibility();
        put_none(&mut m, goal);
        m.synth.cache.insert((m.synth.view, vec![], goal, 0, m.synth_cache_flags()), None);
        for old in [false, true] {
            let branch = m.begin_answer_branch();
            let before = m.info.red.version();
            let name = if old { m.n("first") } else { m.n("aux") };
            if !old {
                m.add_const(Const { name, lparams: vec![], ty: goal, kind: Kind::Axiom, unsafe_: false }, crate::modules::Exported::AsIs);
            }
            m.info.red.insert(name, crate::info::Red::Reducible);
            crate::core::Core::note_aux_reducibility(&mut m, name, before);
            m.sync_reducibility();
            put_none(&mut m, goal);
            m.end_answer_branch(branch);
            assert_eq!(m.synth.cache.contains_key(&(m.synth.view, vec![], goal, 0, m.synth_cache_flags())), !old);
            assert_eq!(has_answer(&mut m, goal), !old);
            assert_eq!(m.xcache.settings.as_ref().unwrap().red, m.info.red.version());
        }
        // A change nothing recorded leaves none.
        put_none(&mut m, goal);
        let name = m.n("aux");
        m.info.red.insert(name, crate::info::Red::Irreducible);
        assert!(!has_answer(&mut m, goal));
    }

    /// The header's own answers are keyed by the instance view, which a scope opened and closed leaves changed.
    #[test]
    fn a_header_finds_its_own_answers_after_a_scope_in_its_proof() {
        let (mut m, goal, _) = two_layers();
        m.sync_reducibility();
        m.synth.cache.insert((m.synth.view, vec![], goal, 0, m.synth_cache_flags()), None);
        let branch = m.begin_answer_branch();
        let outer = m.local.scope.clone();
        let namespace = m.n("Classes");
        m.xcache.scoped.insert(namespace);
        m.set_scope(&[namespace], &[], &[]);
        m.set_instance_scope(&outer);
        m.end_answer_branch(branch);
        assert!(m.synth.cache.contains_key(&(m.synth.view, vec![], goal, 0, m.synth_cache_flags())));
    }

    /// A branch that ends inside another takes only its own answers from a cache kept since before it.
    #[test]
    fn a_kept_cache_loses_the_answers_of_every_branch_that_ended() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let store = |m: &mut Meta, class: &str| {
            let class = m.n(class);
            let goal = m.st.cnst(class, &[]);
            let k = m.xkey(goal, &[], true).unwrap();
            m.xcache_put(k, &None);
        };
        let known = |m: &mut Meta| ["Header", "Outer", "Inner", "After"].map(|class| {
            let class = m.n(class);
            let goal = m.st.cnst(class, &[]);
            let k = m.xkey(goal, &[], true).unwrap();
            m.xcache_get(&k).is_some()
        });
        store(&mut m, "Header");
        let outer = m.begin_answer_branch();
        store(&mut m, "Outer");
        let inner = m.begin_answer_branch();
        store(&mut m, "Inner");
        let kept = m.xcache.clone();
        m.end_answer_branch(inner);
        let between = m.xcache.clone();
        m.resume_xcache(kept.clone());
        assert_eq!(known(&mut m), [true, true, false, false]);
        m.end_answer_branch(outer);
        store(&mut m, "After");
        let after = m.xcache.clone();
        for (cache, expected) in [(kept, [true, false, false, false]), (between, [true, false, false, false]), (after, [true, false, false, true])] {
            m.resume_xcache(cache);
            assert_eq!(known(&mut m), expected);
        }
        assert_eq!(m.ended_answers.len(), 1);
    }

    /// A signature that cannot read an earlier answer finds its own. Its proof has that one, inline and elsewhere, and
    /// an answer the proof replaces it with leaves with the proof.
    #[test]
    fn a_proof_reads_the_answer_its_signature_found_again() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let [first, second, third] = ["first", "second", "third"].map(|n| { let n = m.n(n); m.st.cnst(n, &[]) });
        let class = m.n("Class");
        let goal = m.st.cnst(class, &[]);
        let store = |m: &mut Meta, expr| {
            let k = m.xkey(goal, &[], true).unwrap();
            m.xcache_put(k, &Some(Cached { expr, num_mvars: 0, lparams: Vec::new() }));
        };
        let known = |m: &mut Meta| {
            let k = m.xkey(goal, &[], true).unwrap();
            m.xcache_get(&k).map(|answer| answer.unwrap().expr)
        };
        let target = m.n("target");
        m.found.borrow_mut().names.insert(target);
        store(&mut m, first);
        m.found = Default::default();
        m.set_hidden_names(&[target]);
        assert_eq!(known(&mut m), None);
        store(&mut m, second);
        assert_eq!(known(&mut m), Some(second));
        let branch = m.begin_answer_branch();
        assert_eq!(known(&mut m), Some(second));
        for (declaration, answer) in [(0, third), (1, first), (2, third)] {
            m.found = Default::default();
            store(&mut m, answer);
            assert_eq!(known(&mut m), Some(answer), "{declaration}");
        }
        // What the proof drops, it drops on its own branch.
        m.xcache.clear_answers();
        m.end_answer_branch(branch);
        assert_eq!(known(&mut m), Some(second));
        let answers = m.publish_answers();
        m.xcache.clear_answers();
        m.install_answers(answers);
        assert_eq!(known(&mut m), Some(second));
        assert!(m.xcache.sealed.values().all(|sealed| sealed.replaced.is_none()));
    }

    #[test]
    fn instance_cache_answer_preserves_universe_nodes() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let class = m.n("Class");
        let instance = m.n("instance");
        let name = m.n("u");
        let u = m.st.lv.param(name);
        let one = m.st.lv.one();
        let succ_u = m.st.lv.succ(u);
        let max = m.st.lv.max_raw(one, succ_u);
        let imax = m.st.lv.imax_raw(one, succ_u);
        let goal = m.st.cnst(class, &[u]);
        let expr = m.st.cnst(instance, &[max, imax]);

        let key = m.xkey(goal, &[], true).unwrap();
        m.xcache_put(key, &Some(Cached { expr, num_mvars: 0, lparams: Vec::new() }));
        let key = m.xkey(goal, &[], true).unwrap();

        assert_eq!(m.xcache_get(&key).flatten().unwrap().expr, expr);
    }

    #[test]
    fn instance_cache_key_normalizes_fvar_aliases() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let (nc, nw, nwl, nwr, nil, nir) = (m.n("C"), m.n("W"), m.n("wl"), m.n("wr"), m.n("instL"), m.n("instR"));
        let cls = m.st.cnst(nc, &[]);
        let ty_w = m.st.cnst(nw, &[]);
        // Root variables wl_root, wr_root, and cleaned-up aliases wl_cur, wr_cur in the active lctx.
        let wl_root = m.push_local(nwl, ty_w, None, BI::Default, false);
        let wr_root = m.push_local(nwr, ty_w, None, BI::Default, false);
        let wl_cur = m.push_local(nwl, ty_w, None, BI::Default, false);
        let wr_cur = m.push_local(nwr, ty_w, None, BI::Default, false);
        let E::FVar(wl_root_id) = m.st.get(wl_root) else { unreachable!() };
        let E::FVar(wr_root_id) = m.st.get(wr_root) else { unreachable!() };
        let E::FVar(wl_cur_id) = m.st.get(wl_cur) else { unreachable!() };
        let E::FVar(wr_cur_id) = m.st.get(wr_cur) else { unreachable!() };
        m.st.add_fvar_alias(wl_cur_id, wl_root_id);
        m.st.add_fvar_alias(wr_cur_id, wr_root_id);
        let c_wl_cur = m.st.app(cls, wl_cur);
        let c_wr_cur = m.st.app(cls, wr_cur);
        let inst_l = m.push_local(nil, c_wl_cur, None, BI::Inst, false);
        let inst_r = m.push_local(nir, c_wr_cur, None, BI::Inst, false);
        let E::FVar(inst_l_id) = m.st.get(inst_l) else { unreachable!() };
        let E::FVar(inst_r_id) = m.st.get(inst_r) else { unreachable!() };
        let insts = [inst_r_id, inst_l_id];

        // Query mentioning the root fvar `wl_root` must not collide with one mentioning `wr_root`,
        // and must match the query mentioning `wl_cur`.
        let q_wl_root = m.st.app(cls, wl_root);
        let q_wr_root = m.st.app(cls, wr_root);
        let q_wl_cur = m.st.app(cls, wl_cur);
        let k_wl_root = m.xkey(q_wl_root, &insts, false).unwrap();
        let k_wr_root = m.xkey(q_wr_root, &insts, false).unwrap();
        let k_wl_cur = m.xkey(q_wl_cur, &insts, false).unwrap();
        assert_eq!(k_wl_root.toks, k_wl_cur.toks);
        assert_ne!(k_wl_root.toks, k_wr_root.toks);
        m.xcache_put(k_wl_root, &Some(Cached { expr: inst_l, num_mvars: 0, lparams: Vec::new() }));
        assert!(m.xcache_get(&k_wr_root).is_none());
        assert_eq!(m.xcache_get(&k_wl_cur).flatten().unwrap().expr, inst_l);
    }

    /// A key writes a term by its shape: two terms' shapes compare as their trees do, after the same variables and
    /// with universe metavariables assigned since a shape was made.
    #[test]
    fn instance_cache_key_shapes_compare_like_trees() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let (f, g, x, s) = (m.n("f"), m.n("g"), m.n("x"), m.n("S"));
        let (u, v) = (m.new_lmvar(), m.new_lmvar());
        let lid = |m: &Meta, l: Level| match m.st.lv.get(l) {
            LNode::MVar(i) => i,
            _ => unreachable!(),
        };
        let (ui, vi) = (lid(&m, u), lid(&m, v));
        let zero = Level(0);
        let su = m.st.lv.succ(u);
        let ty = m.st.sort(u);
        let a = m.new_mvar(ty, super::super::MKind::Natural);
        let b = m.new_mvar(ty, super::super::MKind::Natural);
        let p = m.push_local(x, ty, None, BI::Default, false);
        let var = |m: &Meta, e: Expr| match m.st.get(e) {
            E::FVar(i) => (true, i),
            E::MVar(i) => (false, i),
            _ => unreachable!(),
        };
        let (av, bv, pv) = (var(&m, a), var(&m, b), var(&m, p));
        let fu = m.st.cnst(f, &[u]);
        let fv = m.st.cnst(f, &[v]);
        let f0 = m.st.cnst(f, &[zero]);
        let fuv = m.st.cnst(f, &[u, v]);
        let fvu = m.st.cnst(f, &[v, u]);
        let fsu = m.st.cnst(f, &[su]);
        let gc = m.st.cnst(g, &[]);
        let mut terms = vec![fu, fv, f0, fuv, fvu, fsu, ty, m.st.sort(v), m.st.sort(zero), a, b, p];
        for (h, y) in [(fu, a), (fu, b), (fv, a), (f0, a), (fu, p), (gc, a), (gc, b), (gc, p)] {
            let hy = m.st.app(h, y);
            terms.push(hy);
            for z in [a, b, p] {
                terms.push(m.st.app(hy, z));
            }
        }
        let gab = m.st.app(gc, a);
        let gab = m.st.app(gab, b);
        let gba = m.st.app(gc, b);
        let gba = m.st.app(gba, a);
        for t in [gab, gba] {
            for h in [fu, fv, gc] {
                let pair = m.st.app(h, t);
                terms.push(m.st.app(pair, t));
                terms.push(m.st.app(pair, a));
            }
        }
        let bvar = m.st.bvar(0);
        let body = m.st.app(fu, bvar);
        let body_a = m.st.app(body, a);
        for (t, b) in [(ty, body), (ty, body_a), (m.st.sort(v), body), (fv, body_a)] {
            terms.push(m.st.lam(x, BI::Default, t, b));
            terms.push(m.st.pi(x, BI::Implicit, t, b));
            terms.push(m.st.mk(E::Let(x, t, a, b, false)));
            terms.push(m.st.mk(E::Let(x, t, b, a, true)));
        }
        terms.push(m.st.proj(s, 0, gab));
        terms.push(m.st.proj(s, 1, gab));
        terms.push(m.st.proj(s, 0, gba));
        let starts: [(&[(bool, u32)], &[u32]); 4] = [(&[], &[]), (&[av], &[vi]), (&[pv, bv], &[]), (&[bv, av], &[ui])];
        let check = |m: &mut Meta| {
            for (vars0, lvars0) in starts {
                let mut trees = Vec::new();
                let mut keys = Vec::new();
                for &e in &terms {
                    let (mut t, mut vs, mut ls) = (vec![7], vars0.to_vec(), lvars0.to_vec());
                    m.ser(e, &mut t, &mut vs, &mut ls, MAX_KEY_TOKENS).unwrap();
                    let (mut k, mut kvs, mut kls, mut extra) = (vec![7], vars0.to_vec(), lvars0.to_vec(), 0);
                    m.ser_key(e, &mut k, &mut kvs, &mut kls, &mut extra, false).unwrap();
                    assert_eq!((&vs, &ls), (&kvs, &kls));
                    assert_eq!(t.len() as i64, k.len() as i64 + extra);
                    trees.push(t);
                    keys.push(k);
                }
                for i in 0..terms.len() {
                    for j in 0..terms.len() {
                        assert_eq!(trees[i] == trees[j], keys[i] == keys[j], "terms {i} and {j}");
                    }
                }
            }
        };
        check(&mut m);
        m.lassign.set(ui as usize, Some(zero));
        check(&mut m);
        m.lassign.set(ui as usize, None);
        check(&mut m);
    }
}

#[cfg(test)]
mod invalidation_tests {
    use super::{Answer, XCache};

    #[test]
    fn a_reducibility_change_keeps_the_answers_found_before_its_constant_existed() {
        let mut c = XCache::default();
        let add = |c: &mut XCache, key: u32, consts: u32| {
            c.finder.get_or_insert_default();
            c.open.insert(vec![key], Answer { result: None, subtree_classes: 0, consts, stored: 0 });
        };
        for (key, consts) in [(1, 5), (2, 7), (3, 10)] { add(&mut c, key, consts); }
        c.seal(None);
        for (key, consts) in [(4, 6), (5, 11)] { add(&mut c, key, consts); }
        c.keep_older_than(7);
        let mut kept: Vec<u32> = c.sealed.keys().map(|k| k[0]).chain(c.open.keys().map(|k| k[0])).collect();
        kept.sort();
        assert_eq!(kept, [1, 2, 4]);
    }
    #[test]
    fn xcache_clear_answers_releases_oversized_tables() {
        let mut c = XCache::default();
        c.open.reserve(10_000);
        c.shaped[1].reserve(20_000);
        c.clear_answers();
        assert_eq!(c.open.capacity(), 0);
        assert_eq!(c.shaped[1].capacity(), 0);
    }

}
