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
//! The key assumes a fixed environment, as in the benchmark, where every declaration is elaborated against the
//! same snapshot. Where the environment grows, as when a file declares instances or changes reducibility,
//! entries must be keyed by, or cleared on, every change to the instances and the reducibility of constants.
use super::Meta;
use super::synth::Cached;
use crate::expr::{BI, E, Expr};
use crate::level::{LNode, Level};
use crate::name::Name;
use rustc_hash::FxHashMap;
use std::rc::Rc;

/// Append-only set backed by a shared base (`Rc`) and a small local overlay, so cloning for view switches
/// (`XCache::environment`) or mutating in a forked lane never clones or CoWs the inherited base table.
#[derive(Clone, Default)]
struct LayeredSet {
    base: Rc<rustc_hash::FxHashSet<Name>>,
    own: rustc_hash::FxHashSet<Name>,
    frozen: bool,
}

impl LayeredSet {
    #[inline]
    fn contains(&self, key: &Name) -> bool {
        self.base.contains(key) || self.own.contains(key)
    }

    #[inline]
    fn insert(&mut self, key: Name) {
        if self.contains(&key) { return; }
        if !self.frozen && self.own.is_empty() && let Some(base) = Rc::get_mut(&mut self.base) {
            base.insert(key);
        } else {
            self.own.insert(key);
        }
    }

    fn freeze_for_lane(&mut self) {
        self.frozen = true;
    }
}

#[derive(Default)]
pub struct XCache {
    map: FxHashMap<Vec<u32>, (Option<XAnswer>, super::Found)>,
    /// The hidden target last checked, and whether it is an instance or a prefix of one.
    hidden_inst: Option<(Name, bool)>,
    /// The instances' names and all their prefixes.
    inst_prefixes: LayeredSet,
    /// The serialized local instances of the contexts met in this declaration (see `xkey`).
    inst_blocks: FxHashMap<Vec<u32>, Rc<InstBlock>>,
    /// The shapes of the terms keys met in this declaration (`None`: a term no key writes).
    shaped: FxHashMap<Expr, Option<Shaped>>,
    /// The declaration `inst_blocks` and `shaped` belong to, by its set of looked-up constants, and the first term
    /// made after the checkpoint then (a term before it is written by its id).
    blocks_of: (super::Found, u32),
    /// The interned shapes, which the keys in `map` name, and their generation: keys of an earlier one name shapes
    /// since forgotten.
    shapes: FxHashMap<Box<[u32]>, u32>,
    shape_generation: u32,
    shape_info: Vec<ShapeInfo>,
    shape_toks: Vec<u32>,
    /// The namespaces that have scoped instances.
    scoped: LayeredSet,
    pub hits: u64,
    pub stores: u64,
    /// Answers not read because the declaration that found them looked up the hidden target.
    pub refused: u64,
}

/// A block's tokens, variables, universe metavariables, and how many more tokens it has written as a tree.
type InstBlock = (Vec<u32>, Vec<(bool, u32)>, Vec<u32>, i64);

impl XCache {
    /// Whether namespace `ns` has scoped instances.
    pub(super) fn has_scoped(&self, ns: &Name) -> bool {
        self.scoped.contains(ns)
    }
    /// Drop the answers kept for later declarations.
    pub fn clear_answers(&mut self) {
        self.map.clear();
        self.shapes.clear();
        self.shape_info.clear();
        self.shape_generation += 1;
        self.inst_blocks.clear();
        self.shaped.clear();
    }
}

#[derive(Clone)]
struct XAnswer {
    expr: Vec<u32>,
    num_mvars: u32,
    lparams: Vec<Name>,
}

/// A problem's key, and its variables in key order: free variables and metavariables (`true` for free
/// variables), and universe metavariables.
pub struct XKey {
    /// The generation of the shapes `toks` names.
    generation: u32,
    toks: Vec<u32>,
    vars: Vec<(bool, u32)>,
    lvars: Vec<u32>,
}

/// A term's shape: its tokens as a tree (`ser`) with its variables and universe metavariables numbered by first
/// occurrence in it and each subterm written by its shape and where its variables are in the term's, interned. Two
/// terms' trees are equal under a numbering exactly when their shapes are equal and their variables are numbered
/// alike: a key writes a term by its shape and the numbers of its variables, as long as a key with the tree.
#[derive(Clone)]
struct Shaped {
    id: u32,
    vars: Option<Rc<[(bool, u32)]>>,
    lvars: Option<Rc<[u32]>>,
}

/// Of a shape: its tree's number of tokens, and where in it the last subterm starts.
struct ShapeInfo {
    len: u64,
    last: u64,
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
            let i = &self.info.instances[i];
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
        let f = found.borrow();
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

    pub(crate) fn xkey(&mut self, key_ty: Expr, insts: &[u32]) -> Option<XKey> {
        // The local instances and the variables they mention, the same for every problem in this context, then
        // the goal and the variables it adds.
        // The key is the tree's tokens with each term written by its shape (`Shaped`); `extra` counts the tokens the
        // tree has more (or fewer), for its size limit.
        let checkpoint = self.st.ex.checkpoint_lens().0;
        if !Rc::ptr_eq(&self.xcache.blocks_of.0, &self.found) || self.xcache.blocks_of.1 != checkpoint {
            self.xcache.inst_blocks.clear();
            self.xcache.shaped.clear();
            self.xcache.blocks_of = (self.found.clone(), checkpoint);
        }
        let (mut toks, mut vars, mut lvars, mut extra) = match self.xcache.inst_blocks.get(insts) {
            Some(b) => (b.0.clone(), b.1.clone(), b.2.clone(), b.3),
            None => {
                let mut toks = Vec::with_capacity(64);
                let mut vars: Vec<(bool, u32)> = insts.iter().map(|&x| (true, x)).collect();
                let mut lvars: Vec<u32> = Vec::new();
                let mut extra = 0;
                self.ser_vars(0, &mut toks, &mut vars, &mut lvars, &mut extra)?;
                // Types with metavariables may change; others are fixed for the declaration.
                if lvars.is_empty() && vars.iter().all(|v| v.0) {
                    self.xcache.inst_blocks.insert(insts.to_vec(), Rc::new((toks.clone(), vars.clone(), lvars.clone(), extra)));
                }
                (toks, vars, lvars, extra)
            }
        };
        toks.push(u32::MAX - 2);
        let from = vars.len();
        self.ser_key(key_ty, &mut toks, &mut vars, &mut lvars, &mut extra)?;
        self.ser_vars(from, &mut toks, &mut vars, &mut lvars, &mut extra)?;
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
        // Of the open namespaces only those with scoped instances change answers.
        let scoped = &self.xcache.scoped;
        let mut active: Vec<u32> = self.active_ns.iter().filter(|n| scoped.contains(n)).map(|n| n.0).collect();
        active.sort();
        toks.push(active.len() as u32);
        toks.extend(active);
        toks.push(self.local_insts.len() as u32);
        for &(n, prio) in &self.local_insts {
            toks.extend([n.0, prio]);
        }
        toks.push(self.erased_insts.len() as u32);
        toks.extend(self.erased_insts.iter().map(|n| n.0));
        toks.push(self.public_scope() as u32);
        Some(XKey { generation: self.xcache.shape_generation, toks, vars, lvars })
    }

    /// The types (and values, kinds and depths) of the variables from `vars[from]` on, adding the variables
    /// they mention.
    fn ser_vars(&mut self, from: usize, toks: &mut Vec<u32>, vars: &mut Vec<(bool, u32)>, lvars: &mut Vec<u32>, extra: &mut i64) -> Option<()> {
        let mut k = from;
        while k < vars.len() {
            let (fv, i) = vars[k];
            toks.push(u32::MAX);
            if fv {
                let d = &self.fvars[i as usize];
                let (ty, val, bi) = (d.ty, d.val, d.bi);
                let ty = self.instantiate_mvars(ty);
                let val = val.map(|v| self.instantiate_mvars(v));
                toks.push(bi_code(bi));
                self.ser_key(ty, toks, vars, lvars, extra)?;
                if let Some(v) = val {
                    self.ser_key(v, toks, vars, lvars, extra)?;
                }
            } else {
                let d = &self.mvars[i as usize];
                let (ty, kind, depth) = (d.ty, d.kind, d.depth);
                let ty = self.instantiate_mvars(ty);
                toks.push(kind as u32);
                toks.push(self.depth.saturating_sub(depth));
                if self.assignment(i).is_some() || self.dassign.contains_key(&i) {
                    return None;
                }
                self.ser_key(ty, toks, vars, lvars, extra)?;
            }
            k += 1;
        }
        Some(())
    }

    pub(crate) fn xcache_get(&mut self, k: &XKey) -> Option<Option<Cached>> {
        if k.generation != self.xcache.shape_generation {
            return None;
        }
        let (a, found) = self.xcache.map.get(&k.toks)?;
        if !self.shared_readable(found) {
            self.xcache.refused += 1;
            return None;
        }
        let a = a.clone();
        self.xcache.hits += 1;
        Some(a.map(|a| {
            let mut p = 0;
            let expr = self.deser(&a.expr, &mut p, &k.vars, &k.lvars);
            Cached { expr, num_mvars: a.num_mvars, lparams: a.lparams }
        }))
    }

    pub(crate) fn xcache_put(&mut self, k: XKey, v: &Option<Cached>) {
        // A key made before the answers were cleared names forgotten shapes, which later ones may have taken.
        if k.generation != self.xcache.shape_generation {
            return;
        }
        let a = match v {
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
                if self.ser(c.expr, &mut toks, &mut vars, &mut lvars).is_none() || vars.len() > n || lvars.len() > ln {
                    return;
                }
                Some(XAnswer { expr: toks, num_mvars: c.num_mvars, lparams: c.lparams.clone() })
            }
        };
        self.xcache.stores += 1;
        let found = self.found.clone();
        self.xcache.map.insert(k.toks, (a, found));
    }

    /// `e` in a key: its shape, then the numbers in `vars` and `lvars` of its variables and universe metavariables
    /// (adding those not there); `None` where `ser` gives `None` for the tree, its size limit counting the `extra`
    /// tokens of the trees written before it.
    fn ser_key(&mut self, e: Expr, out: &mut Vec<u32>, vars: &mut Vec<(bool, u32)>, lvars: &mut Vec<u32>, extra: &mut i64) -> Option<()> {
        let s = self.shape(e)?.0;
        let info = &self.xcache.shape_info[s.id as usize];
        // `ser` refuses a subterm it starts past the limit: the last one starts last.
        if out.len() as i64 + *extra + info.last as i64 > MAX_KEY_TOKENS as i64 {
            return None;
        }
        let len = info.len;
        let start = out.len();
        out.extend([SHAPE, s.id]);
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
    fn shape(&mut self, e: Expr) -> Option<(Shaped, bool)> {
        match self.xcache.shaped.get(&e) {
            Some(None) => return None,
            Some(Some(s)) if s.lvars.iter().flat_map(|v| v.iter()).all(|&u| self.lassign[u as usize].is_none()) => {
                return Some((s.clone(), true));
            }
            _ => {}
        }
        let r = self.shape_of(e);
        match &r {
            None => {
                self.xcache.shaped.insert(e, None);
            }
            Some((s, true)) => {
                self.xcache.shaped.insert(e, Some(s.clone()));
            }
            Some((_, false)) => {}
        }
        r
    }

    fn shape_of(&mut self, e: Expr) -> Option<(Shaped, bool)> {
        let mut toks = std::mem::take(&mut self.xcache.shape_toks);
        toks.clear();
        let leaf = |toks: Vec<u32>, vars: Option<Rc<[(bool, u32)]>>, lvars: Option<Rc<[u32]>>, clean: bool, me: &mut Self| {
            let len = toks.len() as u64;
            let id = me.intern_shape(&toks, len, 0);
            me.xcache.shape_toks = toks;
            Some((Shaped { id, vars, lvars }, clean))
        };
        if self.st.ex.is_before_checkpoint(e) && !self.st.ex.has_fvar(e) && !self.st.ex.has_any_mvar(e) {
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
            E::Lam(x, bi, t, b) => (6, [x.0, bi_code(bi)], smallvec::smallvec![t, b]),
            E::Pi(x, bi, t, b) => (7, [x.0, bi_code(bi)], smallvec::smallvec![t, b]),
            E::Let(x, t, v, b, nd) => (8, [x.0, nd as u32], smallvec::smallvec![t, v, b]),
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
            let (s, c) = self.shape(k)?;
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
            toks.push(s.id);
            let info = &self.xcache.shape_info[s.id as usize];
            if j + 1 == shaped.len() {
                last = len + info.last;
            }
            len += info.len;
        }
        // The first subterm's variables are the term's first; each later one's are numbered in the term's.
        let vars = merge(&shaped, &mut toks, |s| &s.vars);
        let lvars = merge(&shaped, &mut toks, |s| &s.lvars);
        let id = self.intern_shape(&toks, len, last);
        self.xcache.shape_toks = toks;
        Some((Shaped { id, vars, lvars }, clean))
    }

    fn intern_shape(&mut self, toks: &[u32], len: u64, last: u64) -> u32 {
        if let Some(&id) = self.xcache.shapes.get(toks) {
            return id;
        }
        let id = self.xcache.shape_info.len() as u32;
        self.xcache.shape_info.push(ShapeInfo { len, last });
        self.xcache.shapes.insert(toks.into(), id);
        id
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
    pub(super) fn ser(&mut self, e: Expr, out: &mut Vec<u32>, vars: &mut Vec<(bool, u32)>, lvars: &mut Vec<u32>) -> Option<()> {
        // A key written as a tree can be exponentially larger than its term (shared subterms, such as the let values
        // of a well-founded definition's unfolding, are written each time): past this size the problem is not
        // shared.
        if out.len() > MAX_KEY_TOKENS {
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
                self.ser(f, out, vars, lvars)?;
                self.ser(a, out, vars, lvars)?;
            }
            E::Lam(x, bi, t, b) | E::Pi(x, bi, t, b) => {
                out.extend([if matches!(self.st.get(e), E::Lam(..)) { 6 } else { 7 }, x.0, bi_code(bi)]);
                self.ser(t, out, vars, lvars)?;
                self.ser(b, out, vars, lvars)?;
            }
            E::Let(x, t, v, b, nd) => {
                out.extend([8, x.0, nd as u32]);
                self.ser(t, out, vars, lvars)?;
                self.ser(v, out, vars, lvars)?;
                self.ser(b, out, vars, lvars)?;
            }
            E::Nat(k) => out.extend([9, k as u32, (k >> 32) as u32]),
            E::Proj(s, i, x) => {
                out.extend([12, s.0, i.small()?]);
                self.ser(x, out, vars, lvars)?;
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
    pub(super) fn environment(&self) -> Self {
        Self { inst_prefixes: self.inst_prefixes.clone(), scoped: self.scoped.clone(), ..Self::default() }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Store};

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

        let forward = m.xkey(forward, &[]).unwrap();
        let reversed = m.xkey(reversed, &[]).unwrap();
        let fresh = m.xkey(fresh, &[]).unwrap();
        assert_ne!(forward.toks, reversed.toks);
        assert_eq!(forward.toks, fresh.toks);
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

        let key = m.xkey(goal, &[]).unwrap();
        m.xcache_put(key, &Some(Cached { expr, num_mvars: 0, lparams: Vec::new() }));
        let key = m.xkey(goal, &[]).unwrap();

        assert_eq!(m.xcache_get(&key).flatten().unwrap().expr, expr);
    }

    /// A key made before the answers are cleared is not stored: its shape ids may name other terms' shapes since.
    #[test]
    fn instance_cache_drops_keys_of_forgotten_shapes() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let (a, b, instance) = (m.n("A"), m.n("B"), m.n("instance"));
        let (goal_a, goal_b) = (m.st.cnst(a, &[]), m.st.cnst(b, &[]));
        let expr = m.st.cnst(instance, &[]);
        let key_a = m.xkey(goal_a, &[]).unwrap();
        m.xcache.clear_answers();
        let key_b = m.xkey(goal_b, &[]).unwrap();
        m.xcache_put(key_a, &Some(Cached { expr, num_mvars: 0, lparams: Vec::new() }));
        assert!(m.xcache_get(&key_b).is_none());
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
                    m.ser(e, &mut t, &mut vs, &mut ls).unwrap();
                    let (mut k, mut kvs, mut kls, mut extra) = (vec![7], vars0.to_vec(), lvars0.to_vec(), 0);
                    m.ser_key(e, &mut k, &mut kvs, &mut kls, &mut extra).unwrap();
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
        m.lassign[ui as usize] = Some(zero);
        check(&mut m);
        m.lassign[ui as usize] = None;
        check(&mut m);
    }
}
