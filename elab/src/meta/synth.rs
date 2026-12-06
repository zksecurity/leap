//! Type class instance synthesis by tabled resolution (Lean's `SynthInstance.lean`).
use super::{Ex, MKind, Meta, R, Saved, Snap, Transparency as T, msg_data::MsgData, trace::Class};
use crate::expr::{E, Expr, BI};
use crate::level::{LNode, Level};
use crate::name::Name;
use rustc_hash::FxHashMap;
use std::rc::Rc;


#[derive(Clone)]
pub struct Cached {
    pub expr: Expr,
    pub num_mvars: u32,
    pub lparams: Vec<Name>,
}

/// `synthInstance` answers (Lean's `SynthInstanceCache`).
pub type Answers = FxHashMap<(u64, Vec<u32>, Expr, u32, u64), Option<Cached>>;

#[derive(Default)]
pub struct State {
    /// Declaration-local answers keyed by the instance view, goal, context, options, and export visibility.
    pub cache: Answers,
    /// The instance view answers are found in: the module's, then each change of its instances, their reducibility or
    /// the instance scope, chained (`change_view`). Going back to an earlier view (`restore_entries`) finds its
    /// answers again, and an instance Lean code adds is a view of its own, as Lean's `modifyEnv` drops the
    /// `synthInstance` cache.
    pub view: u64,
    pub pending_depth: u32,
    /// Searches started (`synth_core` calls), counted to tell whether a search ran others inside it.
    searches: u64,
    alpha_keys: super::termcache::ShapeKeys<true>,
    /// The candidate caches of one instance scope, one per environment view (index: `Meta::exporting`), so
    /// switching the view and back keeps both.
    scopes: [ScopeCaches; 2],
}

#[derive(Default)]
struct ScopeCaches {
    /// The global candidates of a class applied to unassigned metavariables only (every instance of the class, in
    /// trying order), by class and number of arguments.
    star_insts: FxHashMap<((Name, usize), bool), Rc<(Vec<Cand>, bool)>>,
    /// The global candidates of an instantiated goal, by the goal and the reduction settings retrieval reduces it
    /// under (`defeq_config_key`, smart unfolding): instance search treats metavariables as wildcards, and whether a
    /// let-bound free variable unfolds depends on `zetaDelta`.
    goal_insts: FxHashMap<(Expr, bool, u64, bool), Rc<(Vec<Cand>, bool)>>,
}

impl State {
    /// A new instance scope: both views' candidate caches cleared.
    pub fn clear_scope_caches(&mut self) {
        for scope in &mut self.scopes {
            scope.star_insts.clear();
            scope.goal_insts.clear();
        }
    }

    /// The caches of the environment view `exporting`.
    fn scope(&mut self, exporting: bool) -> &mut ScopeCaches {
        &mut self.scopes[exporting as usize]
    }
    /// The instance view after `change` to the current one.
    pub fn change_view(&mut self, change: impl std::hash::Hash) {
        use std::hash::{Hash, Hasher};
        let mut h = std::hash::DefaultHasher::new();
        (self.view, change).hash(&mut h);
        self.view = h.finish();
    }
}

#[derive(Clone)]
pub(crate) struct Cand {
    pub(crate) val: CandVal,
    pub(crate) synth_order: Rc<Vec<u32>>,
}

/// An instance candidate: a constant (with its number of universe parameters) or a local instance.
#[derive(Clone, Copy)]
pub(crate) enum CandVal {
    Const(Name, usize),
    FVar(u32),
}

struct GNode {
    mvar: Expr,
    key: Expr,
    snap: Snap,
    insts: Vec<Cand>,
    /// Each constant candidate's fresh universe metavariables, made with the node as `getInstances` makes them.
    levels: Vec<Vec<Level>>,
    idx: usize,
    type_has_mvars: bool,
}

#[derive(Clone)]
struct CNode {
    mvar: Expr,
    key: Expr,
    snap: Snap,
    subgoals: Vec<Expr>,
    size: u32,
}

enum Waiter {
    Root,
    Consumer(CNode),
}

#[derive(Clone)]
struct Answer {
    res: Cached,
    ty: Expr,
    /// `ty` up to binder names and annotations (Lean's `Expr` equality), which `isNewAnswer` compares.
    key: Expr,
    size: u32,
}

struct Entry {
    waiters: Vec<Waiter>,
    answers: Vec<Rc<Answer>>,
}

struct Search {
    base: Saved,
    result: Option<Cached>,
    gstack: Vec<GNode>,
    rstack: Vec<(CNode, Rc<Answer>)>,
    table: FxHashMap<Expr, Entry>,
}

/// Placeholder free variables `_tc.i` in table keys.
pub(crate) const TC_FVAR_BASE: u32 = 0xF000_0000;

fn trace_result(result: Option<Expr>) -> MsgData {
    result.map_or_else(|| "<not-available>".into(), MsgData::Expr)
}

impl Meta {
    /// `synthInstance?`: an instance of the class `ty`, if one is found.
    pub fn synth_instance(&mut self, ty: Expr) -> R<Option<Expr>> {
        self.sync_reducibility();
        if let Some(r) = self.q_synth(ty) {
            return r;
        }
        let old_cfg = self.cfg;
        let old_t = self.transparency;
        self.cfg.stuck_ex = true;
        self.cfg.fo_approx = true;
        self.cfg.ctx_approx = true;
        self.cfg.const_approx = false;
        self.cfg.univ_approx = false;
        self.cfg.in_tc = true;
        self.transparency = T::Instances;
        let i0 = if self.trace_tc_stats { crate::instr::count() } else { 0 };
        let r = self.trace_action(Class::Synth, |me| me.synth_core(ty), |me, result| {
            (me.instantiate_mvars(ty).into(), matches!(result, Ok(Some(_))))
        });
        if self.trace_tc_stats {
            let ok = matches!(r, Ok(Some(_)));
            eprintln!("TCSTAT {} {} {} {}", self.depth, crate::instr::count() - i0, ok, crate::pp::pp(self, ty, 4).chars().take(200).collect::<String>().replace('\n', " "));
        }
        self.cfg = old_cfg;
        self.transparency = old_t;
        r
    }

    /// The options and export visibility an answer depends on, and the `zetaDeltaSet` it was found under: Lean runs
    /// a nonempty set on fresh caches (`withFreshCache`), whose answers stay inside. The set enters as a hash of its
    /// sorted variables, above the flags' bits.
    pub(crate) fn synth_cache_flags(&self) -> u64 {
        let flags = u64::from(self.opts.synth_options_key()) << 1 | u64::from(self.public_scope());
        if self.zeta_delta_set.is_empty() {
            return flags;
        }
        let mut set: Vec<u32> = self.zeta_delta_set.iter().copied().collect();
        set.sort_unstable();
        let mut h = rustc_hash::FxHasher::default();
        std::hash::Hash::hash(&set, &mut h);
        flags | (std::hash::Hasher::finish(&h) | 1) << 17
    }

    fn synth_core(&mut self, ty: Expr) -> R<Option<Expr>> {
        self.synth.searches += 1;
        let ty = self.instantiate_mvars(ty);
        let (ty, key_ty, has_outs) = self.tc_preprocess(ty)?;
        let insts = self.ctx_insts(self.lctx);
        // The local instances by FVarId, the same for each declaration a context gives one (`cleanupAnnotations`).
        let (key_insts, own_insts) = if self.st.fvar_alias.is_empty() {
            (insts, None)
        } else {
            (insts.iter().map(|&x| self.st.fvar_root(x)).collect(), Some(insts))
        };
        let key = (self.synth.view, key_insts, self.synth_alpha_key(key_ty), self.synth.pending_depth, self.synth_cache_flags());
        if let Some(c) = self.synth.cache.get(&key).cloned() {
            return self.trace_cached(ty, c);
        }
        // Lean's declaration-local cache alone determines whether the search appears in a trace. A scope on fresh
        // caches (zeta tracking, a `zetaDeltaSet`) answers for itself alone.
        let xk = if self.opts.trace_meta.any_enabled() || self.opts.trace_profiler || self.cache_settings().is_none() {
            None
        } else {
            self.xkey(key_ty, own_insts.as_deref().unwrap_or(&key.1))
        };
        if let Some(k) = &xk
            && let Some(c) = self.xcache_get(k)
        {
            self.synth.cache.insert(key, c.clone());
            let plain = matches!(&c, Some(a) if a.num_mvars == 0 && a.lparams.is_empty());
            let result = self.trace_cached(ty, c)?;
            // The answer stands for the search another declaration made, whose `applyAbstractResult?` checked it:
            // that assigns the universe metavariables of the local instances' types the result fixes.
            if plain
                && let Some(res) = result
                && self.instance_check_may_assign(res)
            {
                self.check(res)?;
            }
            return Ok(result);
        }
        self.trace_leaf(Class::Cache, |_| crate::md!["new: ", ty]);
        let searches = self.synth.searches;
        let saved = self.save();
        let old_allow = self.allow_level_assign;
        self.depth += 1;
        self.allow_level_assign = true;
        let outer_hidden = self.searched_hidden.replace(false);
        self.searching += 1;
        let r = (|| {
            let goal = if has_outs || !self.st.ex.has_any_mvar(ty) { self.preprocess_out_param(ty)? } else { ty };
            self.tc_main_budgeted(goal)
        })();
        self.searching -= 1;
        let searched_hidden = self.searched_hidden.replace(outer_hidden || self.searched_hidden.get());
        self.depth -= 1;
        self.allow_level_assign = old_allow;
        self.restore(saved);
        let abst = r?;
        let result = match &abst {
            None => None,
            Some(c) => self.apply_abstract(ty, c)?,
        };
        let cache_val = match (&abst, result) {
            (None, _) => Some(None),
            (Some(c), Some(res)) if c.num_mvars == 0 && c.lparams.is_empty() && !has_outs => {
                Some(Some(Cached { expr: res, num_mvars: 0, lparams: Vec::new() }))
            }
            (Some(c), None) if c.num_mvars == 0 && c.lparams.is_empty() && !has_outs => Some(None),
            (Some(c), _) => Some(Some(c.clone())),
        };
        // A search that ran others inside it (`synthPending` while unifying) read or filled this declaration's cache,
        // whose answers later searches here reuse up to binder names: replaying its answer elsewhere would skip that.
        let nested = self.synth.searches != searches;
        if let Some(v) = cache_val {
            if let Some(k) = xk
                && !searched_hidden
                && !nested
            {
                self.xcache_put(k, &v);
            }
            self.synth.cache.insert(key, v);
        }
        self.trace_leaf(Class::Synth, |_| crate::md!["result ", trace_result(result)]);
        Ok(result)
    }

    fn trace_cached(&mut self, ty: Expr, answer: Option<Cached>) -> R<Option<Expr>> {
        self.trace_leaf(Class::Cache, |_| crate::md!["cached: ", ty]);
        let result = self.use_cached(ty, answer)?;
        self.trace_leaf(Class::Synth, |_| crate::md!["result ", trace_result(result), " (cached)"]);
        Ok(result)
    }

    fn use_cached(&mut self, ty: Expr, c: Option<Cached>) -> R<Option<Expr>> {
        match c {
            None => Ok(None),
            Some(mut c) => {
                // An answer found under another declaration of the same FVarIds, in this context's declarations.
                c.expr = self.fvars_in_context(self.lctx, c.expr);
                if c.num_mvars == 0 && c.lparams.is_empty() {
                    if self.assign_out_params(ty, c.expr)? { Ok(Some(c.expr)) } else { Ok(None) }
                } else {
                    self.apply_abstract(ty, &c)
                }
            }
        }
    }

    /// `preprocess`: the goal with its binders' body in whnf, the type used
    /// in the cache key (out-params replaced by a wildcard), and whether the
    /// class has out-params and the goal has metavariables.
    fn tc_preprocess(&mut self, ty: Expr) -> R<(Expr, Expr, bool)> {
        let saved = self.lctx;
        let r = (|| {
            let (xs, body) = self.forall_telescope_reducing(ty)?;
            let body = self.whnf(body)?;
            let ty2 = self.mk_forall(&xs, body)?;
            if !self.st.ex.has_any_mvar(ty2) {
                return Ok((ty2, ty2, false));
            }
            // `ToLevel`-like classes without parameters: no output parameters.
            if matches!(self.st.get(body), E::Const(..)) {
                return Ok((ty2, ty2, false));
            }
            let (f, args) = self.st.app_args(body);
            let E::Const(c, us) = self.st.get(f) else { return Ok((ty2, ty2, false)) };
            let Some(outs) = self.info.classes.get(&c).map(|ci| ci.out_params.clone()) else { return Ok((ty2, ty2, false)) };
            let out_levels = self.out_level_params(c);
            if outs.is_empty() && out_levels.is_empty() {
                return Ok((ty2, ty2, false));
            }
            let wild = self.st.fvar(TC_FVAR_BASE - 1);
            let mut nargs = args.to_vec();
            for &i in &outs {
                if (i as usize) < nargs.len() {
                    nargs[i as usize] = wild;
                }
            }
            let us = if out_levels.is_empty() {
                us
            } else {
                let wild_name = self.st.names.of("__wild__");
                let wild_level = self.st.lv.param(wild_name);
                let mut ls = self.st.lv.list_get(us).to_vec();
                for &k in &out_levels {
                    ls[k] = wild_level;
                }
                self.st.lv.list(&ls)
            };
            let f2 = self.st.cnst_l(c, us);
            let body2 = self.st.apps(f2, &nargs);
            let key = self.mk_forall(&xs, body2)?;
            Ok((ty2, key, true))
        })();
        self.lctx = saved;
        r
    }

    fn preprocess_out_param(&mut self, ty: Expr) -> R<Expr> {
        let saved = self.lctx;
        let r = (|| {
            let (xs, body) = self.forall_telescope(ty);
            if matches!(self.st.get(body), E::Const(..)) {
                return Ok(ty);
            }
            let (f, args) = self.st.app_args(body);
            let E::Const(c, us) = self.st.get(f) else { return Ok(ty) };
            let Some(outs) = self.info.classes.get(&c).map(|ci| ci.out_params.clone()) else { return Ok(ty) };
            let out_levels = self.out_level_params(c);
            if outs.is_empty() && out_levels.is_empty() {
                return Ok(ty);
            }
            // The universe parameters only output parameters mention, as fresh universe metavariables.
            let f = if out_levels.is_empty() {
                f
            } else {
                let mut ls = self.st.lv.list_get(us).to_vec();
                for &k in &out_levels {
                    ls[k] = self.new_lmvar();
                }
                self.st.cnst(c, &ls)
            };
            let mut ct = self.infer(f)?;
            let mut nargs = args.to_vec();
            for i in 0..nargs.len() {
                ct = self.whnf(ct)?;
                let E::Pi(_, _, d, b) = self.st.get(ct) else { return Err(Ex::error("type class resolution failed, insufficient number of arguments")) };
                if outs.contains(&(i as u32)) {
                    nargs[i] = self.new_mvar(d, MKind::Natural);
                }
                ct = self.st.instantiate1(b, nargs[i]);
            }
            let body2 = self.st.apps(f, &nargs);
            self.mk_forall(&xs, body2)
        })();
        self.lctx = saved;
        r
    }

    /// Lean's `getOutLevelParamPositions?`: the positions of the class `c`'s universe output parameters.
    fn out_level_params(&self, c: Name) -> Vec<usize> {
        self.info.classes.get(&c).map(|ci| ci.out_level_params.iter().map(|&k| k as usize).collect()).unwrap_or_default()
    }

    /// Lean's `assignOutParams`, under `synthInstanceCore?`'s configuration (stuck problems throw).
    fn assign_out_params(&mut self, ty: Expr, result: Expr) -> R<bool> {
        let rt = self.infer(result)?;
        let old_cfg = self.cfg;
        self.cfg.assign_synthetic_opaque = true;
        let r = self.with_transparency(T::Default, |m| m.is_def_eq(ty, rt));
        self.cfg = old_cfg;
        if matches!(r, Ok(false)) {
            self.trace_leaf(Class::Synth, |_| crate::md![
                "❌️ result type", MsgData::Indent(rt), MsgData::Line,
                "is not definitionally equal to", MsgData::Indent(ty),
            ]);
        }
        r
    }

    /// Lean's `applyAbstractResult?`: `check` (at `.all`) propagates the universe constraints the result implies,
    /// and its failure is an error.
    fn apply_abstract(&mut self, ty: Expr, c: &Cached) -> R<Option<Expr>> {
        let res = self.open_abstract(c);
        if !self.assign_out_params(ty, res)? {
            return Ok(None);
        }
        let res = self.instantiate_mvars(res);
        if self.instance_check_may_assign(res) {
            self.check(res)?;
        }
        Ok(Some(res))
    }

    /// Lean's `checkMayHaveSideEffects`. Instance search can assign universe metavariables in
    /// the types of local instances. Its snapshot restores those assignments, so the result
    /// needs rechecking when such metavariables remain reachable through local declarations.
    fn instance_check_may_assign(&mut self, e: Expr) -> bool {
        if self.st.ex.has_any_mvar(e) {
            return true;
        }
        if !self.st.ex.has_fvar(e) {
            return false;
        }
        let mut seen = rustc_hash::FxHashSet::default();
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            if self.st.ex.has_any_mvar(e) {
                return true;
            }
            if !self.st.ex.has_fvar(e) || !seen.insert(e) {
                continue;
            }
            match self.st.get(e) {
                E::FVar(x) => {
                    let decl = self.fdecl(x);
                    let (ty, val) = (decl.ty, decl.val.filter(|_| !decl.nondep));
                    todo.push(self.instantiate_mvars(ty));
                    if let Some(v) = val {
                        todo.push(self.instantiate_mvars(v));
                    }
                }
                E::App(f, a) => todo.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
                E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                E::Proj(_, _, x) | E::MData(_, x) => todo.push(x),
                _ => {}
            }
        }
        false
    }

    pub(crate) fn open_abstract(&mut self, c: &Cached) -> Expr {
        let us: Vec<Level> = c.lparams.iter().map(|_| self.new_lmvar()).collect();
        let mut e = self.st.instantiate_lparams(c.expr, &c.lparams, &us);
        for _ in 0..c.num_mvars {
            let E::Lam(x, _, d, b) = self.st.get(e) else { break };
            let mv = self.new_mvar_in(d, self.lctx, MKind::Natural, x);
            e = self.st.instantiate1(b, mv);
        }
        e
    }

    /// Abstract the metavariables of the current depth in `e`.
    pub(crate) fn abstract_mvars(&mut self, e: Expr) -> R<Cached> {
        let e = self.instantiate_mvars(e);
        if !self.st.ex.has_any_mvar(e) {
            return Ok(Cached { expr: e, num_mvars: 0, lparams: Vec::new() });
        }
        let mut emap: FxHashMap<u32, Expr> = FxHashMap::default();
        let mut lmap: FxHashMap<u32, Level> = FxHashMap::default();
        let mut fvars: Vec<Expr> = Vec::new();
        let mut lparams: Vec<Name> = Vec::new();
        let saved = self.lctx;
        // A shared subterm keeps the placeholders assigned on its first visit.
        let mut seen = self.st.pool.take();
        let r = self.abst_go(e, &mut emap, &mut lmap, &mut fvars, &mut lparams, &mut seen);
        self.st.pool.give(seen);
        let r = r.and_then(|body| self.mk_lambda(&fvars, body));
        self.lctx = saved;
        Ok(Cached { expr: r?, num_mvars: fvars.len() as u32, lparams })
    }
    fn abst_level(&mut self, l: Level, lmap: &mut FxHashMap<u32, Level>, lparams: &mut Vec<Name>) -> Level {
        let l = self.instantiate_level(l);
        if !self.st.lv.has_mvar(l) {
            return l;
        }
        let mut cache = FxHashMap::default();
        self.abst_level_go(l, lmap, lparams, &mut cache)
    }
    fn abst_level_go(&mut self, l: Level, lmap: &mut FxHashMap<u32, Level>, lparams: &mut Vec<Name>, c: &mut FxHashMap<Level, Level>) -> Level {
        if !self.st.lv.has_mvar(l) {
            return l;
        }
        if let Some(&r) = c.get(&l) {
            return r;
        }
        let r = match self.st.lv.get(l) {
            LNode::MVar(m) => {
                if self.lmvars[m as usize].depth != self.depth {
                    l
                } else if let Some(&p) = lmap.get(&m) {
                    p
                } else {
                    // Lean numbers the parameters per call, so equal answers abstract to equal types.
                    let base = self.st.names.of("_abstMVar");
                    let n = self.st.names.num(base, lparams.len() as u64);
                    lparams.push(n);
                    let p = self.st.lv.param(n);
                    lmap.insert(m, p);
                    p
                }
            }
            LNode::Succ(a) => {
                let a = self.abst_level_go(a, lmap, lparams, c);
                self.st.lv.succ(a)
            }
            LNode::Max(a, b) => {
                let a = self.abst_level_go(a, lmap, lparams, c);
                let b = self.abst_level_go(b, lmap, lparams, c);
                self.st.lv.max(a, b)
            }
            LNode::IMax(a, b) => {
                let a = self.abst_level_go(a, lmap, lparams, c);
                let b = self.abst_level_go(b, lmap, lparams, c);
                self.st.lv.imax(a, b)
            }
            _ => l,
        };
        c.insert(l, r);
        r
    }
    fn abst_go(
        &mut self,
        e: Expr,
        emap: &mut FxHashMap<u32, Expr>,
        lmap: &mut FxHashMap<u32, Level>,
        fvars: &mut Vec<Expr>,
        lparams: &mut Vec<Name>,
        seen: &mut crate::env::TCache,
    ) -> R<Expr> {
        if !self.st.ex.has_any_mvar(e) {
            return Ok(e);
        }
        if let Some(r) = seen.get(e, 0) {
            return Ok(r);
        }
        let r = match self.st.get(e) {
            E::Sort(l) => {
                let l = self.abst_level(l, lmap, lparams);
                self.st.sort(l)
            }
            E::Const(c, us) => {
                let v: Vec<Level> = self.st.lv.list_get(us).to_vec();
                let v: Vec<Level> = v.into_iter().map(|l| self.abst_level(l, lmap, lparams)).collect();
                self.st.cnst(c, &v)
            }
            E::MVar(m) => {
                if let Some(v) = self.assignment(m) {
                    return self.abst_go(v, emap, lmap, fvars, lparams, seen);
                }
                if self.mvars[m as usize].depth != self.depth {
                    return Ok(e);
                }
                if let Some(&x) = emap.get(&m) {
                    return Ok(x);
                }
                let t = self.mvars[m as usize].ty;
                let t = self.instantiate_mvars(t);
                let t = self.abst_go(t, emap, lmap, fvars, lparams, seen)?;
                let n = self.mvars[m as usize].user_name;
                let x = self.push_local_raw(n, t, None, BI::Default);
                fvars.push(x);
                emap.insert(m, x);
                x
            }
            E::App(f, a) => {
                let f = self.abst_go(f, emap, lmap, fvars, lparams, seen)?;
                let a = self.abst_go(a, emap, lmap, fvars, lparams, seen)?;
                self.st.app(f, a)
            }
            E::Lam(x, bi, t, b) => {
                let t = self.abst_go(t, emap, lmap, fvars, lparams, seen)?;
                let b = self.abst_go(b, emap, lmap, fvars, lparams, seen)?;
                self.st.lam(x, bi, t, b)
            }
            E::Pi(x, bi, t, b) => {
                let t = self.abst_go(t, emap, lmap, fvars, lparams, seen)?;
                let b = self.abst_go(b, emap, lmap, fvars, lparams, seen)?;
                self.st.pi(x, bi, t, b)
            }
            E::Let(x, t, v, b, nd) => {
                let t = self.abst_go(t, emap, lmap, fvars, lparams, seen)?;
                let v = self.abst_go(v, emap, lmap, fvars, lparams, seen)?;
                let b = self.abst_go(b, emap, lmap, fvars, lparams, seen)?;
                self.st.mk(E::Let(x, t, v, b, nd))
            }
            E::Proj(s, i, x) => {
                let x = self.abst_go(x, emap, lmap, fvars, lparams, seen)?;
                self.st.mk(E::Proj(s, i, x))
            }
            E::MData(kv, x) => {
                let x = self.abst_go(x, emap, lmap, fvars, lparams, seen)?;
                self.st.mdata(kv, x)
            }
            _ => e,
        };
        seen.put(e, 0, r);
        Ok(r)
    }

    fn synth_alpha_key(&mut self, e: Expr) -> Expr {
        self.synth.alpha_keys.key(&self.st, e)
    }

    /// `mkTableKey`: assignable metavariables become `_tc` placeholders.
    pub(crate) fn table_key(&mut self, ty: Expr) -> Expr {
        let goal = self.table_goal(ty);
        self.synth_alpha_key(goal)
    }

    fn table_goal(&mut self, ty: Expr) -> Expr {
        let ty = self.instantiate_mvars(ty);
        if !self.st.ex.has_any_mvar(ty) {
            return ty;
        }
        let mut next = 0u32;
        let mut emap: FxHashMap<u32, Expr> = FxHashMap::default();
        let mut lmap: FxHashMap<u32, Level> = FxHashMap::default();
        // A subterm met again normalizes as it did the first time: its metavariables are numbered by then.
        let mut seen = self.st.pool.take();
        let r = self.tk_go(ty, &mut next, &mut emap, &mut lmap, &mut seen);
        self.st.pool.give(seen);
        r
    }
    fn tk_level(&mut self, l: Level, next: &mut u32, lmap: &mut FxHashMap<u32, Level>) -> Level {
        if !self.st.lv.has_mvar(l) {
            return l;
        }
        match self.st.lv.get(l) {
            LNode::MVar(m) => {
                if self.lmvars[m as usize].depth != self.depth {
                    return l;
                }
                if let Some(&p) = lmap.get(&m) {
                    return p;
                }
                let n = self.k.tc_param;
                let n = self.st.names.num(n, *next as u64);
                *next += 1;
                let p = self.st.lv.param(n);
                lmap.insert(m, p);
                p
            }
            LNode::Succ(a) => {
                let a = self.tk_level(a, next, lmap);
                self.st.lv.succ(a)
            }
            LNode::Max(a, b) => {
                let a = self.tk_level(a, next, lmap);
                let b = self.tk_level(b, next, lmap);
                self.st.lv.max(a, b)
            }
            LNode::IMax(a, b) => {
                let a = self.tk_level(a, next, lmap);
                let b = self.tk_level(b, next, lmap);
                self.st.lv.imax(a, b)
            }
            _ => l,
        }
    }
    fn tk_go(
        &mut self,
        e: Expr,
        next: &mut u32,
        emap: &mut FxHashMap<u32, Expr>,
        lmap: &mut FxHashMap<u32, Level>,
        seen: &mut crate::env::TCache,
    ) -> Expr {
        if !self.st.ex.has_any_mvar(e) {
            return e;
        }
        if let Some(r) = seen.get(e, 0) {
            return r;
        }
        let r = match self.st.get(e) {
            E::Sort(l) => {
                let l2 = self.tk_level(l, next, lmap);
                if l2 == l { e } else { self.st.sort(l2) }
            }
            E::Const(c, us) => {
                let v: smallvec::SmallVec<[Level; 4]> = smallvec::SmallVec::from_slice(self.st.lv.list_get(us));
                let w: smallvec::SmallVec<[Level; 4]> = v.iter().map(|&l| self.tk_level(l, next, lmap)).collect();
                if w == v { e } else { self.st.cnst(c, &w) }
            }
            E::MVar(m) => {
                if !self.is_assignable(m) || self.mvars[m as usize].kind == MKind::SyntheticOpaque {
                    return e;
                }
                if let Some(&x) = emap.get(&m) {
                    return x;
                }
                let x = self.st.fvar(TC_FVAR_BASE + *next);
                *next += 1;
                emap.insert(m, x);
                x
            }
            E::App(f, a) => {
                let f2 = self.tk_go(f, next, emap, lmap, seen);
                let a2 = self.tk_go(a, next, emap, lmap, seen);
                if f2 == f && a2 == a { e } else { self.st.app(f2, a2) }
            }
            E::Lam(x, bi, t, b) => {
                let t2 = self.tk_go(t, next, emap, lmap, seen);
                let b2 = self.tk_go(b, next, emap, lmap, seen);
                if t2 == t && b2 == b { e } else { self.st.lam(x, bi, t2, b2) }
            }
            E::Pi(x, bi, t, b) => {
                let t2 = self.tk_go(t, next, emap, lmap, seen);
                let b2 = self.tk_go(b, next, emap, lmap, seen);
                if t2 == t && b2 == b { e } else { self.st.pi(x, bi, t2, b2) }
            }
            E::Let(x, t, v, b, nd) => {
                let t2 = self.tk_go(t, next, emap, lmap, seen);
                let v2 = self.tk_go(v, next, emap, lmap, seen);
                let b2 = self.tk_go(b, next, emap, lmap, seen);
                if t2 == t && v2 == v && b2 == b { e } else { self.st.mk(E::Let(x, t2, v2, b2, nd)) }
            }
            E::Proj(s, i, x) => {
                let x2 = self.tk_go(x, next, emap, lmap, seen);
                if x2 == x { e } else { self.st.mk(E::Proj(s, i, x2)) }
            }
            E::MData(kv, x) => {
                let x2 = self.tk_go(x, next, emap, lmap, seen);
                if x2 == x { e } else { self.st.mdata(kv, x2) }
            }
            _ => e,
        };
        seen.put(e, 0, r);
        r
    }

    /// Introduce the binders of `t` (reducing to expose them) as locals.
    pub fn forall_telescope_reducing(&mut self, t: Expr) -> R<(Vec<Expr>, Expr)> {
        let mut xs = Vec::new();
        let mut t = t;
        loop {
            t = self.telescope_run(t, &mut xs, true);
            let t2 = self.whnf(t)?;
            if !matches!(self.st.get(t2), E::Pi(..)) {
                return Ok((xs, t));
            }
            t = t2;
        }
    }
    pub fn forall_telescope(&mut self, t: Expr) -> (Vec<Expr>, Expr) {
        let mut xs = Vec::new();
        let t = self.telescope_run(t, &mut xs, true);
        (xs, t)
    }
    /// Introduce the consecutive binders at the head of `t`, instantiating
    /// each domain with the variables before it and the body once.
    pub fn telescope_run(&mut self, t: Expr, xs: &mut Vec<Expr>, inst: bool) -> Expr {
        let start = xs.len();
        let mut body = t;
        while let E::Pi(x, bi, d, b) = self.st.get(body) {
            let d = self.st.instantiate_rev(d, &xs[start..]);
            let h = if inst { self.push_local(x, d, None, bi, false) } else { self.push_local_raw(x, d, None, bi) };
            xs.push(h);
            body = b;
        }
        self.st.instantiate_rev(body, &xs[start..])
    }
    /// Positions of the instance-implicit binders of `t` (whnf-ing to expose binders).
    pub fn inst_binder_positions(&mut self, t: Expr) -> R<Vec<u32>> {
        if let Some(v) = self.caches.inst_pos.get(&t) {
            return Ok(v.clone());
        }
        let saved = self.lctx;
        let mut out = Vec::new();
        let mut xs = Vec::new();
        let mut cur = t;
        loop {
            let start = xs.len();
            let mut body = cur;
            while let E::Pi(_, bi, _, b) = self.st.get(body) {
                if bi == BI::Inst {
                    out.push(xs.len() as u32);
                }
                let n = Name::ANON;
                let h = self.push_local_raw(n, body, None, bi);
                xs.push(h);
                body = b;
            }
            if xs.len() == start {
                let w = self.whnf(cur)?;
                if !matches!(self.st.get(w), E::Pi(..)) {
                    break;
                }
                cur = w;
                continue;
            }
            let rest = self.st.instantiate_rev(body, &xs[start..]);
            let w = self.whnf(rest)?;
            if !matches!(self.st.get(w), E::Pi(..)) {
                break;
            }
            cur = w;
        }
        self.lctx = saved;
        self.caches.inst_pos.insert(t, out.clone());
        Ok(out)
    }

    /// `(class, number of arguments)` when every argument of `body` is an unassigned metavariable.
    fn star_key(&mut self, body: Expr) -> Option<(Name, usize)> {
        let b = self.instantiate_mvars(body);
        let (f, args) = self.st.app_args(b);
        let c = self.st.const_name(f)?;
        args.iter().all(|&a| matches!(self.st.get(a), E::MVar(_))).then_some((c, args.len()))
    }

    /// The global instances that may unify with `body`, in trying order, and whether one of them was left out
    /// for being hidden.
    fn global_candidates(&mut self, body: Expr) -> R<(Vec<Cand>, bool)> {
        let trie = self.inst_trie.clone();
        let found = self.inst_unify(&trie, body);
        let found = found?;
        let maybe_hidden = self.hidden_may_be_instance();
        // `getInstances`: in the public scope, an instance not in the public environment does not leak into it.
        let public = self.public_scope();
        let mut out = Vec::with_capacity(found.len());
        let mut hid = false;
        for &i in found.iter() {
            let e = &self.info.instances[i as usize];
            let (name, scope) = (e.name, e.scope);
            if (maybe_hidden && self.is_hidden(name)) || self.hidden_instances.contains(&name) {
                hid = true;
                continue;
            }
            if self.erased_insts.contains(&name) || scope.is_some_and(|ns| !self.active_ns.contains(&ns)) {
                continue;
            }
            if public && !self.contains_public(name) {
                continue;
            }
            let synth_order = self.info.instances[i as usize].synth_order.clone();
            let Some(nl) = self.instance_lparams(i) else { continue };
            out.push(Cand { val: CandVal::Const(name, nl), synth_order });
        }
        Ok((out, hid))
    }

    /// Notes that the search under way would have had the hidden target, so that what it finds is not shared:
    /// outside this declaration it would see the target.
    fn hidden_candidate(&self) {
        if self.searching > 0 {
            self.searched_hidden.set(true);
        }
    }

    pub(crate) fn get_instances(&mut self, ty: Expr) -> R<Vec<Cand>> {
        let saved = self.lctx;
        let lctx = self.lctx;
        let r = (|| {
            let (_, body) = self.forall_telescope_reducing(ty)?;
            let Some(class) = self.is_class(body)? else {
                return Err(Ex::error("type class instance expected"));
            };
            let reducible_class_field = self.opts.reducible_class_field;
            let cands = match self.star_key(body).map(|key| (key, reducible_class_field)) {
                Some(k) => match self.synth.scope(self.exporting).star_insts.get(&k) {
                    Some(c) => c.clone(),
                    None => {
                        let c = Rc::new(self.global_candidates(body)?);
                        self.synth.scope(self.exporting).star_insts.insert(k, c.clone());
                        c
                    }
                },
                None => {
                    debug_assert!(self.cfg.stuck_ex);
                    let body = self.instantiate_mvars(body);
                    // Zeta tracking, a custom unfolding predicate or a `zetaDeltaSet` make retrieval's reductions
                    // the scope's own, so its candidates are not kept.
                    match self.cache_settings() {
                        None => Rc::new(self.global_candidates(body)?),
                        Some(_) => {
                            let key = (body, reducible_class_field, self.defeq_config_key(), self.smart_unfolding);
                            match self.synth.scope(self.exporting).goal_insts.get(&key) {
                                Some(c) => c.clone(),
                                None => {
                                    let c = Rc::new(self.global_candidates(body)?);
                                    self.synth.scope(self.exporting).goal_insts.insert(key, c.clone());
                                    c
                                }
                            }
                        }
                    }
                }
            };
            if cands.1 {
                self.hidden_candidate();
            }
            let mut out = cands.0.clone();
            let mut locals = self.ctx_insts(lctx);
            locals.reverse();
            for x in locals {
                let xt = self.fvars[x as usize].ty;
                if self.is_class(xt)? != Some(class) {
                    continue;
                }
                let order = self.inst_binder_positions(xt)?;
                out.push(Cand { val: CandVal::FVar(x), synth_order: Rc::new(order) });
            }
            Ok(out)
        })();
        self.lctx = saved;
        r
    }

    /// `SynthInstance.main`: the search under `withCurrHeartbeats`, the core budget and the typeclass one counted from
    /// its start, a runtime error inside it (a spent budget, the recursion limit) reported as Lean does.
    fn tc_main_budgeted(&mut self, ty: Expr) -> R<Option<Cached>> {
        let now = self.heartbeats();
        let core_init = std::mem::replace(&mut self.hb.core_init, now);
        let synth_init = self.hb.synth_init.replace(now);
        let timeout = self.hb.timeout.take();
        let r = self.tc_main(ty);
        // A runtime error (`tryCatchRuntimeEx`) is reported as Lean's `throwError`, an ordinary error: an enclosing
        // search rethrows it as it is, and the spent budget it reported is no longer pending. So is an error a spent
        // budget ended, which a step that cannot fail (`whnf`) met first.
        let r = match r {
            Err(ex) => match ex.into_caught() {
                Err(runtime) => match runtime.catch_runtime() {
                    Ok(caught) => {
                        let text = caught.message().native_text().to_owned();
                        Err(self.failed_to_synthesize(ty, &text))
                    }
                    Err(interrupt) => Err(interrupt.raise()),
                },
                Ok(super::Caught::Error(m)) if self.hb.timeout.is_some() && !m.native_text().starts_with("failed to synthesize") => {
                    Err(self.failed_to_synthesize(ty, m.native_text()))
                }
                Ok(caught) => Err(caught.raise()),
            },
            r => r,
        };
        self.hb.core_init = core_init;
        self.hb.synth_init = synth_init;
        self.hb.timeout = self.hb.timeout.or(timeout);
        r
    }

    /// `throwError "failed to synthesize{indentExpr type}\n{ex.toMessageData}{useDiagnosticMsg}"`.
    fn failed_to_synthesize(&mut self, ty: Expr, text: &str) -> Ex {
        let tail = format!("\n{text}\n\nHint: Additional diagnostic information may be available using the `set_option diagnostics true` command.");
        self.hb.timeout = None;
        Ex::error(self.message_from_parts(vec![MsgData::Text("failed to synthesize".into()), MsgData::Indent(ty), MsgData::Text(tail)]))
    }

    fn tc_main(&mut self, ty: Expr) -> R<Option<Cached>> {
        let mvar = self.new_mvar(ty, MKind::Natural);
        let key = self.table_key(ty);
        let base = self.save();
        let mut s = Search { base, result: None, gstack: Vec::new(), rstack: Vec::new(), table: FxHashMap::default() };
        let snap = Snap::default();
        self.new_subgoal(&mut s, snap, key, mvar, Waiter::Root)?;
        loop {
            crate::units::unit(crate::units::Path::Synth);
            // `checkSystem`: the typeclass budget, checked between steps.
            if self.over_synth_budget() {
                return Err(self.limit_error("typeclass"));
            }
            if !crate::stack::ok() {
                return Err(self.limit_error("typeclass"));
            }
            if let Some((cn, ans)) = s.rstack.pop() {
                self.tc_resume(&mut s, cn, ans)?;
            } else if !s.gstack.is_empty() {
                self.tc_generate(&mut s)?;
            } else {
                return Ok(None);
            }
            if let Some(r) = s.result.take() {
                return Ok(Some(r));
            }
        }
    }

    fn new_subgoal(&mut self, s: &mut Search, snap: Snap, key: Expr, mvar: Expr, w: Waiter) -> R<()> {
        self.goto(&s.base, &snap);
        let E::MVar(m) = self.st.get(mvar) else { unreachable!() };
        let mt = self.mvars[m as usize].ty;
        let mt = self.instantiate_mvars(mt);
        let saved = self.lctx;
        self.lctx = self.mvars[m as usize].lctx;
        let candidates = self.trace_action(Class::Synth, |me| {
            let insts = me.get_instances(mt)?;
            let levels: Vec<Vec<Level>> = insts.iter().map(|c| match c.val {
                CandVal::Const(_, nl) => (0..nl).map(|_| me.new_lmvar()).collect(),
                CandVal::FVar(_) => Vec::new(),
            }).collect();
            me.trace_leaf(Class::Instances, |me| {
                MsgData::ExprArray(insts.iter().zip(&levels).map(|(inst, levels)| me.candidate_expr(inst, levels)).collect())
            });
            Ok((insts, levels))
        }, |me, result| {
            let found = result.as_ref().is_ok_and(|(insts, _)| !insts.is_empty());
            let goal = me.table_goal(mt);
            (crate::md![if found { "new goal " } else { "no instances for " }, goal], true)
        });
        self.lctx = saved;
        let (insts, levels) = candidates?;
        if insts.is_empty() {
            return Ok(());
        }
        let has = self.st.ex.has_any_mvar(mt);
        let snap = self.snapshot(&s.base);
        let n = insts.len();
        if self.trace_tc {
            eprintln!("TC new goal [{}] {} ({} instances)", s.table.len(), crate::pp::pp(self, mt, 5), n);
        }
        s.gstack.push(GNode { mvar, key, snap, insts, levels, idx: n, type_has_mvars: has });
        s.table.insert(key, Entry { waiters: vec![w], answers: Vec::new() });
        Ok(())
    }

    fn candidate_expr(&mut self, candidate: &Cand, levels: &[Level]) -> Expr {
        match candidate.val {
            CandVal::Const(n, _) => self.st.cnst(n, levels),
            CandVal::FVar(x) => self.st.fvar(x),
        }
    }

    fn tc_generate(&mut self, s: &mut Search) -> R<()> {
        let top = s.gstack.len() - 1;
        if s.gstack[top].idx == 0 {
            s.gstack.pop();
            return Ok(());
        }
        let key = s.gstack[top].key;
        if self.opts.canon_instances && !s.gstack[top].type_has_mvars
            && let Some(e) = s.table.get(&key)
            && e.answers.iter().any(|a| a.res.num_mvars == 0)
        {
            s.gstack.pop();
            return Ok(());
        }
        s.gstack[top].idx -= 1;
        let idx = s.gstack[top].idx;
        let inst = s.gstack[top].insts[idx].clone();
        let us = s.gstack[top].levels[idx].clone();
        let mvar = s.gstack[top].mvar;
        let snap = s.gstack[top].snap.clone();
        self.goto(&s.base, &snap);
        if self.trace_tc {
            let v = match inst.val {
                CandVal::Const(n, _) => self.st.cnst(n, &[]),
                CandVal::FVar(x) => self.st.fvar(x),
            };
            eprintln!("TC try {}", crate::pp::pp(self, v, 2));
        }
        let E::MVar(m) = self.st.get(mvar) else { unreachable!() };
        let trace_us = (self.trace_enabled(Class::Apply) || self.opts.trace_profiler).then(|| us.clone());
        let r = self.trace_action(Class::Apply, |me| {
            let Some(subgoals) = me.try_resolve(mvar, &inst, us)? else { return Ok(false) };
            let snap = me.snapshot(&s.base);
            me.consume(s, CNode { mvar, key, snap, subgoals, size: 0 })?;
            Ok(true)
        }, |me, result| {
            let value = me.candidate_expr(&inst, trace_us.as_deref().unwrap_or(&[]));
            let ty = me.instantiate_mvars(me.mvars[m as usize].ty);
            (crate::md!["apply ", value, " to ", ty], matches!(result, Ok(true)))
        });
        r.map(drop)
    }

    fn try_resolve(&mut self, mvar: Expr, inst: &Cand, us: Vec<Level>) -> R<Option<Vec<Expr>>> {
        if let CandVal::Const(name, _) = inst.val {
            self.record_instance(name);
        }
        let E::MVar(m) = self.st.get(mvar) else { unreachable!() };
        let mt = self.mvars[m as usize].ty;
        let saved = self.lctx;
        self.lctx = self.mvars[m as usize].lctx;
        let r = (|| {
            let lctx = self.lctx;
            let (xs, body) = self.forall_telescope_reducing(mt)?;
            // getSubgoals
            // The instance's type with its universe parameters `ps` still to be replaced by `us`.
            let (mut val, mut cur, mut ps, us) = match inst.val {
                CandVal::Const(n, _) => {
                    let c = self.find(n).expect("instance constant");
                    let (ty, ps) = (c.ty, c.lparams.clone());
                    (self.st.cnst(n, &us), ty, ps, us)
                }
                CandVal::FVar(x) => (self.st.fvar(x), self.fvars[x as usize].ty, Vec::new(), Vec::new()),
            };
            let mut mvars = Vec::new();
            // The binders of `cur` refer to `apps[start..]`, which are substituted lazily.
            let mut apps: Vec<Expr> = Vec::new();
            let mut start = 0;
            let mut lists = Vec::new();
            let ity = loop {
                if let E::Pi(_, _, d, b) = self.st.get(cur) {
                    let d = self.st.instantiate_rev_lparams_with(d, &apps[start..], &ps, &us, &mut lists);
                    let dt = self.mk_forall(&xs, d)?;
                    let mv = self.new_mvar_in(dt, lctx, MKind::Natural, Name::ANON);
                    let app = self.st.apps(mv, &xs);
                    val = self.st.app(val, app);
                    apps.push(app);
                    mvars.push(mv);
                    cur = b;
                    continue;
                }
                let t = self.st.instantiate_rev_lparams_with(cur, &apps[start..], &ps, &us, &mut lists);
                // An application of an inductive type, as a class is, is its own weak head normal form.
                let h = self.st.app_fn(t);
                if let Some(n) = self.st.const_name(h)
                    && matches!(self.const_kind(n), Some(crate::env::Kind::Induct { .. }))
                {
                    break t;
                }
                // `instTypeBody` is the type in weak head normal form.
                let t2 = self.whnf(t)?;
                if !matches!(self.st.get(t2), E::Pi(..)) {
                    break t2;
                }
                cur = t2;
                start = apps.len();
                ps.clear();
            };
            let subgoals: Vec<Expr> = inst.synth_order.iter().filter_map(|&i| mvars.get(i as usize).copied()).collect();
            for &g in &subgoals {
                let E::MVar(gm) = self.st.get(g) else { unreachable!() };
                self.mvars[gm as usize].instance_typed = true;
            }
            let i0 = if self.trace_tc { crate::instr::count() } else { 0 };
            self.trace_action(Class::TryResolve, |me| {
                let ok = me.is_def_eq(body, ity);
                if me.trace_tc {
                    let di = crate::instr::count() - i0;
                    eprintln!("TC   [{}K] {} =?= {} : {:?}", di / 1000, crate::pp::pp(me, body, 6), crate::pp::pp(me, ity, 6), ok);
                }
                if !ok? {
                    return Ok(None);
                }
                let lam = me.mk_lambda_eta_pub(&xs, val)?;
                let body_i = me.instantiate_mvars(body);
                if !me.st.has_mvar(body_i) {
                    if !me.is_assigned(m) {
                        me.assign(m, lam);
                    }
                } else if !me.is_def_eq(mvar, lam)? {
                    return Ok(None);
                }
                Ok(Some(subgoals))
            }, |me, result| {
                let lhs = me.instantiate_mvars(body);
                let rhs = me.instantiate_mvars(ity);
                (crate::md![lhs, " ≟ ", rhs], matches!(result, Ok(Some(_))))
            })
        })();
        self.lctx = saved;
        r
    }

    fn consume(&mut self, s: &mut Search, mut cn: CNode) -> R<()> {
        self.goto(&s.base, &cn.snap);
        cn.subgoals.retain(|&g| match self.st.get(g) {
            E::MVar(m) => !self.is_assigned(m),
            _ => true,
        });
        let Some(&g) = cn.subgoals.first() else {
            return self.add_answer(s, cn);
        };
        let E::MVar(gm) = self.st.get(g) else { unreachable!() };
        let gt = self.mvars[gm as usize].ty;
        let key = self.table_key(gt);
        if let Some(entry) = s.table.get_mut(&key) {
            for a in entry.answers.clone() {
                s.rstack.push((cn.clone(), a));
            }
            entry.waiters.push(Waiter::Consumer(cn));
            return Ok(());
        }
        if let Some((ty2, transformer)) = self.remove_unused_arguments(g)? {
            let key2 = self.table_key(ty2);
            if let Some(entry) = s.table.get(&key2) {
                let answers: Vec<Rc<Answer>> = entry.answers.clone();
                let mut transformed = Vec::new();
                for a in answers {
                    let v = self.instantiate_mvars(a.res.expr);
                    let tr = self.st.beta(transformer, &[v]);
                    let ty = self.infer(tr)?;
                    let key = self.synth_alpha_key(ty);
                    transformed.push(Rc::new(Answer { res: Cached { expr: tr, num_mvars: a.res.num_mvars, lparams: a.res.lparams.clone() }, ty, key, size: a.size }));
                }
                for a in transformed {
                    s.rstack.push((cn.clone(), a));
                }
                s.table.get_mut(&key2).unwrap().waiters.push(Waiter::Consumer(cn));
                return Ok(());
            }
            let lctx = self.mvars[gm as usize].lctx;
            let g2 = self.new_mvar_in(ty2, lctx, MKind::Natural, Name::ANON);
            let snap = self.snapshot(&s.base);
            let mut subgoals = vec![g2];
            subgoals.extend(cn.subgoals.iter().copied());
            let cn2 = CNode { mvar: cn.mvar, key: cn.key, snap: snap.clone(), subgoals, size: cn.size };
            return self.new_subgoal(s, snap, key2, g2, Waiter::Consumer(cn2));
        }
        let snap = cn.snap.clone();
        self.new_subgoal(s, snap, key, g, Waiter::Consumer(cn))
    }

    /// `removeUnusedArguments?`: the goal type without the binders its body
    /// does not use, and the function turning a solution of it into one of the goal.
    pub(crate) fn remove_unused_arguments(&mut self, g: Expr) -> R<Option<(Expr, Expr)>> {
        let E::MVar(gm) = self.st.get(g) else { return Ok(None) };
        let t = self.mvars[gm as usize].ty;
        let t = self.instantiate_mvars(t);
        let mut unused = false;
        let mut b = t;
        while let E::Pi(_, _, _, body) = self.st.get(b) {
            if !self.st.has_loose_bvar(body, 0) {
                unused = true;
                break;
            }
            b = body;
        }
        if !unused {
            return Ok(None);
        }
        let saved = self.lctx;
        self.lctx = self.mvars[gm as usize].lctx;
        let r = (|| {
            let (xs, body) = self.forall_telescope(t);
            let mut ys: Vec<Expr> = Vec::new();
            for &x in xs.iter().rev() {
                let xid = self.fvar_id(x);
                let used = self.depends_on_fvar(body, xid) || ys.iter().any(|&y| {
                    let yt = self.fvars[self.fvar_id(y) as usize].ty;
                    self.depends_on_fvar(yt, xid)
                });
                if used {
                    ys.insert(0, x);
                }
            }
            let ty2 = self.mk_forall(&ys, body)?;
            let fname = self.st.names.of("redf");
            let f = self.push_local_raw(fname, ty2, None, BI::Default);
            let fys = self.st.apps(f, &ys);
            let inner = self.mk_lambda_eta_pub(&xs, fys)?;
            let tr = self.mk_lambda_eta_pub(&[f], inner)?;
            self.trace_leaf(Class::UnusedArgs, |_| crate::md![t, "\nhas unused arguments, reduced type",
                MsgData::Indent(ty2), "\nTransformer", MsgData::Indent(tr)]);
            Ok(Some((ty2, tr)))
        })();
        self.lctx = saved;
        r
    }
    pub(crate) fn depends_on_fvar(&mut self, e: Expr, x: u32) -> bool {
        let e = self.instantiate_mvars(e);
        self.mentions_fvar_pub(e, x)
    }

    fn add_answer(&mut self, s: &mut Search, cn: CNode) -> R<()> {
        self.goto(&s.base, &cn.snap);
        let E::MVar(id) = self.st.get(cn.mvar) else { unreachable!() };
        let ty = self.mvars[id as usize].ty;
        if cn.size as u64 >= self.opts.synth_max_size {
            self.trace_leaf(Class::Answer, |me| {
                crate::md!["❌️ ", me.instantiate_mvars(ty), MsgData::Line,
                    format!("(size: {} ≥ {})", cn.size, me.opts.synth_max_size)]
            });
            return Ok(());
        }
        self.trace_action(Class::Answer, |me| me.insert_answer(s, cn), |me, _| {
            (me.instantiate_mvars(ty).into(), true)
        })
    }

    fn insert_answer(&mut self, s: &mut Search, cn: CNode) -> R<()> {
        let v = self.instantiate_mvars(cn.mvar);
        self.trace_leaf(Class::NewAnswer, |_| crate::md![format!("size: {}, val: ", cn.size), v]);
        let res = self.abstract_mvars(v)?;
        let ty = self.infer(res.expr)?;
        let key = self.synth_alpha_key(ty);
        let ans = Rc::new(Answer { res, ty, key, size: cn.size + 1 });
        let Some(entry) = s.table.get_mut(&cn.key) else { return Ok(()) };
        if entry.answers.iter().any(|a| a.key == ans.key) {
            return Ok(());
        }
        entry.answers.push(ans.clone());
        let n = entry.waiters.len();
        for i in 0..n {
            match &entry.waiters[i] {
                Waiter::Root => {
                    if ans.res.num_mvars == 0 {
                        s.result = Some(ans.res.clone());
                    } else {
                        self.trace_leaf(Class::Synth, |me| {
                            let value = me.open_abstract(&ans.res);
                            crate::md!["skip answer containing metavariables ", value]
                        });
                    }
                }
                Waiter::Consumer(c) => s.rstack.push((c.clone(), ans.clone())),
            }
        }
        Ok(())
    }

    fn tc_resume(&mut self, s: &mut Search, cn: CNode, ans: Rc<Answer>) -> R<()> {
        let g = cn.subgoals[0];
        self.goto(&s.base, &cn.snap);
        let E::MVar(gm) = self.st.get(g) else { unreachable!() };
        let saved = self.lctx;
        self.lctx = self.mvars[gm as usize].lctx;
        let val = self.open_abstract(&ans.res);
        self.lctx = saved;
        if !self.is_def_eq(g, val)? {
            return Ok(());
        }
        let E::MVar(parent) = self.st.get(cn.mvar) else { unreachable!() };
        let (goal, subgoal) = if self.trace_enabled(Class::Resume) || self.opts.trace_profiler {
            let after = self.snapshot(&s.base);
            self.goto(&s.base, &cn.snap);
            let goal = self.instantiate_mvars(self.mvars[parent as usize].ty);
            let subgoal = self.instantiate_mvars(self.mvars[gm as usize].ty);
            self.goto(&s.base, &after);
            (goal, subgoal)
        } else {
            (self.mvars[parent as usize].ty, self.mvars[gm as usize].ty)
        };
        let size = cn.size + ans.size;
        let cnode = CNode {
            mvar: cn.mvar, key: cn.key, snap: self.snapshot(&s.base),
            subgoals: cn.subgoals[1..].to_vec(), size,
        };
        self.trace_action(Class::Resume, |me| {
            me.trace_leaf(Class::Resume, |_| format!("size: {size}").into());
            me.consume(s, cnode)
        }, |me, _| {
            let answer = me.instantiate_mvars(ans.ty);
            let msg = crate::md!["propagating ", answer, " to subgoal ", subgoal, " of ", goal];
            (msg, true)
        })
    }

    /// Lean's `mkLambdaFVars xs v (etaReduce := true)`: `v`'s metavariables instantiated, and each binder, from the
    /// innermost out, dropped when its body is `f x` with `f` not mentioning `x` (`mkLambda'`).
    pub fn mk_lambda_eta_pub(&mut self, xs: &[Expr], v: Expr) -> R<Expr> {
        if xs.is_empty() {
            return Ok(v);
        }
        let v = self.instantiate_mvars(v);
        let r = self.mk_lambda(xs, v)?;
        Ok(self.eta_binders(r, xs.len()))
    }

    fn eta_binders(&mut self, e: Expr, n: usize) -> Expr {
        if n == 0 {
            return e;
        }
        let E::Lam(x, bi, t, old_body) = self.st.get(e) else { return e };
        let b = self.eta_binders(old_body, n - 1);
        if let E::App(f, a) = self.st.get(b)
            && matches!(self.st.get(a), E::BVar(0))
            && !self.st.has_loose_bvar(f, 0)
        {
            return self.st.lower_loose(f, 0, 1);
        }
        if b == old_body { e } else { self.st.lam(x, bi, t, b) }
    }

    /// Lean's `synthPending`: try to synthesize the instance metavariable `m` now.
    pub fn synth_pending(&mut self, m: u32) -> R<bool> {
        let d = &self.mvars[m as usize];
        if d.kind == MKind::SyntheticOpaque || self.is_assigned(m) {
            return Ok(false);
        }
        let ty = d.ty;
        let lctx = d.lctx;
        let saved = std::mem::replace(&mut self.lctx, lctx);
        let class = self.is_class(ty);
        if !matches!(class, Ok(Some(_))) {
            self.lctx = saved;
            return class.map(|_| false);
        }
        if self.synth.pending_depth > self.opts.max_synth_pending_depth {
            self.trace_leaf(Class::Pending, |_| "too many nested synthPending invocations".into());
            self.record_synth_pending_failure(ty);
            self.lctx = saved;
            return Ok(false);
        }
        self.synth.pending_depth += 1;
        self.trace_leaf(Class::Pending, |me| crate::md!["synthPending ", me.st.mvar(m)]);
        let r = self.synth_instance(ty);
        self.lctx = saved;
        self.synth.pending_depth -= 1;
        match r {
            Ok(Some(v)) => {
                if self.is_assigned(m) {
                    return Ok(false);
                }
                self.assign(m, v);
                Ok(true)
            }
            Ok(None) => Ok(false),
            Err(ex) if ex.is_stuck() => Ok(false),
            Err(e) => Err(e),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Store};

    #[test]
    fn synthesis_key_survives_persisting_the_type() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let class = m.st.names.of("PersistentClass");
        let level = m.st.lv.param(m.st.names.of("u"));
        let class = m.st.cnst(class, &[level]);
        let value = m.st.nat_lit(37);
        let ty = m.st.app(class, value);
        let before = m.synth_alpha_key(ty);
        let persisted = m.st.persist(ty).unwrap();
        assert_eq!(ty, persisted, "a closed term is made persisted");
        assert_eq!(before, m.synth_alpha_key(persisted));
        let rebuilt = m.st.app(class, value);
        assert_eq!(before, m.synth_alpha_key(rebuilt));
    }

    #[test]
    fn cached_instance_retains_the_first_alpha_equivalent_type() {
        use crate::{env::{Const, Kind}, info::ClassInfo};
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let prop = m.st.prop();
        let function = m.st.pi(Name::ANON, BI::Default, prop, prop);
        let class = m.n("Class");
        let class_type = m.st.pi(Name::ANON, BI::Default, function, prop);
        m.env.push(Const { name: class, lparams: vec![], ty: class_type, kind: Kind::Axiom, unsafe_: false });
        m.info.classes.insert(class, ClassInfo::default());
        let class_expr = m.st.cnst(class, &[]);
        let body = m.st.bvar(0);
        let x = m.n("first");
        let y = m.n("second");
        let first = m.st.lam(x, BI::Default, prop, body);
        let second = m.st.lam(y, BI::Implicit, prop, body);
        let first_type = m.st.app(class_expr, first);
        let second_type = m.st.app(class_expr, second);
        let instance = m.n("instance");
        m.env.push(Const { name: instance, lparams: vec![], ty: first_type, kind: Kind::Axiom, unsafe_: false });
        let value = m.st.cnst(instance, &[]);
        let first_key = m.synth_alpha_key(first_type);
        m.synth.cache.insert((m.synth.view, vec![], first_key, 0, m.synth_cache_flags()), Some(Cached { expr: value, num_mvars: 0, lparams: vec![] }));
        assert_eq!(m.synth_instance(second_type).unwrap(), Some(value));
        assert_eq!(m.table_key(first_type), m.table_key(second_type));
        let different = m.st.lam(y, BI::Default, prop, prop);
        let different = m.st.app(class_expr, different);
        assert_ne!(m.table_key(first_type), m.table_key(different));
    }

    /// Lean runs a nonempty `zetaDeltaSet` and zeta tracking on fresh caches (`withFreshCache`): instance answers
    /// found under a set are keyed by it, and those found under tracking leave with it.
    #[test]
    fn instance_answers_stay_in_a_scope_on_fresh_caches() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let outside = m.synth_cache_flags();
        let saved = m.enter_zeta_delta(false, std::iter::once(0).collect());
        let first = m.synth_cache_flags();
        m.exit_zeta_delta(saved);
        let saved = m.enter_zeta_delta(false, [0, 1].into_iter().collect());
        let second = m.synth_cache_flags();
        m.exit_zeta_delta(saved);
        assert!(outside != first && outside != second && first != second);
        assert_eq!(outside, m.synth_cache_flags());
        let prop = m.st.prop();
        let outer = (m.synth.view, vec![], prop, 0, outside);
        m.synth.cache.insert(outer.clone(), None);
        let saved = m.enter_zeta_tracking();
        assert!(m.synth.cache.is_empty());
        let bvar = m.st.bvar(0);
        let inner = (m.synth.view, vec![], bvar, 0, outside);
        m.synth.cache.insert(inner.clone(), None);
        m.exit_zeta_tracking(saved);
        assert!(m.synth.cache.contains_key(&outer) && !m.synth.cache.contains_key(&inner));
    }

    #[test]
    fn abstract_shared_dependent_metavariables_preserves_binder_order() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let u = m.new_lmvar();
        let sort = m.st.sort(u);
        let a = m.new_mvar(sort, MKind::Natural);
        let b = m.new_mvar(a, MKind::Natural);
        let eq = m.st.cnst(m.k.eq, &[u]);
        let mut body = m.st.apps(eq, &[a, b, b]);
        let and = m.n("And");
        let and = m.st.cnst(and, &[]);
        for _ in 0..18 {
            body = m.st.apps(and, &[body, body]);
        }
        let ctx = m.lctx;
        let result = m.abstract_mvars(body).unwrap();
        assert_eq!(m.lctx, ctx);
        assert_eq!(result.num_mvars, 2);
        assert_eq!(result.lparams.len(), 1);
        let u = m.st.lv.param(result.lparams[0]);
        let sort = m.st.sort(u);
        let a = m.st.bvar(1);
        let b = m.st.bvar(0);
        let eq = m.st.cnst(m.k.eq, &[u]);
        let mut expected = m.st.apps(eq, &[a, b, b]);
        for _ in 0..18 {
            expected = m.st.apps(and, &[expected, expected]);
        }
        let inner = m.st.lam(Name::ANON, BI::Default, b, expected);
        let expected = m.st.lam(Name::ANON, BI::Default, sort, inner);
        assert_eq!(result.expr, expected);
    }

    #[test]
    fn abstracting_equal_answers_gives_equal_results() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let abstract_sort = |m: &mut Meta| {
            let u = m.new_lmvar();
            let sort = m.st.sort(u);
            m.abstract_mvars(sort).unwrap()
        };
        let first = abstract_sort(&mut m);
        let second = abstract_sort(&mut m);
        assert_eq!(first.lparams, second.lparams);
        assert_eq!(first.expr, second.expr);
    }
}
