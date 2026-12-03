//! Checkpoints for an outer weak-head reduction.
use super::*;

/// Admission only chooses whether to checkpoint an ordinary WHNF call. Learning
/// a head or disarming it after a miss never supplies a result, cached verdict
/// or error. Either checkpoint choice must be valid for the same input.
pub(super) struct Admission {
    pub(super) head: Option<Name>,
    pub(super) observe_at: usize,
}

impl Admission {
    pub(super) fn new(entry_values: usize) -> Self {
        Self {
            head: None,
            observe_at: entry_values.saturating_add(128 * 1024),
        }
    }
}

/// The latest successful evaluation at this hash position. Stored IDs are valid
/// until the surrounding reduction commits or restores its checkpoint.
#[derive(Clone, Copy)]
pub(super) struct Evaluation {
    env: EnvId,
    expr: Expr,
    value: V,
}

const WINDOW_BITS: u32 = 16;

/// Every semantic ID held by a caller or an outer frame precedes this checkpoint.
/// Immutable value, spine and environment edges point into the prefix they were
/// created in. The mutable edges are slot observations, pruning hints and the
/// interning and checking caches below, including the engine's local caches.
/// Reuse of suffix IDs is safe only after restoring all of those roots and
/// checking that the successful result is itself in the old prefix.
pub(super) struct ReductionCheckpoint {
    #[cfg(any(debug_assertions, test))]
    terms: (usize, usize),
    vals: Vec<Slot>,
    spines: usize,
    spine_args: usize,
    envs: Vec<EnvNode>,
    frame_values: usize,
    frame_ids: EnvIndex,
    exact_vars: FxHashMap<Expr, Vec<u32>>,
    sparse_envs: FxHashMap<(u32, Vec<(u32, V)>), EnvId>,
    sparse_keys: Table<EnvId>,
    complete_envs: Table<()>,
    sparse_bytes: usize,
    nats: usize,
    nat_ids: FxHashMap<Arc<BigUint>, V>,
    substs: usize,
    locals: usize,
    neus: NeuIndex,
    heads: Table<V>,
    vars: Table<V>,
    sorts: Table<V>,
    extended: EnvIndex,
    subst_ids: Table<u32>,
    local_ids: FxHashMap<(u32, u32, Expr, Option<Expr>), V>,
    literals: FxHashMap<Expr, V>,
    subst_levels: Table<Level>,
    subst_lists: Table<List>,
    eval: Table<V>,
    consts: Table<V>,
    const_infer: Table<(V, List, u32)>,
    const_subst_lists: Table<List>,
    const_types: FxHashMap<(Name, List), V>,
    unfolded: FxHashMap<(Name, List), V>,
    rules: FxHashMap<(Name, Expr, u32), V>,
    infer: Table<(V, u32)>,
    types: FxHashMap<V, V>,
    checked: Table<V>,
    string_types: FxHashMap<(Expr, u32), V>,
    props: FxHashMap<V, bool>,
    closed: Vec<Option<bool>>,
    equal: [Table<()>; 2],
    unequal: [Table<()>; 2],
    incongruent: [Table<()>; 2],
    local_infer: Table<V>,
    local_eval: Table<V>,
    local_values: Vec<Option<V>>,
}

impl ReductionCheckpoint {
    pub(super) fn new(en: &Engine<'_>) -> Self {
        // Levels, level lists and syntax-only facts keep their stable IDs on
        // either outcome. Classify every Store field here when the store changes.
        let Store {
            u: _,
            level_eqs: _,
            imported: _,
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
            lists: _,
            list1: _,
            list2: _,
            list_ids: _,
            nats,
            nat_ids,
            substs,
            locals,
            neus,
            heads,
            vars,
            insts: _,
            sorts,
            prop_val: _,
            extended,
            subst_ids,
            local_ids,
            context: _,
            literals,
            subst_levels,
            subst_lists,
            eval,
            consts,
            const_infer,
            const_lists: _,
            const_subst_lists,
            const_types,
            unfolded,
            rules,
            infer,
            types,
            checked,
            string_types,
            props,
            closed,
            equal,
            unequal,
            incongruent,
            scopes: _,
            last_scope: _,
            native: _,
            signatures: _,
            generation: _,
        } = &en.s;
        Self {
            #[cfg(any(debug_assertions, test))]
            terms: en.t.checkpoint(),
            vals: vals.clone(),
            spines: spines.len(),
            spine_args: spine_args.len(),
            envs: envs.clone(),
            frame_values: frame_values.len(),
            frame_ids: frame_ids.clone(),
            exact_vars: exact_vars.clone(),
            sparse_envs: sparse_envs.clone(),
            sparse_keys: sparse_keys.clone(),
            complete_envs: complete_envs.clone(),
            sparse_bytes: *sparse_bytes,
            nats: nats.len(),
            nat_ids: nat_ids.clone(),
            substs: substs.len(),
            locals: locals.len(),
            neus: neus.clone(),
            heads: heads.clone(),
            vars: vars.clone(),
            sorts: sorts.clone(),
            extended: extended.clone(),
            subst_ids: subst_ids.clone(),
            local_ids: local_ids.clone(),
            literals: literals.clone(),
            subst_levels: subst_levels.clone(),
            subst_lists: subst_lists.clone(),
            eval: eval.clone(),
            consts: consts.clone(),
            const_infer: const_infer.clone(),
            const_subst_lists: const_subst_lists.clone(),
            const_types: const_types.clone(),
            unfolded: unfolded.clone(),
            rules: rules.clone(),
            infer: infer.clone(),
            types: types.clone(),
            checked: checked.clone(),
            string_types: string_types.clone(),
            props: props.clone(),
            closed: closed.clone(),
            equal: equal.clone(),
            unequal: unequal.clone(),
            incongruent: incongruent.clone(),
            local_infer: en.local_infer.clone(),
            local_eval: en.local_eval.clone(),
            local_values: en.local_values.clone(),
        }
    }

    pub(super) fn restore(mut self, en: &mut Engine<'_>, input: V, output: V) {
        debug_assert!((input.0 as usize) < self.vals.len());
        debug_assert!(
            (output.0 as usize) < self.vals.len(),
            "reduction result escapes its checkpoint"
        );
        let s = &mut en.s;
        self.neus.match_capacity(&s.neus, |id| {
            neu_hash_of(&self.vals, &s.spines, &s.spine_args, id)
        });
        self.eval.match_capacity(&s.eval);
        self.extended.match_capacity(&s.extended, |id| {
            let env = self.envs[id.0 as usize];
            binding_hash(env.parent, env.value)
        });
        self.frame_ids.match_capacity(&s.frame_ids, |id| {
            let f = self.envs[id.0 as usize];
            let start = f.frame_start as usize;
            let end = start + f.presence.count_ones() as usize;
            frame_hash(f.subst, f.presence, &s.frame_values[start..end])
        });
        s.vals.truncate(self.vals.len());
        s.vals.copy_from_slice(&self.vals);
        s.spines.truncate(self.spines);
        s.spine_args.truncate(self.spine_args);
        s.envs.truncate(self.envs.len());
        s.envs.copy_from_slice(&self.envs);
        s.frame_values.truncate(self.frame_values);
        s.frame_ids = self.frame_ids;
        s.exact_vars = self.exact_vars;
        s.sparse_envs = self.sparse_envs;
        s.sparse_keys = self.sparse_keys;
        s.complete_envs = self.complete_envs;
        s.sparse_bytes = self.sparse_bytes;
        s.nats.truncate(self.nats);
        s.nat_ids = self.nat_ids;
        s.substs.truncate(self.substs);
        s.locals.truncate(self.locals);
        s.neus = self.neus;
        s.heads = self.heads;
        s.vars = self.vars;
        s.insts.clear();
        s.sorts = self.sorts;
        s.prop_val = UNUSED;
        s.extended = self.extended;
        s.subst_ids = self.subst_ids;
        s.local_ids = self.local_ids;
        s.literals = self.literals;
        s.subst_levels = self.subst_levels;
        s.subst_lists = self.subst_lists;
        s.eval = self.eval;
        s.consts = self.consts;
        s.const_infer = self.const_infer;
        s.const_subst_lists = self.const_subst_lists;
        s.const_types = self.const_types;
        s.unfolded = self.unfolded;
        s.rules = self.rules;
        s.infer = self.infer;
        s.types = self.types;
        s.checked = self.checked;
        s.string_types = self.string_types;
        s.props = self.props;
        s.closed = self.closed;
        s.equal = self.equal;
        s.unequal = self.unequal;
        s.incongruent = self.incongruent;
        en.local_infer = self.local_infer;
        en.local_eval = self.local_eval;
        en.local_values = self.local_values;
        // Both endpoints are live in the restored prefix.
        s.vals[input.0 as usize].whnf_or_domain = output.0;
        #[cfg(any(debug_assertions, test))]
        en.assert_reduction_roots(self.terms);
    }
}

impl Engine<'_> {
    /// Check all surviving semantic edges against the restored arenas. Expression
    /// and term-level universe nodes are append-only and WHNF does no read-back:
    /// even the original term roots remain exactly the pre-reduction prefix.
    #[cfg(any(debug_assertions, test))]
    fn assert_reduction_roots(&self, terms: (usize, usize)) {
        assert_eq!(self.t.checkpoint(), terms);
        assert_eq!(self.first_trial_env, NONE);
        assert!(self.trial_evals.is_empty());
        let s = &self.s;
        let value = |v: V| (v.0 as usize) < s.vals.len();
        let env = |e: EnvId| (e.0 as usize) < s.envs.len();
        let expr = |e: Expr| (e as usize) < terms.0;
        let level = |l: Level| (l as usize) < s.u.levels.len();
        let list = |l: List| (l.0 as usize) < s.lists.len();
        let subst = |k: u32| k == NONE || (k as usize) < s.substs.len();
        for slot in &s.vals {
            assert!(slot.red >= STUCK || value(V(slot.red)));
            assert!(slot.whnf_or_domain == NONE || value(V(slot.whnf_or_domain)));
            assert!(match slot.val {
                // Check every slot, independently of who returned it or whether it is interned.
                Val::Nat(i) => (i as usize) < s.nats.len(),
                Val::Neutral(head, spine) =>
                    (spine as usize) < s.spines.len()
                        && match head {
                            Head::Var(_, ty) => value(ty),
                            Head::Local(i) => (i as usize) < s.locals.len(),
                            Head::Proj(_, _, r) => value(r),
                            Head::Const(_, l, _) => list(l),
                        },
                Val::Lam(d, e, b) | Val::Pi(d, e, b) => expr(d) && env(e) && expr(b),
                Val::LamType(d, e, b) => value(d) && env(e) && expr(b),
                Val::Sort(l) => level(l),
                Val::Str(e) => expr(e),
                Val::Unused => true,
            });
        }
        for n in &s.envs {
            assert!(env(n.parent) && env(n.base) && env(n.pruned) && subst(n.subst));
            if n.frame_start == NONE {
                assert!(value(n.value));
            } else if is_dense_frame(n.frame_start) {
                let start = (n.frame_start & !DENSE_FRAME) as usize;
                assert!(start <= s.frame_values.len());
                assert!((n.len as usize) <= s.frame_values.len() - start);
            } else {
                assert!((n.frame_start as usize) <= s.frame_values.len());
                assert!(
                    n.presence.count_ones() as usize
                        <= s.frame_values.len() - n.frame_start as usize
                );
            }
        }
        assert!(s.frame_values.iter().copied().all(value));
        assert!(
            s.spines
                .iter()
                .all(|n| (n.start as usize) + (n.len as usize) <= s.spine_args.len())
        );
        assert!(s.spine_args.iter().copied().all(value));
        assert!(s.substs.iter().all(|x| env(x.root) && list(x.levels)));
        assert!(
            s.locals
                .iter()
                .all(|x| value(x.ty) && value(x.head) && x.value.is_none_or(expr))
        );
        assert!(s.nat_ids.iter().all(|(n,&v)| value(v) && matches!(s.vals[v.0 as usize].val, Val::Nat(i) if Arc::ptr_eq(&s.nats[i as usize], n))));

        // These tables keep additions made during WHNF. Their payloads belong to
        // the stable level/list and frozen syntax domains. Scopes, signatures
        // and arithmetic authorizations carry only names, flags, ordinals and masks.
        assert!(s.level_eqs.keys().all(|&(a, b)| level(a) && level(b)));
        assert!(
            s.imported
                .all_entries(|_, a, b| (a as usize) < terms.1 && level(b))
        );
        assert!(s.lists.iter().all(|ls| ls.iter().copied().all(level)));
        assert!(
            s.list_ids
                .iter()
                .all(|(ls, &l)| list(l) && ls == &s.lists[l.0 as usize])
        );
        assert!(s.const_lists.all_entries(|_, e, l| expr(e) && list(l)));
        assert!(
            s.const_subst_lists
                .all_entries(|k, e, l| subst(k) && expr(e) && list(l))
        );
        assert!(
            self.locals
                .iter()
                .all(|&(ty, e)| expr(ty) && e.is_none_or(expr))
        );
        assert!(self.local_binders.iter().all(|&(_, e)| expr(e)));

        // A packed key can hold a semantic ID on either side.
        let ev = |e, t, v| env(EnvId(e)) && expr(t) && value(v);
        assert!(
            s.eval.all_entries(ev)
                && self.local_eval.all_entries(ev)
                && self.local_infer.all_entries(ev)
        );
        assert!(self.local_values.iter().flatten().copied().all(value));
        assert!(s.neus.ids_below(s.vals.len()));
        assert!(s.extended.ids_below(s.envs.len()) && s.frame_ids.ids_below(s.envs.len()));
        assert!(
            s.sparse_keys
                .all_entries(|e, t, v| env(EnvId(e)) && expr(t) && env(v))
        );
        assert!(s.complete_envs.all_entries(|_, e, _| env(EnvId(e))));
        assert!(
            s.sparse_envs
                .iter()
                .all(|((k, vs), &e)| subst(*k) && env(e) && vs.iter().all(|&(_, v)| value(v)))
        );
        assert!(s.heads.all_entries(|_, l, v| list(List(l)) && value(v)));
        assert!(s.vars.all_entries(|_, t, v| value(V(t)) && value(v)));
        assert!(s.sorts.all_entries(|_, l, v| level(l) && value(v)));
        assert!(s.subst_ids.all_entries(|_, l, k| list(List(l)) && subst(k)));
        assert!(
            s.local_ids
                .iter()
                .all(|(&(_, _, t, e), &v)| expr(t) && e.is_none_or(expr) && value(v))
        );
        assert!(s.literals.iter().all(|(&e, &v)| expr(e) && value(v)));
        assert!(
            s.subst_levels
                .all_entries(|k, l, r| subst(k) && level(l) && level(r))
        );
        assert!(
            s.subst_lists
                .all_entries(|k, l, r| subst(k) && list(List(l)) && list(r))
        );
        assert!(
            s.consts
                .all_entries(|k, e, v| subst(k) && expr(e) && value(v))
        );
        assert!(
            s.const_infer
                .all_entries(|k, e, (v, l, _)| subst(k) && expr(e) && value(v) && list(l))
        );
        for table in [&s.const_types, &s.unfolded] {
            assert!(table.iter().all(|(&(_, l), &v)| list(l) && value(v)));
        }
        assert!(
            s.rules
                .iter()
                .all(|(&(_, e, l), &v)| expr(e) && list(List(l)) && value(v))
        );
        assert!(s.infer.all_entries(|e, t, (v, _)| ev(e, t, v)));
        assert!(s.types.iter().all(|(&a, &b)| value(a) && value(b)));
        assert!(s.checked.all_entries(|v, _, t| value(V(v)) && value(t)));
        assert!(
            s.string_types
                .iter()
                .all(|(&(e, _), &v)| expr(e) && value(v))
        );
        assert!(s.props.keys().copied().all(value) && s.closed.len() <= s.vals.len());
        for table in s.equal.iter().chain(&s.unequal).chain(&s.incongruent) {
            assert!(table.all_entries(|a, b, _| value(V(a)) && value(V(b))));
        }
    }

    /// Execute the ordinary reduction with its usual exact interning and caches.
    /// A fresh result or a diagnostic can name suffix objects, so it commits
    /// the whole reduction. An old result can retain just the input's WHNF stamp.
    #[cold]
    pub(super) fn scoped_whnf(&mut self, v: V) -> Result<V> {
        debug_assert!(self.in_whnf && self.probe.is_none());
        let checkpoint = ReductionCheckpoint::new(self);
        self.first_trial_env = id(self.s.envs.len());
        self.trial_evals.resize(
            1 << WINDOW_BITS,
            Evaluation {
                env: EnvId(NONE),
                expr: 0,
                value: UNUSED,
            },
        );
        let result = self.whnf_walk(v);
        if !self.can_reclaim(checkpoint.vals.len(), &result) {
            self.admission.head = None;
        }
        self.first_trial_env = NONE;
        // A local created during the reduction keeps its row: a derivation of the
        // old result may have materialized it, so only local-free regions roll back.
        if let Ok(out) = &result
            && (out.0 as usize) < checkpoint.vals.len()
            && self.s.locals.len() == checkpoint.locals
        {
            self.trial_evals.clear();
            checkpoint.restore(self, v, *out);
        } else {
            for entry in self.trial_evals.drain(..) {
                if entry.env.0 != NONE {
                    self.s
                        .eval
                        .insert(pack(entry.env.0, entry.expr), entry.value);
                }
            }
        }
        result
    }

    /// New environments cannot hit the evaluation memo's pre-region rows.
    /// A collision forgets a successful evaluation. An exact key remains
    /// necessary for every hit; applications and environments still intern normally.
    pub(super) fn scoped_eval(&mut self, env: EnvId, expr: Expr) -> Result<V> {
        let hash = pack(env.0, expr).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let i = (hash >> (64 - WINDOW_BITS)) as usize;
        let entry = self.trial_evals[i];
        if entry.env == env && entry.expr == expr {
            return Ok(entry.value);
        }
        let value = self.guarded(|en| en.eval_compound(env, expr))?;
        self.trial_evals[i] = Evaluation { env, expr, value };
        Ok(value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_an_old_whnf_result_reclaims_the_region() {
        for old_result in [false, true] {
            let mut environment = Environment::new();
            let mut terms = Terms::new();
            let prop = terms.node(Node::Sort(0));
            let bound = terms.node(Node::Bound(0));
            let rhs = terms.node(Node::Let(prop, prop, bound));
            let name = environment.name("testReduction");
            environment
                .insert(Decl {
                    name,
                    params: crate::expr_ast::UniverseArgs::new(Vec::new()),
                    ty: prop,
                    kind: Kind::Definition {
                        value: rhs,
                        hints: Hints::Abbrev,
                    },
                    unsafe_: false,
                    partial: false,
                    identity: None,
                })
                .unwrap();
            let mut en = Engine::new(
                terms,
                None,
                None,
                &environment,
                &crate::synthetic::Context::LIVE,
                Store::default(),
                vec![],
                false,
                false,
            );
            let input = en.constant(name, List(0));
            if old_result {
                en.sort(0);
            }
            let values = en.s.vals.len();
            let envs = en.s.envs.len();
            en.admission.head = Some(name);
            en.in_whnf = true;
            let output = en.scoped_whnf(input).ok().unwrap();
            en.in_whnf = false;
            assert!(matches!(en.view().val(output), Val::Sort(0)));
            assert_eq!(en.whnf(input).ok(), Some(output));
            assert!(en.trial_evals.is_empty());
            assert_eq!(en.admission.head, None);
            if old_result {
                assert_eq!(en.s.vals.len(), values);
                assert_eq!(en.s.envs.len(), envs);
                assert!(!en.s.unfolded.contains_key(&(name, List(0))));
                assert_eq!(en.s.vals[input.0 as usize].red, NONE);
            } else {
                assert!(output.0 as usize >= values);
                assert_eq!(en.s.unfolded.get(&(name, List(0))), Some(&output));
                assert_eq!(en.s.envs.len(), envs + 1);
                assert_eq!(en.extend(ROOT, output).0 as usize, envs);
                assert_eq!(en.s.envs.len(), envs + 1);
            }
        }
    }
    #[test]
    fn rollback_preserves_every_old_nat_payload_across_slot_reuse() {
        let environment = Environment::new();
        let mut t = Terms::new();
        let prop = t.node(Node::Sort(0));
        let temporary = t.node(Node::Nat(Arc::new(123_u32.into())));
        let seven = t.node(Node::Nat(Arc::new(7_u32.into())));
        let body = t.node(Node::Let(prop, temporary, seven));
        let mut en = Engine::new(
            t,
            None,
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        );
        let answer = en.nat(7_u32.into());
        let unrelated = en.nat(99_u32.into());
        // An old slot can denote a payload independently of the interning hint
        // that points at the first slot for that number.
        let alias = en.push(en.view().val(unrelated));
        let local = en.push_local(prop, Some(body));
        let v = en.local(local).ok().unwrap();
        let payloads = en.s.nats.clone();
        let suffix = en.s.vals.len();
        en.in_whnf = true;
        assert_eq!(en.scoped_whnf(v).ok(), Some(answer));
        en.in_whnf = false;
        assert_eq!(en.s.nats.len(), payloads.len());
        assert!(
            payloads
                .iter()
                .zip(&en.s.nats)
                .all(|(old, kept)| Arc::ptr_eq(old, kept))
        );
        assert!(!en.s.nat_ids.contains_key(&BigUint::from(123_u32)));
        let replacement = en.nat(456_u32.into());
        assert_eq!(replacement.0 as usize, suffix);
        assert!(matches!(en.view().val(replacement), Val::Nat(i) if i as usize == payloads.len()));
        for v in [unrelated, alias] {
            assert_eq!(en.view().nat_value(v), Some(&99_u32.into()));
        }
        assert_eq!(en.view().nat_value(answer), Some(&7_u32.into()));
    }

    #[test]
    fn retained_universe_lists_and_term_roots_survive_reuse_of_suffix_ids() {
        let mut environment = Environment::new();
        let mut t = Terms::new();
        let prop = t.node(Node::Sort(0));
        let one = t.succ(0);
        let param = environment.name("u");
        let u = t.level(Univ::Param(param));
        let sort_u = t.node(Node::Sort(u));
        let function_ty = t.node(Node::Pi(sort_u, sort_u));
        let f = environment.name("f");
        environment
            .insert(Decl {
                name: f,
                params: crate::term::universe_args(&[param]),
                ty: function_ty,
                kind: Kind::Axiom,
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap();
        let head = t.constant(f, &[one]);
        let application = t.app(head, prop);
        let body = t.node(Node::Let(sort_u, application, prop));
        t.freeze();
        let mut en = Engine::new(
            t,
            None,
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        );
        let local = en.push_local(prop, Some(body));
        let input = en.local(local).ok().unwrap();
        let output = en.sort(0);
        let syntax = en.t.checkpoint();
        let suffix = en.s.vals.len();
        let initial_neus = en.s.neus.len();
        assert!(en.s.const_lists.get(u64::from(head)).is_none());
        en.in_whnf = true;
        assert_eq!(en.scoped_whnf(input).ok(), Some(output));
        en.in_whnf = false;
        assert_eq!(en.t.checkpoint(), syntax);
        assert_eq!(en.locals[local as usize].1, Some(body));
        assert_eq!(en.s.neus.len(), initial_neus);
        let list = en.s.const_lists.get(u64::from(head)).unwrap();
        let level = en.s.imported.get(u64::from(one)).unwrap();
        assert_eq!(en.view().levels(list), &[level]);
        assert!(en.s.heads.get(pack(f, list.0)).is_none());
        assert!(en.s.eval.get(pack(ROOT.0, application)).is_none());
        let replacement = en.nat(11_u32.into());
        assert_eq!(replacement.0 as usize, suffix);
        let rebuilt = en.eval(ROOT, application).ok().unwrap();
        assert!(matches!(en.view().val(rebuilt),
            Val::Neutral(Head::Const(n,l,_), sp) if n==f && l==list && en.view().args(sp)==[output]));
        assert_eq!(en.whnf(input).ok(), Some(output));
        en.assert_reduction_roots(syntax);
    }

    #[test]
    fn old_whnf_result_commits_a_local_materialized_in_an_ignored_let_rhs() {
        let mut environment = Environment::new();
        let mut t = Terms::new();
        let one = t.succ(0);
        let ty = t.node(Node::Sort(one));
        let prop = t.node(Node::Sort(0));
        let unary = t.node(Node::Pi(ty, ty));
        let arg = t.node(Node::Bound(0));

        // f := fun g => let _ := g Prop; Prop
        let ignored = t.app(arg, prop);
        let body = t.node(Node::Let(ty, ignored, prop));
        let f_value = t.node(Node::Lam(unary, body));
        let f = environment.name("f");
        environment
            .insert(Decl {
                name: f,
                params: crate::expr_ast::UniverseArgs::new(Vec::new()),
                ty: t.node(Node::Pi(unary, ty)),
                kind: Kind::Definition {
                    value: f_value,
                    hints: Hints::Abbrev,
                },
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap();

        // g applies the frame local x repeatedly. Evaluating the closure leaves
        // x unmaterialized until f forces g Prop inside its reduction.
        let x = t.node(Node::Free(0));
        let step = t.app(x, arg);
        let mut body = arg;
        const APPLICATIONS: usize = 16 * 1024;
        for _ in 0..APPLICATIONS {
            body = t.node(Node::Let(ty, step, body));
        }
        let g = t.node(Node::Lam(ty, body));
        let f = t.constant(f, &[]);
        let application = t.app(f, g);
        t.freeze();
        let mut en = Engine::new(
            t,
            None,
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        );
        let index = en.push_local(unary, None);
        assert_eq!(index, 0);
        let key = (en.s.context, index, unary, None);
        let local_ty = en.eval(ROOT, unary).ok().unwrap();
        let expected = en.sort(0);
        let input = en.eval(ROOT, application).ok().unwrap();
        let prefix = en.s.vals.len();
        assert!(en.s.locals.is_empty() && !en.s.local_ids.contains_key(&key));

        en.in_whnf = true;
        assert_eq!(en.scoped_whnf(input).ok(), Some(expected));
        en.in_whnf = false;

        assert_eq!(en.s.locals.len(), 1);
        let row = &en.s.locals[0];
        assert_eq!((row.index, row.ty, row.value), (index, local_ty, None));
        assert_eq!(en.s.local_ids.get(&key), Some(&row.head));
        assert!(matches!(
            en.view().val(row.head),
            Val::Neutral(Head::Local(0), 0)
        ));
        assert!(row.head.0 as usize >= prefix);
        assert!(en.s.vals.len() - prefix >= APPLICATIONS);
    }
}
