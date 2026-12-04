//! Lean's `Simp.mainCore` on the native simp. The simp context Lean code hands it maps onto a native one: its
//! simp sets are the extensions' states with theorems added and erased, found by comparing persistent maps with
//! the sets' states (shared subtrees skipped by identity); the simprocs and the discharger of `Simp.mkMethods`
//! that the native simp does not implement are Lean functions it calls back. A context that does not map (other
//! methods, a configuration the native simp lacks) runs from IR, and the run log counts why.
use crate::elab::lean_meta::lend::Lend as _;
use super::handles::{expr, to_expr};
use super::syntax::{native_name, native_name_ref};
use super::{MetaHost, boundary, env, owned, state};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::simp::{SRes, SimpCfg, SimpCtx, Step};
use crate::meta::discr::Key;
use crate::name::Name;
use lean_rt::interp::{R, Rt, trap};
use lean_rt::typed::Erased;
use lean_rt::name::NameKey;
use lean_rt::obj::*;
use rustc_hash::FxHashMap;
use std::rc::Rc;
use std::hash::{Hash, Hasher};
use super::phm::{phm_all, phm_diff, phm_empty, phm_extension};
use lean_rt::view::{Array, Nat};
use lean_rt::views::{self as lean, DiscrKeyView, DiscrTree, DiscrTrie, LiteralView, PhmNode, SimpOriginView, TreeImplView};

type H<C> = MetaHost<C>;

pub(super) mod trie;

pub(crate) type CongrView = Rc<FxHashMap<Name, Rc<[crate::info::CongrThm]>>>;

fn congr_view<C: Core>(rt: &mut Rt<H<C>>, state: env::State) -> R<CongrView> {
    use lean_rt::{view::{Array, List, Nat, Prod}, views::Name as LeanName};
    type CongrEntries = Array<Prod<LeanName, List<lean::MetaSimpCongrTheorem>>>;

    // Persistent values belong to their image, so this cache can retain only reference-counted states.
    let cacheable = !is_scalar(state.0) && unsafe { !is_persistent(state.0) };
    if cacheable && let Some((source, view)) = &rt.host.simp_congr_cache && source.0 == state.0 {
        return Ok(view.clone());
    }
    let f = super::fun(rt, "Leap.simpCongrEntries");
    let entries = env::State(rt.call_borrowing(f, &[state.0 as u64])? as O);
    let entries: Ref<'_, CongrEntries> = unsafe { Ref::from_raw(entries.0).cast() };
    let to_u32 = |n: Ref<'_, Nat>| n.to_machine::<u32>().unwrap_or(u32::MAX);
    let mut view = FxHashMap::default();
    for pair in entries.iter() {
        let head = super::syntax::native_name_ref(&mut rt.host, pair.fst());
        let theorems: Vec<_> = pair.snd().iter().map(|thm| {
            let name = super::syntax::native_name_ref(&mut rt.host, thm.theorem_name());
            crate::info::CongrThm { name, hyps: thm.hypotheses_pos().iter().map(to_u32).collect(), prio: to_u32(thm.priority()) }
        }).collect();
        view.insert(head, Rc::from(theorems));
    }
    let view = Rc::new(view);
    if cacheable {
        rt.host.simp_congr_cache = Some((state, view.clone()));
    }
    Ok(view)
}

/// A Lean function a native simp run calls (a closure, one reference held). It runs in the run's `LeanEnv`, or, for
/// a native simp tactic's run, in a context made for each call with the run's configuration.
pub struct LeanFn {
    f: O,
}

/// The `SimpM` and `MetaM` context of the `mainCore` call a native simp run stands for, where its Lean functions run.
#[derive(Clone)]
pub struct LeanEnv(Rc<SimpEnv>);

/// A native run's theorems as Lean's `SimpTheoremsArray`s for the Lean code it calls back: its simp sets before its
/// local changes, and with the overlay of its local theorems and erasures at `version` (`SimpCtx::overlay_version`).
#[derive(Clone)]
pub struct LeanThms {
    sets: Vec<Name>,
    base: Option<Name>,
    thms: env::State,
    version: u32,
    full: env::State,
}

/// A `SimpM` and `MetaM` context: methods, `Simp.Context`, `Simp.State` reference, `Meta.Context`, `Meta.State`
/// reference, `Core.Context`, `Core.State` reference (references held). Its callbacks' metavariable contexts are a
/// run of the synchronization (`state::run_entered`), by its address (`SimpEnv::id`).
struct SimpEnv {
    objs: [O; 7],
}

impl SimpEnv {
    fn id(self: &Rc<Self>) -> usize {
        Rc::as_ptr(self) as usize
    }
}

impl Drop for SimpEnv {
    fn drop(&mut self) {
        for &o in &self.objs {
            dec(o);
        }
    }
}

impl Drop for LeanFn {
    fn drop(&mut self) {
        dec(self.f);
    }
}

/// A native simp run whose Lean callback runs: the `Simp.Methods` the callback receives (borrowed) and the run's
/// context. A callback that simplifies or discharges with those methods (`Simp.simp`, `Simp.dsimp`,
/// `Simp.Methods.pre`/`post`/`discharge?`) continues this run.
pub struct ActiveRun {
    methods: O,
    ctx: *mut SimpCtx,
}

/// A discharger written in Lean.
#[derive(Clone)]
pub struct LeanDisch(Rc<LeanFn>);

/// A simproc (or `dsimproc`) of a `Simprocs` table, with the keys it is indexed by; a native one (`native`) runs
/// natively, not from its Lean code.
#[derive(Clone)]
pub struct LeanSimproc {
    pub name: Name,
    pub post: bool,
    pub dsimp: bool,
    pub native: bool,
    pub keys: Vec<Key>,
    pub h: Rc<LeanFn>,
}

/// Why `mainCore` calls ran from IR, and how many ran on the native simp.
#[derive(Default)]
pub struct Counts {
    /// Calls and instructions (those of callbacks included), and the instructions mapping took.
    pub native: (u64, u64),
    pub mapping: u64,
    /// Callbacks: calls, instructions before (the contexts), in Lean code, after (synchronization).
    pub callbacks: (u64, u64, u64, u64),
    pub fallback: FxHashMap<String, (u64, u64)>,
}

/// Lean's `BEq Origin`: declarations by name and direction, the others by key.
fn origin_eq(a: Ref<'_, lean::SimpOrigin>, b: Ref<'_, lean::SimpOrigin>) -> bool {
    match (a.view(), b.view()) {
        (SimpOriginView::Decl(x), SimpOriginView::Decl(y)) => x.decl_name().eq(y.decl_name()) && x.inv() == y.inv(),
        (SimpOriginView::Fvar(x), SimpOriginView::Fvar(y)) => x.fvar_id().eq(y.fvar_id()),
        (SimpOriginView::Stx(x), SimpOriginView::Stx(y)) => x.id().eq(y.id()),
        (SimpOriginView::Other(x), SimpOriginView::Other(y)) => x.name().eq(y.name()),
        _ => false,
    }
}

/// `DiscrTree.Key` equality.
fn key_eq(a: Ref<'_, lean::DiscrKey>, b: Ref<'_, lean::DiscrKey>) -> bool {
    use DiscrKeyView as K;
    match (a.view(), b.view()) {
        (K::Star, K::Star) | (K::Other, K::Other) | (K::Arrow, K::Arrow) => true,
        (K::Lit(x), K::Lit(y)) => lit_eq(x.field0(), y.field0()),
        (K::Fvar(x), K::Fvar(y)) => x.field0().eq(y.field0()) && x.field1().eq(y.field1()),
        (K::Const(x), K::Const(y)) => x.field0().eq(y.field0()) && x.field1().eq(y.field1()),
        (K::Proj(x), K::Proj(y)) => x.field0().eq(y.field0()) && x.field1().eq(y.field1()) && x.field2().eq(y.field2()),
        _ => false,
    }
}

fn lit_eq(a: Ref<'_, lean::Literal>, b: Ref<'_, lean::Literal>) -> bool {
    match (a.view(), b.view()) {
        (LiteralView::NatVal(x), LiteralView::NatVal(y)) => x.val().eq(y.val()),
        (LiteralView::StrVal(x), LiteralView::StrVal(y)) => x.val().bytes() == y.val().bytes(),
        _ => false,
    }
}

/// Borrowed discrimination-tree keys, with the same equality as the Lean-object comparison.
#[derive(Clone, Copy)]
struct TreeKey<'a>(Ref<'a, lean::DiscrKey>);

impl PartialEq for TreeKey<'_> {
    fn eq(&self, other: &Self) -> bool { key_eq(self.0, other.0) }
}
impl Eq for TreeKey<'_> {}
impl Hash for TreeKey<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        use DiscrKeyView as K;
        let nat = |n: Ref<'_, Nat>| n.to_machine::<u64>();
        match self.0.view() {
            K::Star => 0u8.hash(state),
            K::Other => 1u8.hash(state),
            K::Arrow => 5u8.hash(state),
            K::Lit(x) => {
                2u8.hash(state);
                match x.field0().view() {
                    LiteralView::NatVal(n) => nat(n.val()).hash(state),
                    LiteralView::StrVal(t) => t.val().bytes().hash(state),
                }
            }
            K::Fvar(x) => { 3u8.hash(state); lean_rt::name::hash(x.field0()).hash(state); nat(x.field1()).hash(state); }
            K::Const(x) => { 4u8.hash(state); lean_rt::name::hash(x.field0()).hash(state); nat(x.field1()).hash(state); }
            K::Proj(x) => {
                6u8.hash(state);
                lean_rt::name::hash(x.field0()).hash(state);
                nat(x.field1()).hash(state);
                nat(x.field2()).hash(state);
            }
        }
    }
}

/// A `Nat` object's value, when it fits the destination.
fn nat_value<T: TryFrom<u64>>(o: O) -> Option<T> {
    unsafe { Ref::from_raw(o).cast::<Nat>() }.to_machine()
}

/// The values a `DiscrTree` trie node `new` has that `old` lacks (by identity), children matched by key.
fn trie_added<'a, T>(old: Option<Ref<'a, DiscrTrie<T>>>, new: Ref<'a, DiscrTrie<T>>, out: &mut Vec<Ref<'a, T>>) {
    if old.is_some_and(|o| o.same(new)) {
        return;
    }
    let vs = new.vs();
    let ovs = old.map(|o| o.vs());
    if !ovs.is_some_and(|o| o.same(vs)) {
        for v in vs.iter() {
            if !ovs.is_some_and(|ovs| ovs.iter().any(|w| w.same(v))) {
                out.push(v);
            }
        }
    }
    let cs = new.children();
    if cs.is_empty() { return; }
    let mut old_children = FxHashMap::default();
    if let Some(old) = old {
        for child in old.children().iter() {
            old_children.entry(TreeKey(child.fst())).or_insert(child.snd());
        }
    }
    for c in cs.iter() {
        trie_added(old_children.get(&TreeKey(c.fst())).copied(), c.snd(), out);
    }
}

/// The values a `DiscrTree` (its root map) has that `old` lacks.
fn discr_added<'a, T>(old: Option<Ref<'a, DiscrTree<T>>>, new: Ref<'a, DiscrTree<T>>, out: &mut Vec<Ref<'a, T>>) {
    let mut ch = Vec::new();
    let mut removed = false;
    phm_diff(old, new, &key_eq, &mut ch, &mut removed);
    for (_, t, ot) in ch {
        trie_added(ot, t, out);
    }
}

/// The keys of a `Std.TreeSet`.
fn tree_keys<'a, K, V>(t: Ref<'a, lean::TreeImpl<K, V>>, out: &mut Vec<Ref<'a, K>>) {
    if let TreeImplView::Inner(x) = t.view() {
        tree_keys(x.l(), out);
        out.push(x.k());
        tree_keys(x.r(), out);
    }
}

/// The entries of a `Std.HashMap`.
fn hashmap_entries<'a, K, V>(m: Ref<'a, lean::HashMapRaw<K, V>>) -> Vec<(Ref<'a, K>, Ref<'a, V>)> {
    let mut v = Vec::new();
    for mut l in m.buckets().iter() {
        while let lean::AssocListView::Cons(x) = l.view() {
            v.push((x.key(), x.value()));
            l = x.tail();
        }
    }
    v
}

/// The state `σ` of a `ScopedEnvExtension` in `env`, when built: `PersistentEnvExtensionState.state` is the
/// `StateStack`, whose first `State` holds it.
fn scoped_state<C: Core>(rt: &mut Rt<H<C>>, sext: O, env: O) -> R<Option<env::State>> {
    let ext = unsafe { ctor_get(ctor_get(sext, 1), 0) };
    let Some(ps) = env::built_state(rt, ext, env)? else { return Ok(None) };
    unsafe {
        let stack = ctor_get(ctor_get(ps.0, 1), 0);
        if is_scalar(stack) {
            return Ok(None);
        }
        Ok(Some(env::State::retain(ctor_get(ctor_get(stack, 0), 0))))
    }
}

/// The value of the `IO.Ref` constant `n`.
fn ref_const<C: Core>(rt: &mut Rt<H<C>>, n: &str) -> R<env::State> {
    let Some(f) = rt.find_str(n) else { return trap(format!("no constant {n}")) };
    let r = rt.call(f, &[])? as O;
    Ok(env::State::reference_value(r))
}

/// The built states of the extensions in the `IO.Ref (Std.HashMap Name ScopedEnvExtension)` constant `map`.
fn bases<C: Core>(rt: &mut Rt<H<C>>, map: &str, env: O) -> R<Vec<(O, env::State)>> {
    let m = ref_const(rt, map)?;
    // SAFETY: the constant holds a `Std.HashMap Name ScopedEnvExtension`.
    let entries: Ref<'_, lean::HashMapRaw<lean::Name, Any>> = unsafe { Ref::from_raw(m.0).cast() };
    let mut v = Vec::new();
    for (n, ext) in hashmap_entries(entries) {
        if let Some(s) = scoped_state(rt, ext.raw(), env)? {
            v.push((n.raw(), s));
        }
    }
    Ok(v)
}

/// A set Lean builds from an extension's state: its names and erased names, keyed by `K`.
trait ErasingSet: Sized {
    type K;
    fn names(this: Ref<'_, Self>) -> Ref<'_, PhmNode<Self::K, Any>>;
    fn erased(this: Ref<'_, Self>) -> Ref<'_, PhmNode<Self::K, Any>>;
    fn key_eq(a: Ref<'_, Self::K>, b: Ref<'_, Self::K>) -> bool;
}

/// `SimpTheorems`: `lemmaNames` and `erased`, by origin.
impl ErasingSet for lean::MetaSimpTheorems {
    type K = lean::SimpOrigin;
    fn names(this: Ref<'_, Self>) -> Ref<'_, PhmNode<Self::K, Any>> { this.lemma_names() }
    fn erased(this: Ref<'_, Self>) -> Ref<'_, PhmNode<Self::K, Any>> { this.erased() }
    fn key_eq(a: Ref<'_, Self::K>, b: Ref<'_, Self::K>) -> bool { origin_eq(a, b) }
}

/// `Simprocs`: `simprocNames` and `erased`, by name.
impl ErasingSet for lean::MetaSimpSimprocs {
    type K = lean::Name;
    fn names(this: Ref<'_, Self>) -> Ref<'_, PhmNode<Self::K, Any>> { this.simproc_names() }
    fn erased(this: Ref<'_, Self>) -> Ref<'_, PhmNode<Self::K, Any>> { this.erased() }
    fn key_eq(a: Ref<'_, Self::K>, b: Ref<'_, Self::K>) -> bool { a.eq(b) }
}

/// The base whose names need the fewest changes to reach `t`'s. A candidate must retain every name but those `t`
/// erased (`SimpTheorems.erase` and `Simprocs.erase` take an erased name out of the names they keep), and ties follow
/// the registry order, unless the state itself matches.
fn closest<S: ErasingSet>(bases: &[(O, env::State)], t: Ref<'_, S>) -> Option<usize> {
    if let Some(i) = bases.iter().position(|(_, b)| b.0 == t.raw()) {
        return Some(i);
    }
    let mut gone = Vec::new();
    phm_all(S::erased(t), &mut gone);
    let removable = |k: Ref<'_, S::K>| gone.iter().any(|&(g, _)| S::key_eq(g, k));
    let mut best = None;
    let mut limit = usize::MAX;
    let target = S::names(t);
    for (i, (_, base)) in bases.iter().enumerate() {
        // SAFETY: the bases are states of the same extension type as `t`.
        let base: Ref<'_, S> = unsafe { Ref::from_raw(base.0).cast() };
        let mut changes = 0;
        if !phm_extension(S::names(base), target, &S::key_eq, &removable, limit, &mut changes) { continue; }
        if changes == 0 { return Some(i); }
        best = Some(i);
        limit = changes;
    }
    best
}

/// What a `Simp.Context` and `Methods` map to, or why they do not.
struct Mapped {
    ctx: SimpCtx,
    /// The entries added to each leaf, in the incoming theorem tree's order.
    added: Vec<MappedThm>,
    /// The origins Lean's theorems erased. Erasure keeps a theorem in its tree, so the added theorems include erased
    /// ones: these are erased again once the theorems are added.
    erased: Vec<crate::elab::simp_stats::OriginId>,
    /// The Lean origins of the theorem terms, by key: what the run records when it uses them.
    term_origins: HeldOrigins,
}

/// `Expr.const`'s constructor tag.
const EXPR_CONST: u8 = 4;

enum MappedThm {
    Decl((Name, bool, bool, u32)),
    /// A declaration's preprocessed theorem, whose auxiliary constant needs fresh universe levels at each use.
    Aux(crate::elab::simp::LocalThm),
    /// A theorem with declaration origin whose stored proof and index are specific to this entry.
    Stored { proof: env::State, levels: Vec<Name>, post: bool, perm: bool, rfl: bool, backward_rfl: bool,
        name: Name, inv: bool, keys: Vec<Key>, prio: u32 },
    Term { proof: env::State, post: bool, key: Name, prio: u32 },
}

/// Lean `Simp.Origin`s by key.
struct HeldOrigins(Vec<(Name, Obj<lean::SimpOrigin>)>);

/// `Origin.key`'s name: a declaration's, a hypothesis's, a term's or another origin's.
fn origin_key(o: Ref<'_, lean::SimpOrigin>) -> Ref<'_, lean::Name> {
    match o.view() {
        SimpOriginView::Decl(x) => x.decl_name(),
        SimpOriginView::Fvar(x) => x.fvar_id(),
        SimpOriginView::Stx(x) => x.id(),
        SimpOriginView::Other(x) => x.name(),
    }
}

fn unmapped<T>(why: &str) -> Result<T, String> {
    Err(why.to_string())
}

/// User options elaborated by Lean's `elabSimpConfig`, retained for simproc callbacks.
#[derive(Clone)]
pub struct LeanSimpOptions(env::State);

fn read_config(c: Ref<'_, lean::MetaSimpConfig>) -> SimpCfg {
    let nat = |n: Ref<'_, Nat>| n.to_machine().unwrap_or(u32::MAX);
    SimpCfg {
        max_steps: nat(c.max_steps()),
        max_discharge_depth: nat(c.max_discharge_depth()),
        eta_struct: c.eta_struct(),
        max_suggestions: c.max_suggestions().get().map(nat),
        contextual: c.contextual(),
        memoize: c.memoize(),
        single_pass: c.single_pass(),
        zeta: c.zeta(),
        beta: c.beta(),
        eta: c.eta(),
        iota: c.iota(),
        proj: c.proj(),
        decide: c.decide(),
        arith: c.arith(),
        auto_unfold: c.auto_unfold(),
        dsimp: c.dsimp(),
        fail_if_unchanged: c.fail_if_unchanged(),
        ground: c.ground(),
        unfold_partial_app: c.unfold_partial_app(),
        zeta_delta: c.zeta_delta(),
        index: c.index_(),
        implicit_def_eq_proofs: c.implicit_def_eq_proofs(),
        zeta_unused: c.zeta_unused(),
        catch_runtime: c.catch_runtime(),
        zeta_have: c.zeta_have(),
        let_to_have: c.let_to_have(),
        congr_consts: c.congr_consts(),
        bit_vec_of_nat: c.bit_vec_of_nat(),
        warn_exponents: c.warn_exponents(),
        suggestions: c.suggestions(),
        locals: c.locals(),
        instances: c.instances(),
    }
}

fn lean_config(cfg: &SimpCfg) -> Obj<lean::MetaSimpConfig> {
    let nat = |n: u32| Obj::<Nat>::of_u64(n.into());
    let max_suggestions = cfg.max_suggestions.map_or_else(Obj::none, |n| Obj::some(nat(n)));
    Obj::<lean::MetaSimpConfig>::new(nat(cfg.max_steps), nat(cfg.max_discharge_depth), cfg.contextual, cfg.memoize, cfg.single_pass, cfg.zeta,
        cfg.beta, cfg.eta, cfg.eta_struct, cfg.iota, cfg.proj, cfg.decide, cfg.arith, cfg.auto_unfold, cfg.dsimp, cfg.fail_if_unchanged,
        cfg.ground, cfg.unfold_partial_app, cfg.zeta_delta, cfg.index, cfg.implicit_def_eq_proofs, cfg.zeta_unused, cfg.catch_runtime,
        cfg.zeta_have, cfg.let_to_have, cfg.congr_consts, cfg.bit_vec_of_nat, cfg.warn_exponents, cfg.suggestions, max_suggestions,
        cfg.locals, cfg.instances)
}

impl<C: Core> Elab<C> {
    pub(crate) fn lean_simp_fvar_name(&mut self, x: u32) -> Name {
        let local_name = self.m.local_name(self.m.lctx(), x);
        let Some(mut meta) = super::Meta::enter(self) else { return local_name };
        let host = &mut meta.rt.host;
        let name = super::handles::fvar_name(host, x);
        super::syntax::native_name(host, name.borrow().raw())
    }

    pub(in crate::elab) fn elab_simp_config(
        &mut self, stx: &crate::syntax::Syntax, goals: &[u32], kind: crate::elab::simp_args::SimpKind,
    ) -> crate::meta::R<(SimpCfg, Option<LeanSimpOptions>)> {
        use crate::elab::simp_args::SimpKind;
        use crate::meta::Ex;
        let mut cfg = SimpCfg { contextual: kind == SimpKind::SimpAll, ..Default::default() };
        let mut user = None;
        if stx.arg(0).nargs() != 0 {
            let roots: Vec<_> = goals.iter().map(|&g| self.m.st().mvar(g)).collect();
            let recover = self.tactic_recover as u64;
            let kind = match kind { SimpKind::Simp => 0, SimpKind::SimpAll => 1, SimpKind::DSimp => 2 };
            let lctx = self.m.lctx();
            let mut meta = super::Meta::enter(self).ok_or_else(|| Ex::error("simp configuration requires the Lean meta layer"))?;
            let rt = &mut meta.rt;
            let result = super::messages::run_frame(rt, stx, lctx, &roots, |rt, spec| {
                let f = super::fun(rt, "Leap.elabSimpConfig");
                let stx = env::State(super::syntax::to_lean(&mut rt.host, stx));
                let goals = env::State(super::lean_goals(&mut rt.host, goals).into_raw());
                rt.call_borrowing(f, &[spec.raw() as u64, stx.0 as u64, goals.0 as u64, kind, recover, bx(0) as u64]).map(|o| unsafe { Obj::from_raw(o as O) })
            });
            drop(meta);
            self.m.set_lctx(lctx);
            let value = result?;
            let config = value.ref_handle().field(0).downcast::<lean::MetaSimpConfig>().map_err(|e| Ex::error(e))?;
            cfg = read_config(config);
            user = Some(LeanSimpOptions(env::State(value.ref_handle().field(1).to_owned().into_raw())));
        }
        cfg.instances |= self.m.opts().dsimp_instances;
        if cfg.arith {
            let support = self.m.n("Nat.Internal.Linear.ExprCnstr.eq_of_toNormPoly_eq");
            cfg.arith = self.m.find(support).is_some();
        }
        Ok((cfg, user))
    }
}

/// The closure's function name, when `c` is one with `fixed` arguments.
fn closure_of<C: Core>(rt: &Rt<H<C>>, c: Ref<'_>, fixed: usize) -> Option<String> {
    let c = c.raw();
    // SAFETY: a closure's header, read once its tag says it is one.
    unsafe {
        if is_scalar(c) || tag(c) != CLOSURE || closure_fixed(c) != fixed {
            return None;
        }
        Some(rt.name_of(closure_fun(c) as u32))
    }
}

/// The first fixed argument of closure `c`, which has one.
fn first_fixed(c: Ref<'_>) -> O {
    // SAFETY: a closure with a fixed argument, as `closure_of` found it.
    unsafe { *closure_args(c.raw()) }
}

/// Lean's `DiscrTree.Key` as the native one.
fn native_key<C: Core>(rt: &mut Rt<H<C>>, k: Ref<'_, lean::DiscrKey>) -> Result<Key, String> {
    use DiscrKeyView as K;
    let n = |o: Ref<'_, Nat>| o.to_machine().ok_or("key arity".to_string());
    Ok(match k.view() {
        K::Star => Key::Star,
        K::Other => Key::Other,
        K::Arrow => Key::Arrow,
        K::Lit(x) => match x.field0().view() {
            LiteralView::StrVal(t) => Key::string(&mut rt.elab().m.st().names, t.val().as_str()),
            LiteralView::NatVal(v) => match v.val().to_machine() {
                Some(v) => Key::Lit(v),
                None => return unmapped("a key literal beyond u64"),
            },
        },
        K::Fvar(_) => return unmapped("a key of a free variable"),
        K::Const(x) => Key::Const(native_name_ref(&mut rt.host, x.field0()), n(x.field1())?),
        K::Proj(x) => Key::Proj(native_name_ref(&mut rt.host, x.field0()), n(x.field1())?, n(x.field2())?),
    })
}

/// The simprocs a native simp runs itself instead of calling Lean's back: `reduceIte` and `reduceDIte` (which
/// simplify the condition with Lean's simp, the native ones natively) and `reduceCtorEq`.
fn native_simproc(name: &str) -> bool {
    matches!(name, "reduceIte" | "reduceDIte" | "reduceCtorEq")
}

fn map<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], senv: &Rc<SimpEnv>, cfg: SimpCfg) -> Result<Mapped, String> {
    // SAFETY: `mainCore`'s `Simp.Context` and `Simp.Methods`, borrowed for the call.
    let (sctx, methods): (Ref<'_, lean::MetaSimpContext>, Ref<'_, lean::MetaSimpMethods>) = unsafe { (Ref::from_raw(a[1] as O).cast(), Ref::from_raw(a[3] as O).cast()) };
    let env = unsafe { ctor_get(*cell_val(a[7] as O), 0) };
    let tr = |t: lean_rt::interp::Trap| format!("meta layer: {}", t.0);
    // `Simp.mkMethods`: the default procedures over one simprocs array, and a discharger.
    let procs = [methods.pre(), methods.post(), methods.dpre(), methods.dpost()];
    let defaults = ["Lean.Meta.Simp.preDefault._boxed", "Lean.Meta.Simp.postDefault._boxed", "Lean.Meta.Simp.dpreDefault._boxed", "Lean.Meta.Simp.dpostDefault._boxed"];
    if procs.iter().zip(defaults).any(|(&c, d)| closure_of(rt, c, 1).as_deref() != Some(d)) {
        return unmapped("methods other than mkMethods'");
    }
    let simprocs = first_fixed(procs[0]);
    if procs[1..].iter().any(|&c| first_fixed(c) != simprocs) {
        return unmapped("methods over different simprocs");
    }
    let mut ctx = SimpCtx::new(Vec::new(), cfg);
    // The native simprocs run only as the simprocs array has them: all with the default set, else the ones listed.
    ctx.simprocs = false;
    ctx.discharge_depth = sctx.discharge_depth();
    // Simp sets: the base set, theorems added (to the first set only, as the native simp has them) and erased,
    // declarations to unfold.
    let thms = sctx.simp_theorems();
    let simp_bases = bases(rt, "Lean.Meta.simpExtensionMapRef", env).map_err(tr)?;
    let (mut entries, mut erased_ids) = (Vec::new(), Vec::new());
    let mut decls = rustc_hash::FxHashSet::default();
    let mut term_origins = HeldOrigins(Vec::new());
    for (i, t) in thms.iter().enumerate() {
        let base = closest(&simp_bases, t);
        // SAFETY: a base of the simp extensions is a `SimpTheorems`.
        let b: Option<Ref<'_, lean::MetaSimpTheorems>> = base.map(|j| unsafe { Ref::from_raw(simp_bases[j].1.0).cast() });
        if let (Some(j), Some(state)) = (base, b) {
            let n = native_name(&mut rt.host, simp_bases[j].0);
            // A set without theorems or declarations to unfold has no native index (the export has no entries).
            if rt.elab().m.simp_set(n).is_some() {
                // The first theorem set (`thmsArray[0]`) holds the context's erasures.
                if i == 0 {
                    ctx.base = Some(n);
                }
                ctx.sets.push(n);
                // Its declarations to unfold (`SimpTheorems.toUnfold`), as the native simp's own contexts take them.
                rt.elab().add_set_state(&mut ctx, n);
            } else if !(phm_empty(state.lemma_names()) && phm_empty(state.to_unfold())) {
                return Err(format!("simp set {} with no native index", rt.elab().m.st_ref().names.display(n)));
            }
        }
        let mut added = Vec::new();
        discr_added(b.map(|b| b.pre()), t.pre(), &mut added);
        discr_added(b.map(|b| b.post()), t.post(), &mut added);
        if !added.is_empty() && i > 0 {
            return unmapped("theorems added to a later simp set");
        }
        for th in added {
            let (post, origin, lps, proof) = (th.post(), th.origin(), th.level_params(), th.proof());
            let Some(prio) = th.priority().to_machine() else {
                return unmapped("a theorem priority beyond u32");
            };
            let keys = |rt: &mut Rt<H<C>>| th.keys().iter().map(|k| native_key(rt, k)).collect::<Result<Vec<_>, _>>();
            // A proof that is a constant (not a host handle): its name.
            let proof_const = (proof.erase().obj_tag() == EXPR_CONST as usize && !proof.is_external())
                .then(|| proof.erase().field(0).downcast::<lean::Name>().expect("a constant's name"));
            match origin.view() {
                SimpOriginView::Decl(d) => {
                    let n = native_name_ref(&mut rt.host, d.decl_name());
                    let inv = d.inv() != 0;
                    let constant = proof_const.map(|c| native_name_ref(&mut rt.host, c));
                    if constant == Some(n) {
                        if decls.insert((n, inv, post)) {
                            entries.push(MappedThm::Decl((n, inv, post, prio)));
                        }
                    } else if let Some(aux) = constant {
                        let keys = keys(rt)?;
                        let origin = crate::elab::simp_stats::Origin::Decl { name: n, post, inv };
                        let proof = crate::elab::simp::LocalProof::Const(aux);
                        entries.push(MappedThm::Aux(crate::elab::simp::LocalThm { proof, post, perm: th.perm(), rfl: th.rfl(), backward_rfl: false, origin, keys, prio }));
                    } else {
                        let keys = keys(rt)?;
                        let levels = lps.iter().map(|l| native_name_ref(&mut rt.host, l)).collect();
                        entries.push(MappedThm::Stored { proof: env::State::retain(proof.raw()), levels, post, perm: th.perm(), rfl: th.rfl(),
                            backward_rfl: th.backward_rfl(), name: n, inv, keys, prio });
                    }
                }
                _ => {
                    if !lps.is_empty() {
                        return unmapped("a theorem term with universe parameters");
                    }
                    let key = native_name_ref(&mut rt.host, origin_key(origin));
                    entries.push(MappedThm::Term { proof: env::State::retain(proof.raw()), post, key, prio });
                    if !term_origins.0.iter().any(|(k, _)| *k == key) {
                        term_origins.0.push((key, origin.to_owned()));
                    }
                }
            }
        }
        let mut erased = Vec::new();
        let mut removed = false;
        phm_diff(b.map(|b| b.erased()), t.erased(), &origin_eq, &mut erased, &mut removed);
        for (o, _, _) in erased {
            // `Origin.key`: a declaration with its direction, a hypothesis or term by its name.
            let n = native_name_ref(&mut rt.host, origin_key(o));
            if let SimpOriginView::Decl(d) = o.view() {
                erased_ids.push(crate::elab::simp_stats::OriginId::Decl(n, d.inv() != 0));
                // `SimpTheorems.eraseCore` takes an erased declaration out of `toUnfold` too.
                ctx.unfold.remove(&n);
            } else {
                erased_ids.push(crate::elab::simp_stats::OriginId::Key(n));
            }
        }
        let mut unfold = Vec::new();
        let mut removed = false;
        phm_diff(b.map(|b| b.to_unfold()), t.to_unfold(), &|x: Ref<'_, lean::Name>, y| x.eq(y), &mut unfold, &mut removed);
        // `addLetDeclToUnfold` puts a `let` variable's name among the declarations (`isLetDeclToUnfold`).
        for (n, _, _) in unfold {
            match rt.host.hs.fvar_of.get(&NameKey(n.raw())) {
                Some(&id) => {
                    ctx.add_unfold_fvar(id, rt.elab().m.st_ref().fvar_root(id));
                }
                None => {
                    let n = native_name_ref(&mut rt.host, n);
                    ctx.unfold.insert(n);
                }
            }
        }
    }
    // The caller's `zetaDeltaSet` and the let variables unfolded when it prepared the context.
    let mut zd = Vec::new();
    let (zeta_delta, init_used) = (sctx.zeta_delta_set(), sctx.init_used_zeta_delta());
    tree_keys(zeta_delta, &mut zd);
    for x in zd {
        match rt.host.hs.fvar_of.get(&NameKey(x.raw())) {
            Some(&id) => {
                ctx.add_unfold_fvar(id, rt.elab().m.st_ref().fvar_root(id));
                ctx.index_zeta_set.insert(id);
                ctx.zeta_delta_args.push(id);
            }
            None => return unmapped("an unknown zetaDelta variable"),
        }
    }
    let mut used = Vec::new();
    tree_keys(init_used, &mut used);
    ctx.init_used_zeta_delta.extend(used.into_iter().filter_map(|x| rt.host.hs.fvar_of.get(&NameKey(x.raw())).copied()));
    ctx.congr_view = Some(congr_view(rt, env::State(sctx.congr_theorems().to_owned().into_raw())).map_err(tr)?);
    // Simprocs: the default set turns the native ones on; the Lean ones the native simp does not run are called
    // back.
    take_simprocs(rt, &mut ctx, simprocs, env)?;
    ctx.lean_env = Some(LeanEnv(senv.clone()));
    ctx.lean_well_behaved_discharge = methods.well_behaved_discharge();
    let disch = methods.discharge();
    if closure_of(rt, disch, 0).as_deref() != Some("Lean.Meta.Simp.dischargeDefault?._boxed") {
        ctx.lean_disch = Some(LeanDisch(Rc::new(LeanFn { f: disch.to_owned().into_raw() })));
    }
    Ok(Mapped { ctx, added: entries, erased: erased_ids, term_origins })
}

/// The Lean simprocs of `simprocs` (a `SimprocsArray`, borrowed) that the native simp does not implement, into `ctx`,
/// called back in the run's context (`SimpCtx::lean_env`): their erasures too, and the native ones on when the array
/// has the default set.
fn take_simprocs<C: Core>(rt: &mut Rt<H<C>>, ctx: &mut SimpCtx, simprocs: O, env: O) -> Result<(), String> {
    let tr = |t: lean_rt::interp::Trap| format!("meta layer: {}", t.0);
    let sp_bases = bases(rt, "Lean.Meta.Simp.simprocExtensionMapRef", env).map_err(tr)?;
    // SAFETY: the methods' simprocs, a `SimprocsArray`.
    let simprocs: Ref<'_, Array<lean::MetaSimpSimprocs>> = unsafe { Ref::from_raw(simprocs).cast() };
    for sp in simprocs.iter() {
        let s = cached_simprocs_of(rt, sp, &sp_bases)?;
        add_simprocs(ctx, &s);
    }
    Ok(())
}

/// `simprocs_of` of `sp` (borrowed), cached per its trees and its default-set interpretation under `sp_bases`.
fn cached_simprocs_of<C: Core>(rt: &mut Rt<H<C>>, sp: Ref<'_, lean::MetaSimpSimprocs>, sp_bases: &[(O, env::State)]) -> Result<Rc<SimprocsOf>, String> {
    // A reference-counted state, held by the cache, keeps its address while the entry lives; a persistent one can be
    // reclaimed with its environment, so it is converted on each call.
    let cached = !sp.is_persistent();
    // Equal wrappers share their immutable trees. The source reference keeps those trees alive; the default-set
    // interpretation is recomputed under the current environment's registry.
    let default = default_simprocs(sp, sp_bases);
    let key = ([sp.pre().addr(), sp.post().addr(), sp.simproc_names().addr(), sp.erased().addr()], default);
    if cached && let Some((_, s)) = rt.host.simprocs_cache.get(&key) {
        return Ok(s.clone());
    }
    let s = Rc::new(simprocs_of(rt, sp, default)?);
    if cached {
        if rt.host.simprocs_cache.len() >= 256 {
            clear_simprocs_cache(rt);
        }
        rt.host.simprocs_cache.insert(key, (sp.to_owned().into_raw(), s.clone()));
    }
    Ok(s)
}

/// What one `Simprocs` of a `SimprocsArray` gives a native run: whether it is the default set (the native default
/// simprocs run), the simprocs it erases, its simprocs the native simp runs itself, and all of its simprocs.
pub struct SimprocsOf {
    default: bool,
    erased: Vec<Name>,
    natives: Vec<(Name, bool)>,
    procs: Vec<LeanSimproc>,
    /// The table's simprocs with their discrimination trees, shared by the contexts that take them first.
    indexes: std::cell::OnceCell<(Rc<Vec<LeanSimproc>>, crate::meta::discr::Trie, crate::meta::discr::Trie)>,
}

/// Whether `sp` extends the default set in this environment's extension registry.
fn default_simprocs(sp: Ref<'_, lean::MetaSimpSimprocs>, sp_bases: &[(O, env::State)]) -> bool {
    let default_n = Obj::<lean::Name>::of_str("simprocAttr");
    // SAFETY: the bases' keys are the extensions' names.
    closest(sp_bases, sp).is_some_and(|j| unsafe { Ref::from_raw(sp_bases[j].0).cast::<lean::Name>() }.eq(default_n.borrow()))
}

/// The `Simprocs` `sp` (borrowed) for a native run.
fn simprocs_of<C: Core>(rt: &mut Rt<H<C>>, sp: Ref<'_, lean::MetaSimpSimprocs>, default: bool) -> Result<SimprocsOf, String> {
    let mut erased = Vec::new();
    phm_all(sp.erased(), &mut erased);
    let erased: Vec<Name> = erased.into_iter().map(|(n, _)| native_name_ref(&mut rt.host, n)).collect();
    let mut entries = Vec::new();
    trie_entries(sp.pre(), &mut entries);
    trie_entries(sp.post(), &mut entries);
    let (mut natives, mut procs) = (Vec::new(), Vec::new());
    for e in entries {
        let (ole, proc_) = (e.to_simproc_o_lean_entry(), e.proc());
        let name = native_name_ref(&mut rt.host, ole.decl_name());
        let display = rt.elab().m.st_ref().names.display(name);
        let post = ole.post();
        let native = native_simproc(&display);
        if native {
            natives.push((name, post));
        }
        let keys = ole.keys().iter().map(|k| native_key(rt, k)).collect::<Result<Vec<_>, _>>()?;
        // `Simproc` (constructor 0) or `DSimproc` (1), each of one field.
        let (dsimp, f) = (proc_.obj_tag() == 1, proc_.field(0).to_owned());
        let h = Rc::new(LeanFn { f: f.into_raw() });
        procs.push(LeanSimproc { name, post, dsimp, native, keys, h });
    }
    Ok(SimprocsOf { default, erased, natives, procs, indexes: Default::default() })
}

/// Add the simprocs `s` gives to `ctx` (`SimprocsArray.erase` erases from every set): the native ones run only as the
/// simprocs array has them, all with the default set, else the ones listed. Each of its simprocs, native and erased
/// ones included, enters the run's discrimination trees, as each stays in the table's tree that Lean's
/// `simprocCore` matches before it skips the erased ones: matching reduces the term's arguments along the keys,
/// which unfolds the let variables of the run's `zetaDeltaSet` it meets.
fn add_simprocs(ctx: &mut SimpCtx, s: &SimprocsOf) {
    ctx.simprocs |= s.default;
    ctx.erased_simprocs.extend(s.erased.iter().copied());
    for &(n, post) in &s.natives {
        if !ctx.erased_simprocs.contains(&n) {
            ctx.listed_simprocs.insert(n);
            ctx.native_phases.insert((n, post));
        }
    }
    if ctx.lean_simprocs.is_empty() {
        let (procs, pre, post) = s.indexes.get_or_init(|| {
            let (mut pre, mut post) = (crate::meta::discr::Trie::new(), crate::meta::discr::Trie::new());
            for (i, sp) in s.procs.iter().enumerate() {
                if sp.post { post.insert(&sp.keys, i as u32); } else { pre.insert(&sp.keys, i as u32); }
            }
            (Rc::new(s.procs.clone()), pre, post)
        });
        ctx.lean_simproc_pre = pre.clone();
        ctx.lean_simproc_post = post.clone();
        ctx.lean_simprocs = procs.clone();
        return;
    }
    for sp in &s.procs {
        ctx.add_lean_simproc(sp.clone());
    }
}

/// The entries of every node of a `DiscrTree` (its root map).
fn trie_entries<'a, T>(root: Ref<'a, DiscrTree<T>>, out: &mut Vec<Ref<'a, T>>) {
    let mut ts = Vec::new();
    phm_all(root, &mut ts);
    let mut stack: Vec<Ref<'a, DiscrTrie<T>>> = ts.into_iter().map(|(_, t)| t).collect();
    while let Some(t) = stack.pop() {
        out.extend(t.vs().iter());
        stack.extend(t.children().iter().map(|c| c.snd()));
    }
}

fn main_ir<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], why: String) -> R<u64> {
    for i in 0..4 { inc(a[i] as O); }
    let f = rt.current();
    let t = crate::instr::count();
    let r = rt.call_ir(f, a);
    let d = crate::instr::count() - t;
    if rt.trace_frames {
        eprintln!("[simp] IR {why}: {:.1} M", d as f64 / 1e6);
    }
    let c = rt.host.simp_counts.fallback.entry(why).or_default();
    c.0 += 1;
    c.1 += d;
    r
}

lean_rt::prim! {
    /// `mainCore (e) (ctx) (s) (methods)` in `MetaM`.
    fn main_core[C: Core](rt: H<C>, e: Obj, ctx: Obj, s: Obj, methods: Obj, mctx: Ref, msref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        let a = [e.borrow().raw(), ctx.borrow().raw(), s.borrow().raw(), methods.borrow().raw(), mctx.raw(), msref.raw(), cctx.raw(), csref.raw(), bx(0)].map(|x| x as u64);
        owned(main_core_in(rt, &a))
    }
}

// `mainCore`'s arguments, which it borrows.
fn main_core_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let env = unsafe { ctor_get(*cell_val(a[7] as O), 0) };
    if !env::elaborates_natively(rt, env) {
        return main_ir(rt, a, "Lean frontend environment".into());
    }
    // Configuration checks need no native state. Unsupported runs enter their original IR directly.
    // SAFETY: `mainCore`'s `Simp.Context`, `Simp.State` and `Meta.Context`, borrowed for the call.
    let (context, simp_state, meta_ctx): (Ref<'_, lean::MetaSimpContext>, Ref<'_, lean::MetaSimpState>, Ref<'_, lean::MetaContext>) =
        unsafe { (Ref::from_raw(a[1] as O).cast(), Ref::from_raw(a[2] as O).cast(), Ref::from_raw(a[4] as O).cast()) };
    if context.in_d_simp() {
        return main_ir(rt, a, "inDSimp".into());
    }
    let cfg = SimpCfg { max_discharge_depth: context.max_discharge_depth(), ..read_config(context.config()) };
    // The context shared by the callbacks: `Simp.State` for them is a fresh reference to `s`.
    let sref = unsafe {
        inc(a[2] as O);
        alloc_cell(REF, a[2] as O, bx(0))
    };
    // The callbacks run as `SimpM.run`'s `withSimpContext` runs them: at reducible transparency.
    let meta_ctx = {
        let f = rt.host.fns.config_set_transparency;
        let cfg = rt.call(f, &[2, meta_ctx.keyed_config().to_owned().into_raw() as u64])? as O;
        let mut m = meta_ctx.to_owned().into_mut();
        // SAFETY: `ConfigWithKey.setTransparency`'s owned result.
        m.set_keyed_config(unsafe { Obj::from_raw(cfg).cast() });
        m.into_obj().into_raw()
    };
    let objs = [a[3] as O, a[1] as O, sref, meta_ctx, a[5] as O, a[6] as O, a[7] as O];
    for &o in &objs[..2] {
        inc(o);
    }
    for &o in &objs[4..] {
        inc(o);
    }
    let old = boundary::enter_words(rt, &a[4..8])?;
    let senv = Rc::new(SimpEnv { objs });
    let t0 = crate::instr::count();
    let mapped = map(rt, a, &senv, cfg);
    rt.host.simp_counts.mapping += crate::instr::count() - t0;
    let mut m = match mapped {
        Ok(m) => m,
        Err(why) => {
            drop(senv);
            boundary::exit_config(rt, old)?;
            return main_ir(rt, a, why);
        }
    };
    let run = senv.id();
    state::run_entered(rt, run);
    let t = crate::instr::count();
    m.ctx.steps = simp_state.num_steps().to_machine().unwrap_or(u32::MAX);
    // What the native simp adds for Lean code (`mkAuxLemma`) goes to the caller's environment.
    let outer_core = rt.host.core_state.replace(Some(a[7] as O));
    // In the caller's options (`diagnostics` decides what the run counts).
    let r = rt.call_borrowing(rt.host.fns.core_options, &[a[6]])
        .and_then(|opts| super::options::with_native(rt, opts as O, |rt| native_simp(rt, &mut m, a[0] as O)));
    rt.host.core_state.set(outer_core);
    let t_simp = crate::instr::count();
    let rec = if matches!(&r, Ok(Ok(_))) { Some(recorded(rt, &m)) } else { None };
    drop(m);
    // Lean's metavariable context from the run's last callback's (else the entry one) and what the engine added
    // since: stock's callbacks run in the caller's `MetaM`.
    drop(senv);
    let v0 = state::run_left(rt, run);
    let r = match r {
        Ok(r) => r,
        Err(err) => {
            drop(v0);
            return boundary::abort(rt, old, err);
        }
    };
    let roots: Vec<Expr> = match &r {
        Ok(res) => std::iter::once(res.expr).chain(res.proof).collect(),
        Err(_) => Vec::new(),
    };
    boundary::leave_from(rt, old, &roots, v0)?;
    rt.host.simp_counts.native.0 += 1;
    let d = crate::instr::count() - t;
    rt.host.simp_counts.native.1 += d;
    if rt.trace_frames {
        eprintln!("[simp] native {}: {:.1} M ({:.1} M in the native simp)", if r.is_ok() { "ok" } else { "error" }, d as f64 / 1e6, (t_simp - t) as f64 / 1e6);
    }
    match r {
        Ok(res) => unsafe {
            let ro = lean_result(rt, res);
            // The state with what the run recorded (`recordSimpTheorem` and the diagnostic counters).
            inc(a[2] as O);
            let [u, uc, tc, cc, bk, steps] = rec.expect("a successful run's records");
            let f = rt.find_str("Leap.simpStateWith").expect("Leap.simpStateWith");
            let state = rt.call(f, &[a[2], u as u64, uc as u64, tc as u64, cc as u64, bk as u64, steps as u64])? as O;
            let pair = alloc_ctor(0, 2, 0);
            ctor_set(pair, 0, ro);
            ctor_set(pair, 1, state);
            Ok(io_ok(pair) as u64)
        },
        Err(e) => boundary::ex_error(rt, e),
    }
}

/// A native origin as Lean's `Simp.Origin` (owned): a theorem term's origin as Lean gave it.
fn lean_origin<C: Core>(rt: &mut Rt<H<C>>, term_origins: &[(Name, Obj<lean::SimpOrigin>)], o: &crate::elab::simp_stats::Origin) -> Obj<lean::SimpOrigin> {
    use crate::elab::simp_stats::Origin;
    let name = |rt: &mut Rt<H<C>>, n| super::syntax::lean_name_owned(&mut rt.host, n);
    match *o {
        Origin::Decl { name: n, post, inv } => Obj::<lean::SimpOrigin>::decl(name(rt, n), post as u8, inv as u8),
        Origin::Fvar(x) => Obj::<lean::SimpOrigin>::fvar(super::handles::fvar_name(&mut rt.host, x)),
        Origin::Other(k) | Origin::Stx { id: k, .. } => match term_origins.iter().find(|(t, _)| *t == k) {
            Some((_, lo)) => lo.clone(),
            None => match *o {
                Origin::Stx { ref stx, .. } => Obj::<lean::SimpOrigin>::stx(name(rt, k), super::syntax::to_lean_owned(&mut rt.host, stx)),
                _ => Obj::<lean::SimpOrigin>::other(name(rt, k)),
            },
        },
    }
}

impl<C: Core> crate::elab::Elab<C> {
    /// `recordSimpUses` visits the persistent map of used origins.
    pub(in crate::elab) fn simp_use_decls(&mut self, origins: &[crate::elab::simp_stats::Origin]) -> crate::meta::R<Vec<Name>> {
        use crate::elab::simp_stats::Origin;
        let decls: Vec<Name> = origins.iter().filter_map(|o| match o {
            Origin::Decl { name, .. } => Some(*name),
            _ => None,
        }).collect();
        if decls.len() < 2 {
            return Ok(decls);
        }
        let Some(mut meta) = super::Meta::enter(self) else { return Ok(decls) };
        let rt = &mut meta.rt;
        let origins: Vec<O> = origins.iter().map(|o| lean_origin(rt, &[], o).into_raw()).collect();
        let origins = env::State(lean_rt::prims::array::mk_array(&origins));
        let f = rt.host.fns.simp_use_decls;
        let decls = env::State(rt.call_borrowing(f, &[origins.0 as u64])
            .map_err(|e| crate::meta::Ex::error(format!("meta layer: {}", e.0)))? as O);
        Ok((0..unsafe { array_size(decls.0) }).map(|i| {
            super::syntax::native_name(&mut rt.host, unsafe { array_get(decls.0, i) })
        }).collect())
    }
}

pub(super) fn bad_key_entries<C: Core>(rt: &mut Rt<H<C>>, diag: &crate::elab::simp_stats::SimpDiag,
    origin: impl Fn(&mut Rt<H<C>>, &crate::elab::simp_stats::Origin) -> O) -> O {
    let entries: Vec<O> = diag.bad_keys.iter().map(|(o, keys, proof)| {
        let origin = origin(rt, o);
        let keys: Vec<_> = keys.iter().map(|&k| lean_discr_key(rt, k)).collect();
        let proof = expr(&mut rt.host, *proof).into_raw();
        let keys = Obj::<Array<lean::DiscrKey>>::array_of(keys.into_iter()).into_raw();
        super::syntax::mk(0, &[origin, super::syntax::mk(0, &[keys, proof])])
    }).collect();
    lean_rt::prims::array::mk_array(&entries)
}

fn lean_discr_key<C: Core>(rt: &mut Rt<H<C>>, key: Key) -> Obj<lean::DiscrKey> {
    type K = Obj<lean::DiscrKey>;
    let name = |rt: &mut Rt<H<C>>, n| super::syntax::lean_name_owned(&mut rt.host, n);
    let nat = |k: u32| Obj::<Nat>::small(k as usize);
    match key {
        Key::Star => K::star(),
        Key::Other => K::other(),
        Key::Arrow => K::arrow(),
        Key::Const(n, a) => K::const_(name(rt, n), nat(a)),
        Key::FVar(x, a) => K::fvar(super::handles::fvar_name(&mut rt.host, x), nat(a)),
        Key::Proj(n, i, a) => K::proj(name(rt, n), nat(i), nat(a)),
        Key::Str(n) => {
            let text = rt.elab().m.st_ref().names.last_str(n).expect("a string key");
            K::lit(Obj::<lean::Literal>::str_val(Obj::string_of(text)))
        }
        Key::Lit(n) => K::lit(Obj::<lean::Literal>::nat_val(Obj::<Nat>::of_u64(n))),
        Key::BigLit(id) => {
            let (n, _) = rt.elab().m.info().big_lits.iter().find(|&(_, &v)| id == v).expect("a big literal key");
            K::lit(Obj::<lean::Literal>::nat_val(Obj::<Nat>::of_big(n.clone().into())))
        }
    }
}

/// `(a, n)` (owned) of `a` (owned).
fn pair_nat(a: O, n: u32) -> O {
    unsafe {
        let p = alloc_ctor(0, 2, 0);
        ctor_set(p, 0, a);
        ctor_set(p, 1, bx(n as usize));
        p
    }
}

/// What the native run `m` recorded, as `Leap.simpStateWith`'s arguments after the state (owned): the theorems it
/// used in order, and its used, tried and congruence counters.
fn recorded<C: Core>(rt: &mut Rt<H<C>>, m: &Mapped) -> [O; 6] {
    use lean_rt::prims::array::mk_array;
    let st = &m.ctx.stats;
    let used: Vec<O> = st.used.to_array().iter().map(|o| lean_origin(rt, &m.term_origins.0, o).into_raw()).collect();
    let counts = |rt: &mut Rt<H<C>>, c: &im::HashMap<crate::elab::simp_stats::OriginId, (crate::elab::simp_stats::Origin, u32)>| {
        let v: Vec<O> = c.values().map(|(o, n)| pair_nat(lean_origin(rt, &m.term_origins.0, o).into_raw(), *n)).collect();
        mk_array(&v)
    };
    let used_counts = counts(rt, &st.diag.used);
    let tried_counts = counts(rt, &st.diag.tried);
    let congr: Vec<O> = st.diag.congr.iter().map(|(&n, &k)| {
        let ln = super::syntax::lean_name(&mut rt.host, n);
        inc(ln);
        pair_nat(ln, k)
    }).collect();
    [mk_array(&used), used_counts, tried_counts, mk_array(&congr), bad_key_entries(rt, &st.diag, |rt, o| lean_origin(rt, &m.term_origins.0, o).into_raw()), bx(m.ctx.steps as usize)]
}

/// Reindex the theorems of the caller's already constructed simp context.
fn install_mapped_theorems<C: Core>(rt: &mut Rt<H<C>>, m: &mut Mapped) -> crate::meta::R<()> {
    let tr = |t: lean_rt::interp::Trap| crate::meta::Ex::Error(format!("meta layer: {}", t.0).into());
    let mut decls = Vec::new();
    let mut aux = Vec::new();
    for entry in &m.added {
        match entry {
            MappedThm::Decl(decl) => decls.push(*decl),
            MappedThm::Aux(thm) => aux.push(thm.clone()),
            MappedThm::Stored { proof, levels, post, perm, rfl, backward_rfl, name, inv, keys, prio } => {
                if !decls.is_empty() {
                    rt.elab().add_local_thms(&mut m.ctx, &decls)?;
                    decls.clear();
                }
                let h = to_expr(&mut rt.host, unsafe { Ref::from_raw(proof.0) }).map_err(tr)?;
                let ps = {
                    let lv = &mut rt.elab().m.st().lv;
                    let levels: Vec<_> = levels.iter().map(|&n| lv.param(n)).collect();
                    lv.list(&levels)
                };
                let thm = crate::elab::simp::LocalThm {
                    proof: crate::elab::simp::LocalProof::Term(h, ps), post: *post, perm: *perm, rfl: *rfl,
                    backward_rfl: *backward_rfl,
                    origin: crate::elab::simp_stats::Origin::Decl { name: *name, post: *post, inv: *inv },
                    keys: keys.clone(), prio: *prio,
                };
                rt.elab().apply_simp_entry(&mut m.ctx, crate::elab::simp_args::SimpEntry::Thm(thm));
            }
            MappedThm::Term { proof, post, key, prio } => {
                if !decls.is_empty() {
                    rt.elab().add_local_thms(&mut m.ctx, &decls)?;
                    decls.clear();
                }
                let h = to_expr(&mut rt.host, unsafe { Ref::from_raw(proof.0) }).map_err(tr)?;
                let origin = crate::elab::simp_stats::Origin::Other(*key);
                rt.elab().add_hyp_thm_as(&mut m.ctx, h, false, !post, origin, *prio)?;
            }
        }
    }
    if !decls.is_empty() {
        rt.elab().add_local_thms(&mut m.ctx, &decls)?;
    }
    // Auxiliary constants are added after declarations, whose index can be cached for a context without locals.
    for thm in aux {
        rt.elab().apply_simp_entry(&mut m.ctx, crate::elab::simp_args::SimpEntry::Thm(thm));
    }
    m.ctx.erased.extend(m.erased.iter().copied());
    Ok(())
}

/// The native simp of `e` (borrowed) with the theorems `m` adds.
fn native_simp<C: Core>(rt: &mut Rt<H<C>>, m: &mut Mapped, e: O) -> crate::meta::R<SRes> {
    // The linter checks theorem construction, which the caller has already done.
    let check_rfl = std::mem::replace(&mut rt.elab().m.opts_mut().simp_rfl_check_transparency, false);
    let tracking = (!m.ctx.index_zeta_set.is_empty()).then(|| rt.elab().m.enter_zeta_tracking());
    let installed = install_mapped_theorems(rt, m);
    if let Some(tracking) = tracking {
        m.ctx.init_used_zeta_delta.extend(rt.elab().m.exit_zeta_tracking(tracking));
    }
    rt.elab().m.opts_mut().simp_rfl_check_transparency = check_rfl;
    installed?;
    let e = to_expr(&mut rt.host, unsafe { Ref::from_raw(e) })
        .map_err(|e| crate::meta::Ex::error(format!("meta layer: {}", e.0)))?;
    let r = rt.elab().simp_catching_runtime(&mut m.ctx, e)?;
    // `mainCore`'s `recordSimpUses`.
    rt.elab().record_simp_uses(&m.ctx)?;
    Ok(r)
}

/// A `Simp.Result`.
fn lean_result<C: Core>(rt: &mut Rt<H<C>>, res: SRes) -> O {
    unsafe {
        let ro = alloc_ctor(0, 2, 1);
        ctor_set(ro, 0, expr(&mut rt.host, res.expr).into_raw());
        ctor_set(ro, 1, opt(res.proof.map(|p| expr(&mut rt.host, p).into_raw())));
        *ctor_scalar(ro, 2, 0) = res.cache as u8;
        ro
    }
}

fn opt(o: Option<O>) -> O {
    match o {
        None => bx(0),
        Some(v) => unsafe {
            let s = alloc_ctor(1, 1, 0);
            ctor_set(s, 0, v);
            s
        },
    }
}

fn io_ok(v: O) -> O {
    lean_rt::prims::sys::io_ok(v)
}

/// Call `h` on `arg` (borrowed) with its `SimpM` context, the engine's local context, metavariable context and
/// discharge depth: the value of its result.
/// `callback` for a simproc a native simp tactic uses: in a `SimpM` context made for the call (`Leap.simpCallbackEnv`)
/// over the engine's state, the run's own synchronized versions set aside meanwhile.
fn native_callback<C: Core>(rt: &mut Rt<H<C>>, f: O, ctx: *mut SimpCtx, root: Expr) -> R<crate::meta::R<O>> {
    let outer = rt.host.sync.suspend();
    let r = (|| -> R<crate::meta::R<O>> {
        let ctx = unsafe { &mut *ctx };
        let mut roots = vec![root];
        let same_sets = |t: &LeanThms| t.base == ctx.base && t.sets == ctx.sets;
        let current = ctx.lean_thms.as_ref().filter(|t| same_sets(t) && t.version == ctx.overlay_version).map(|t| t.full.clone());
        let mk = match current {
            Some(_) => {
                callback_thms_roots(rt, ctx, &mut roots);
                env::State(bx(0))
            }
            None => {
                let inputs = callback_thms_inputs(rt, ctx, &mut roots)?;
                env::State(callback_thms_closure(rt, inputs)?)
            }
        };
        let c = rt.elab().m.lctx();
        let epoch0 = rt.host.exts.newest_epoch();
        let spec = super::frame::callback_spec(rt, super::frame::FrameIn { lctx: c, roots: &roots, ref_stx: bx(0), command: false })?;
        let env0 = env::State::retain(spec.borrow().env().raw());
        let spec = env::State(spec.into_raw());
        let config = env::State(lean_config(&ctx.cfg).into_raw());
        let user = match &ctx.user_config {
            Some(options) => options.0.clone(),
            None => env::State(rt.call(rt.host.fns.options_empty, &[])? as O),
        };
        let some = |o: &env::State| Obj::<lean_rt::view::Opt<Any>>::some(o.ref_handle().to_owned()).into_raw();
        let cached = env::State(ctx.lean_thms.as_ref().filter(|t| same_sets(t)).map_or(bx(0), |t| some(&t.thms)));
        let full = env::State(current.as_ref().map_or(bx(0), some));
        let initial_messages = super::messages::current_logs(rt)?;
        let entry = rt.host.fns.simp_callback_env;
        let args = [config.argument(rt, entry, 0), user.argument(rt, entry, 1), full.argument(rt, entry, 2), cached.argument(rt, entry, 3),
            mk.argument(rt, entry, 4), spec.argument(rt, entry, 5), bx(0) as u64];
        let ex = env::call_io(rt, entry, &args, "simp's callback environment")?;
        drop(spec);
        // `Except String (MethodsRef × Context × … × IO.Ref Core.State × SimpTheoremsArray × SimpTheoremsArray)`.
        // SAFETY: the call's owned result.
        let result = unsafe { Obj::from_raw(ex) };
        let ex = result.borrow();
        if ex.obj_tag() == 0 {
            return Ok(Err(crate::meta::Ex::error(ex.field(0).str().to_string())));
        }
        let mut objs = [bx(0); 7];
        let mut t = ex.field(0);
        for o in objs.iter_mut() {
            *o = t.field(0).to_owned().into_raw();
            t = t.field(1);
        }
        if is_scalar(full.0) {
            let state = |o: Ref<'_>| env::State(o.to_owned().into_raw());
            ctx.lean_thms = Some(LeanThms {
                sets: ctx.sets.clone(), base: ctx.base, thms: state(t.field(1)), version: ctx.overlay_version, full: state(t.field(0)),
            });
        }
        drop(result);
        let senv = Rc::new(SimpEnv { objs });
        state::run_entered(rt, senv.id());
        let outer_core = rt.host.core_state.replace(Some(objs[6]));
        let result = callback_in(rt, f, &senv, ctx, root);
        rt.host.core_state.set(outer_core);
        state::run_dropped(rt, senv.id());
        if result.is_ok() {
            let env = unsafe { ctor_get(*cell_val(objs[6]), 0) };
            if env != env0.0 || rt.host.exts.newest_epoch() != epoch0 {
                let env = env::State::retain(env);
                super::frame::finish_environment(rt, &env0, env.0, epoch0)?;
            }
        }
        super::messages::finish_core(rt, initial_messages, objs[6])?;
        result
    })();
    state::stash_callback(rt, outer);
    r
}

/// The local theorem proofs with metavariables, which the callback's frame must have for the run's cached theorems.
fn callback_thms_roots<C: Core>(rt: &mut Rt<H<C>>, ctx: &SimpCtx, roots: &mut Vec<Expr>) {
    let st = rt.elab().m.st_ref();
    for t in &ctx.local {
        if let crate::elab::simp::LocalProof::Term(proof, _) = t.proof && !ctx.erased.contains(&t.origin.id()) && st.ex.has_any_mvar(proof) {
            roots.push(proof);
        }
    }
}

/// Encode the run's theorem overlay, putting each proof's metavariables in the callback's frame.
fn callback_thms_inputs<C: Core>(rt: &mut Rt<H<C>>, ctx: &SimpCtx, roots: &mut Vec<Expr>) -> R<[Obj; 5]> {
    use crate::elab::simp::LocalProof;
    use crate::elab::simp_stats::{Origin, OriginId};
    use crate::level::LNode;

    let mut thms = Vec::new();
    for t in &ctx.local {
        if ctx.erased.contains(&t.origin.id()) {
            continue;
        }
        let (proof, params, backward) = match t.proof {
            LocalProof::Const(n) => {
                let e = rt.elab().m.st().cnst(n, &[]);
                (e, Vec::new(), rt.elab().m.info().backward_defeq.contains(&n))
            }
            other => {
                let e = rt.elab();
                let (proof, ps) = match other {
                    LocalProof::Term(proof, ps) => (proof, ps),
                    _ => {
                        let proof = e.local_proof(other).map_err(|e| lean_rt::interp::Trap(format!("{e:?}")))?;
                        let proof = e.m.instantiate_mvars(proof);
                        e.abstract_term_mvars(proof).map_err(|e| lean_rt::interp::Trap(format!("{e:?}")))?
                    }
                };
                let levels = &e.m.st_ref().lv;
                let params = levels.list_get(ps).iter().map(|&p| match levels.get(p) {
                    LNode::Param(n) => n,
                    _ => unreachable!("simp theorem universe parameter"),
                }).collect();
                (proof, params, t.backward_rfl)
            }
        };
        if rt.elab().m.st_ref().ex.has_any_mvar(proof) {
            roots.push(proof);
        }
        thms.push((t, proof, params, backward));
    }

    let names = |rt: &mut Rt<H<C>>, ns: &[Name]| {
        let ns: Vec<_> = ns.iter().map(|&n| super::syntax::lean_name_owned(&mut rt.host, n)).collect();
        Obj::<Array<lean::Name>>::array_of(ns.into_iter())
    };
    let thms: Vec<_> = thms.into_iter().map(|(t, proof, params, backward)| {
        let keys: Vec<_> = t.keys.iter().map(|&k| lean_discr_key(rt, k)).collect();
        let keys = Obj::<Array<lean::DiscrKey>>::array_of(keys.into_iter());
        let params = names(rt, &params);
        let proof = super::handles::term(&mut rt.host, proof);
        let origin = lean_origin(rt, &[], &t.origin);
        Obj::<lean::MetaSimpTheorem>::new(keys, params, proof, Obj::<Nat>::small(t.prio as usize), t.post, t.perm, origin, t.rfl, backward)
    }).collect();
    let mut unfold: Vec<Obj> = ctx.unfold.iter().map(|&n| super::syntax::lean_name_owned(&mut rt.host, n).erase()).collect();
    unfold.extend(ctx.unfold_fvars.iter().map(|&x| super::handles::fvar_name(&mut rt.host, x).erase()));
    let erased: Vec<_> = ctx.erased.iter().map(|&id| {
        let origin = match id {
            OriginId::Decl(name, inv) => Origin::Decl { name, post: true, inv },
            OriginId::Fvar(x) => Origin::Fvar(x),
            OriginId::Key(n) => Origin::Other(n),
        };
        lean_origin(rt, &[], &origin)
    }).collect();
    let has_base = ctx.base.is_some_and(|base| ctx.sets.first() == Some(&base));
    Ok([names(rt, &ctx.sets).erase(), Obj::scalar(has_base as usize), Obj::<Array<lean::MetaSimpTheorem>>::array_of(thms.into_iter()).erase(),
        Obj::<Array<Any>>::array_of(unfold.into_iter()).erase(), Obj::<Array<lean::SimpOrigin>>::array_of(erased.into_iter()).erase()])
}

/// `Leap.callbackSimpTheorems` applied to the run's theorem overlay.
fn callback_thms_closure<C: Core>(rt: &mut Rt<H<C>>, fixed: [Obj; 5]) -> R<O> {
    let f = rt.find_str("Leap.callbackSimpTheorems").expect("Leap.callbackSimpTheorems");
    let f = super::boxed_function(rt, f)?;
    let arity = rt.arity(f).expect("IR of Leap.callbackSimpTheorems");
    unsafe {
        let c = alloc_closure(f as usize, arity as u16, fixed.len() as u16);
        for (i, o) in fixed.into_iter().enumerate() {
            *closure_args(c).add(i) = o.into_raw();
        }
        Ok(c)
    }
}

fn callback<C: Core>(rt: &mut Rt<H<C>>, h: &LeanFn, ctx: *mut SimpCtx, root: Expr) -> R<crate::meta::R<O>> {
    match unsafe { (*ctx).lean_env.clone() } {
        Some(e) => {
            let core_ref = e.0.objs[6];
            let initial = super::messages::resume_core(rt, core_ref)?;
            let result = callback_in(rt, h.f, &e.0, ctx, root);
            super::messages::finish_core(rt, initial, core_ref)?;
            result
        }
        None => native_callback(rt, h.f, ctx, root),
    }
}

/// Call `f` (borrowed) on `root` in the context `e`.
fn callback_in<C: Core>(rt: &mut Rt<H<C>>, f: O, e: &Rc<SimpEnv>, ctx: *mut SimpCtx, root: Expr) -> R<crate::meta::R<O>> {
    let depth = unsafe { (*ctx).discharge_depth };
    let t0 = crate::instr::count();
    let [methods, sctx, sref, meta_ctx, ms_ref, core_ctx, cs_ref] = e.objs;
    let root_only = [root];
    let mut roots = std::borrow::Cow::Borrowed(root_only.as_slice());
    super::postponed::extend_roots(&mut rt.elab().m, &mut roots);
    let postponed = rt.elab().m.postponed_levels().to_vec();
    // SAFETY: the callback environment holds a `Meta.State` reference.
    let ms: Ref<'_, lean_rt::view::StRef<lean_rt::views::MetaState>> = unsafe { Ref::from_raw(ms_ref).cast() };
    super::postponed::write_state(rt, ms, &postponed,
        unsafe { Ref::from_raw(core_ctx).cast() }, unsafe { Ref::from_raw(meta_ctx).cast() })?;
    let (mctx, checkpoint) = state::run_callback_context(rt, e.id(), &roots)?;
    ms.modify(rt, |st| {
        let mut st = st.into_mut();
        st.set_mctx(mctx);
        (st.into_obj(), ())
    })?;
    let c = rt.elab().m.lctx();
    let result = (|| -> R<_> {
        let lctx = state::lean_lctx(rt, c)?;
        let insts = state::lean_insts(rt, c)?;
        // SAFETY: the callback environment's `Meta.Context` and `Simp.Context`.
        let (m, s): (Ref<'_, lean::MetaContext>, Ref<'_, lean::MetaSimpContext>) = unsafe { (Ref::from_raw(meta_ctx).cast(), Ref::from_raw(sctx).cast()) };
        let mut m = m.to_owned().into_mut();
        m.set_lctx(lctx);
        m.set_local_instances(insts);
        let meta_ctx2 = m.into_obj().into_raw();
        let mut s = s.to_owned().into_mut();
        s.set_discharge_depth(depth);
        s.set_in_d_simp(unsafe { (*ctx).in_dsimp });
        let sctx2 = s.into_obj().into_raw();
        let arg = expr(&mut rt.host, root).into_raw();
        let core_ctx = boundary::core_at_depth(core_ctx, rt.elab().m.recursion_depth().current);
        for o in [f, methods, sref, ms_ref, cs_ref] {
            inc(o);
        }
        let t1 = crate::instr::count();
        let used0 = simp_used_count(rt, sref)?;
        rt.host.simp_runs.push(ActiveRun { methods, ctx });
        let r = rt.apply(f, &[arg, methods, sctx2, sref, meta_ctx2, ms_ref, core_ctx, cs_ref, bx(0)]);
        rt.host.simp_runs.pop();
        let r = unsafe { Obj::from_raw(r?) };
        // The callback shares the run's `Simp.State`: what Lean code recorded as used in it (a `simp` of its own, run
        // with other methods) is the run's.
        for o in simp_used_since(rt, sref, used0)? {
            unsafe { (*ctx).stats.used.insert(o) };
        }
        let t2 = crate::instr::count();
        let st = unsafe { *cell_val(ms_ref) };
        state::sync(rt, unsafe { ctor_get(st, 0) })?;
        Ok((r, t1, t2))
    })();
    rt.elab().m.set_lctx(c);
    state::run_callback_left(rt, e.id(), checkpoint, result.is_ok());
    let (r, t1, t2) = result?;
    let postponed = super::postponed::read_state(rt, unsafe { Ref::from_raw(ms_ref).cast() })?;
    rt.elab().m.replace_postponed_levels(postponed);
    let cb = &mut rt.host.simp_counts.callbacks;
    cb.0 += 1;
    cb.1 += t1 - t0;
    cb.2 += t2 - t1;
    cb.3 += crate::instr::count() - t2;
    let (v, failed) = (r.borrow().field(0).to_owned(), r.borrow().obj_tag() != 0);
    drop(r);
    if failed {
        return Ok(Err(super::frame::exception(rt, v.borrow().raw())?));
    }
    Ok(Ok(v.into_raw()))
}

/// How many theorems the `Simp.State` in `sref` (borrowed) records as used.
fn simp_used_count<C: Core>(rt: &mut Rt<H<C>>, sref: O) -> R<usize> {
    let f = rt.find_str("Leap.simpUsedCount").expect("Leap.simpUsedCount");
    let n = rt.call_borrowing(f, &[unsafe { *cell_val(sref) } as u64])?;
    Ok(nat_value(n as O).expect("a used theorem count"))
}

/// The theorems the `Simp.State` in `sref` (borrowed) records as used from the `n`th on, in order.
fn simp_used_since<C: Core>(rt: &mut Rt<H<C>>, sref: O, n: usize) -> R<Vec<crate::elab::simp_stats::Origin>> {
    let f = rt.find_str("Leap.simpUsedSince").expect("Leap.simpUsedSince");
    let os = rt.call_borrowing(f, &[unsafe { *cell_val(sref) } as u64, bx(n) as u64])? as O;
    // SAFETY: `Leap.simpUsedSince`'s owned `Array Origin`.
    let os: Obj<Array<lean::SimpOrigin>> = unsafe { Obj::from_raw(os).cast() };
    os.borrow().iter().map(|o| native_origin(rt, o)).collect()
}

/// Lean's `Simp.Origin` (borrowed) as a native origin.
fn native_origin<C: Core>(rt: &mut Rt<H<C>>, o: Ref<'_, lean::SimpOrigin>) -> R<crate::elab::simp_stats::Origin> {
    use crate::elab::simp_stats::Origin;
    Ok(match o.view() {
        SimpOriginView::Decl(d) => Origin::Decl { name: native_name_ref(&mut rt.host, d.decl_name()), post: d.post() != 0, inv: d.inv() != 0 },
        SimpOriginView::Fvar(x) => match rt.host.hs.fvar_of.get(&NameKey(x.fvar_id().raw())) {
            Some(&id) => Origin::Fvar(id),
            None => Origin::Other(native_name_ref(&mut rt.host, x.fvar_id())),
        },
        SimpOriginView::Stx(x) => Origin::Stx { id: native_name_ref(&mut rt.host, x.id()), stx: super::syntax::of_lean(&mut rt.host, x.ref_().erase())? },
        SimpOriginView::Other(x) => Origin::Other(native_name_ref(&mut rt.host, x.name())),
    })
}

fn engine<C: Core, T>(r: R<crate::meta::R<T>>) -> crate::meta::R<T> {
    r.unwrap_or_else(|t| Err(crate::meta::Ex::Error(format!("meta layer: {}", t.0).into())))
}

impl<C: Core> Elab<C> {
    pub(crate) fn lean_meta_discharge(&mut self, h: &LeanDisch, ctx: &mut SimpCtx, ty: Expr) -> crate::meta::R<Option<Expr>> {
        let mut meta = super::Meta::enter(self).expect("the meta layer runs the simp that calls back");
        let rt = &mut meta.rt;
        let r = engine::<C, _>(callback(rt, &h.0, ctx, ty))?;
        let out = if is_scalar(r) {
            None
        } else {
            Some(engine::<C, _>(to_expr(&mut rt.host, unsafe { Ref::from_raw(r) }.field(0)).map(Ok))?)
        };
        dec(r);
        Ok(out)
    }

    /// The Lean simprocs a native `simp` call uses, as Lean's `mkSimpContext` and `elabSimpArgs` compute them (the
    /// default simprocs unless `only`, those of the simp sets `sets` among its arguments, the simprocs `listed` among
    /// them, each post unless `↓`), into `ctx`, without those `ctx` erases: those the native simp does not implement
    /// are called back with `ctx`'s configuration.
    pub(crate) fn lean_meta_simprocs(&mut self, ctx: &mut SimpCtx, only: bool, sets: &[Name], listed: &[(Name, bool)]) -> crate::meta::R<()> {
        let mut meta = super::Meta::enter(self).expect("the meta layer runs the simp that calls back");
        let rt = &mut meta.rt;
        let r = (|| -> R<crate::meta::R<()>> {
            let module = rt.elab().module;
            let env_root = env::environment(rt, module)?;
            let env = env_root.0;
            if ctx.user_congr {
                let f = super::fun(rt, "Leap.simpCongrTheoremsIn");
                let state = env::State(rt.call_borrowing(f, &[env as u64])? as O);
                ctx.congr_view = Some(congr_view(rt, state)?);
            }
            let opts = super::options::caller(rt)?.into_raw() as u64;
            let names = |rt: &mut Rt<H<C>>, ns: &[Name]| -> O {
                let ns: Vec<O> = ns.iter().map(|&n| super::syntax::lean_name(&mut rt.host, n)).collect();
                lean_rt::prims::array::mk_array(&ns)
            };
            let (sets_n, listed_n) = (sets.len(), listed.len());
            let sets = names(rt, sets);
            let listed: Vec<O> = listed.iter().map(|&(n, post)| {
                Obj::ctor(0, [super::syntax::lean_name_owned(&mut rt.host, n).erase(), Obj::scalar(post as usize)], 0).into_raw()
            }).collect();
            let listed = lean_rt::prims::array::mk_array(&listed);
            let f = rt.host.fns.simprocs_array;
            let ex = env::call_io(rt, f, &[(!only) as u64, sets as u64, listed as u64, env_root.argument(rt, f, 3), opts, bx(0) as u64], "the simprocs array")?;
            // SAFETY: the call's owned `Except String SimprocsArray`.
            let ex: Obj = unsafe { Obj::from_raw(ex) };
            let ex = ex.borrow();
            if ex.obj_tag() == 0 {
                return Ok(Err(crate::meta::Ex::error(ex.field(0).str().to_string())));
            }
            let simprocs = ex.field(0).downcast::<Array<lean::MetaSimpSimprocs>>().map_err(lean_rt::interp::Trap)?;
            let sp_bases = bases(rt, "Lean.Meta.Simp.simprocExtensionMapRef", env)?;
            for sp in simprocs.iter() {
                let s = match cached_simprocs_of(rt, sp, &sp_bases) {
                    Ok(s) => s,
                    Err(m) => return Ok(Err(crate::meta::Ex::error(m))),
                };
                add_simprocs(ctx, &s);
            }
            if rt.trace_frames {
                let names = &rt.elab().m.st_ref().names;
                let procs: Vec<String> = ctx.lean_simprocs.iter().map(|s| names.display(s.name).to_string()).collect();
                eprintln!("[simp] simprocs (only {only}, sets {}, listed {}): {}", sets_n, listed_n, procs.join(" "));
            }
            Ok(Ok(()))
        })();
        drop(meta);
        engine::<C, _>(r)
    }

    /// Whether Lean registers a simp extension (`getSimpExtension?`) or a simproc extension
    /// (`Simp.getSimprocExtension?`) under the name `n`: a simp set `simp`'s arguments may name.
    pub(crate) fn lean_meta_simp_ext_registered(&mut self, n: Name) -> crate::meta::R<bool> {
        let mut meta = super::Meta::enter(self).expect("the meta layer runs the simp that calls back");
        let rt = &mut meta.rt;
        let r = (|| -> R<crate::meta::R<bool>> {
            for map in ["Lean.Meta.simpExtensionMapRef", "Lean.Meta.Simp.simprocExtensionMapRef"] {
                let m = ref_const(rt, map)?;
                // SAFETY: the constant holds a `Std.HashMap Name ScopedEnvExtension`.
                let entries: Ref<'_, lean::HashMapRaw<lean::Name, Any>> = unsafe { Ref::from_raw(m.0).cast() };
                for (k, _) in hashmap_entries(entries) {
                    if native_name_ref(&mut rt.host, k) == n {
                        return Ok(Ok(true));
                    }
                }
            }
            Ok(Ok(false))
        })();
        drop(meta);
        engine::<C, _>(r)
    }

    /// The extension's name of simp set `n` (Lean's `getSimpExtension?`), when one is registered.
    pub(crate) fn lean_simp_extension_name(&mut self, n: Name) -> crate::meta::R<Option<Name>> {
        let Some(mut meta) = super::Meta::enter(self) else { return Ok(None) };
        let rt = &mut meta.rt;
        let r = (|| -> R<Option<Name>> {
            let f = rt.find_str("Leap.simpExtensionName?").expect("Leap.simpExtensionName?");
            let ln = super::syntax::lean_name(&mut rt.host, n);
            // SAFETY: the call's owned `Option Name`.
            let o: Obj<lean_rt::view::Opt<lean::Name>> = unsafe { Obj::from_raw(super::env::call_io(rt, f, &[ln as u64, bx(0) as u64], "a simp set's extension")?).cast() };
            Ok(o.borrow().get().map(|n| native_name_ref(&mut rt.host, n)))
        })();
        drop(meta);
        r.map_err(|lean_rt::interp::Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}")))
    }

    /// Whether `n` is a simproc (Lean's `Simp.isSimproc`): a declaration with simproc keys, of the module or an
    /// imported one, or a builtin simproc.
    pub(crate) fn lean_meta_is_simproc(&mut self, n: Name) -> crate::meta::R<bool> {
        let mut meta = super::Meta::enter(self).expect("the meta layer runs the simp that calls back");
        let rt = &mut meta.rt;
        let r = (|| -> R<crate::meta::R<bool>> {
            let module = rt.elab().module;
            let env_root = env::environment(rt, module)?;
            let opts = super::options::caller(rt)?.into_raw() as u64;
            let ln = super::syntax::lean_name(&mut rt.host, n);
            let out = rt.call(rt.host.fns.is_simproc_decl, &[ln as u64, env_root.argument(rt, rt.host.fns.is_simproc_decl, 1), opts, bx(0) as u64])? as O;
            let b = env::est_value(rt, out, "Simp.isSimproc")?;
            Ok(Ok(unbx(b) != 0))
        })();
        drop(meta);
        engine::<C, _>(r)
    }

    pub(crate) fn lean_meta_simproc(&mut self, h: &LeanSimproc, ctx: &mut SimpCtx, e: Expr) -> crate::meta::R<Step> {
        let mut meta = super::Meta::enter(self).expect("the meta layer runs the simp that calls back");
        let rt = &mut meta.rt;
        let result = (|| {
            if rt.trace_frames {
                eprintln!("[simp] simproc {}", rt.elab().m.st_ref().names.display(h.name));
            }
            let r = engine::<C, _>(callback(rt, &h.h, ctx, e))?;
            if h.dsimp {
                let s = transform_step(rt, r);
                dec(r);
                return engine::<C, _>(s.map(Ok));
            }
            let s = (|| -> R<Step> {
                unsafe {
                    let res = |o: O, rt: &mut Rt<H<C>>| -> R<SRes> {
                        let ex = to_expr(&mut rt.host, Ref::from_raw(o).field(0))?;
                        let p = ctor_get(o, 1);
                        let proof = if is_scalar(p) { None } else { Some(to_expr(&mut rt.host, Ref::from_raw(p).field(0))?) };
                        // `SimprocEntry.try` applies `Result.addExtraArgs`, which makes a cacheable result.
                        Ok(SRes::new(ex, proof))
                    };
                    Ok(match tag(r) {
                        0 => Step::Done(res(ctor_get(r, 0), rt)?),
                        1 => Step::Visit(res(ctor_get(r, 0), rt)?),
                        _ => {
                            let o = ctor_get(r, 0);
                            Step::Continue(if is_scalar(o) { None } else { Some(res(ctor_get(o, 0), rt)?) })
                        }
                    })
                }
            })();
            dec(r);
            engine::<C, _>(s.map(Ok))
        })();
        drop(meta);
        result
    }

    pub(crate) fn lean_meta_dsimproc(&mut self, h: &LeanSimproc, ctx: &mut SimpCtx, e: Expr) -> crate::meta::R<Step> {
        let mut meta = super::Meta::enter(self).expect("the meta layer runs the simp that calls back");
        let rt = &mut meta.rt;
        let result = (|| {
            if rt.trace_frames {
                eprintln!("[simp] dsimproc {}", rt.elab().m.st_ref().names.display(h.name));
            }
            let r = engine::<C, _>(callback(rt, &h.h, ctx, e))?;
            let s = transform_step(rt, r);
            dec(r);
            engine::<C, _>(s.map(Ok))
        })();
        drop(meta);
        result
    }
}

/// A `TransformStep` (borrowed) as a step without proofs.
fn transform_step<C: Core>(rt: &mut Rt<H<C>>, r: O) -> R<Step> {
    unsafe {
        Ok(match tag(r) {
            0 => Step::Done(SRes::same(to_expr(&mut rt.host, Ref::from_raw(r).field(0))?)),
            1 => Step::Visit(SRes::same(to_expr(&mut rt.host, Ref::from_raw(r).field(0))?)),
            _ => {
                let o = ctor_get(r, 0);
                Step::Continue(if is_scalar(o) { None } else { Some(SRes::same(to_expr(&mut rt.host, Ref::from_raw(o).field(0))?)) })
            }
        })
    }
}

use crate::expr::Expr;

/// Release the bounded cache of native conversions and the source states it retains.
pub(super) fn clear_simprocs_cache<C: Core>(rt: &mut Rt<H<C>>) {
    for (_, (o, _)) in rt.host.simprocs_cache.drain() {
        dec(o);
    }
}

/// The native run a `SimpM` call with the methods `methods` continues: the innermost one whose callback received them.
fn active_run<C: Core>(rt: &Rt<H<C>>, methods: O) -> Option<*mut SimpCtx> {
    rt.host.simp_runs.iter().rev().find(|r| r.methods == methods).map(|r| r.ctx)
}

/// Run `f` on the native run `ctx` with the `SimpM` arguments `a` (`e`, methods, `Simp.Context`, `Simp.State`
/// reference, `Meta.Context`, `Meta.State` reference, …, borrowed) as `mainCore` runs the native simp: Lean's
/// metavariable context synchronized in, and back with what the engine added (`roots` of the value).
fn continue_run<C: Core, T>(rt: &mut Rt<H<C>>, a: &[u64], ctx: *mut SimpCtx, roots: impl Fn(&T) -> Vec<Expr>,
    f: impl FnOnce(&mut Elab<C>, &mut SimpCtx, Expr) -> crate::meta::R<T>) -> R<crate::meta::R<T>> {
    let old = boundary::enter_words(rt, &a[4..8])?;
    // The step's callbacks continue the caller's context: a run's callbacks through the run's callback context, a
    // native simp tactic's through its callback frames. The caller then goes on from what they left of it.
    enum Callers {
        Run(usize),
        Frames(usize, Obj<lean_rt::views::MetavarContext>, u64),
    }
    let callers = match unsafe { (*ctx).lean_env.as_ref().map(|e| e.0.id()) } {
        Some(run) => {
            state::run_entered(rt, run);
            Callers::Run(run)
        }
        None => {
            let n = rt.host.sync.versions.len();
            // The entry checkpoint, pinned while the step adds versions after it.
            let v0 = rt.host.sync.versions[n - 1].context().to_owned();
            Callers::Frames(n, v0, state::continue_caller_in_callbacks(rt))
        }
    };
    let r = match to_expr(&mut rt.host, unsafe { Ref::from_raw(a[0] as O) }) {
        Ok(e) => f(rt.elab(), unsafe { &mut *ctx }, e),
        Err(t) => Err(crate::meta::Ex::Error(format!("meta layer: {}", t.0).into())),
    };
    let m = match callers {
        Callers::Run(run) => state::run_left(rt, run),
        Callers::Frames(n, v0, caller) => {
            state::truncate(rt, n);
            match state::callback_context_after(rt, caller) {
                Some(m) => { drop(v0); m }
                None => v0,
            }
        }
    };
    let rs = r.as_ref().map(&roots).unwrap_or_default();
    boundary::leave_from(rt, old, &rs, m)?;
    Ok(r)
}

/// The `EIO` result of a native step: `ok` with `v`, or the error thrown.
fn step_out<C: Core, T>(rt: &mut Rt<H<C>>, r: crate::meta::R<T>, v: impl FnOnce(&mut Rt<H<C>>, T) -> O) -> R<u64> {
    match r {
        Ok(x) => Ok(io_ok(v(rt, x)) as u64),
        Err(e) => boundary::ex_error(rt, e),
    }
}

fn res_roots(r: &SRes) -> Vec<Expr> {
    std::iter::once(r.expr).chain(r.proof).collect()
}

/// A `Simp.Step`.
fn lean_step<C: Core>(rt: &mut Rt<H<C>>, s: Step) -> O {
    unsafe {
        let (t, r) = match s {
            Step::Done(r) => (0, Some(r)),
            Step::Visit(r) => (1, Some(r)),
            Step::Continue(r) => (2, r),
        };
        let o = alloc_ctor(t, 1, 0);
        let r = r.map(|r| lean_result(rt, r));
        ctor_set(o, 0, if t == 2 { opt(r) } else { r.unwrap() });
        o
    }
}

fn step_roots(s: &Step) -> Vec<Expr> {
    match s {
        Step::Done(r) | Step::Visit(r) | Step::Continue(Some(r)) => res_roots(r),
        Step::Continue(None) => Vec::new(),
    }
}

lean_rt::prim! {
    /// `Simp.simp e` (`simpImpl`) in `SimpM`: the native run's simp when the methods are a native run's, else Lean's.
    fn simp_impl[C: Core](rt: H<C>, e: Obj, methods: Obj, ctx: Obj, sref: Obj, mctx: Obj, msref: Obj, cctx: Obj, csref: Obj, _w: Erased) -> Obj {
        let a = [e.borrow().raw(), methods.borrow().raw(), ctx.borrow().raw(), sref.borrow().raw(), mctx.borrow().raw(), msref.borrow().raw(), cctx.borrow().raw(), csref.borrow().raw(), bx(0)].map(|x| x as u64);
        let Some(run) = active_run(rt, methods.borrow().raw()) else {
            return owned(rt.fallback(&a));
        };
        let r = continue_run(rt, &a, run, res_roots, |m, ctx, e| m.simp(ctx, e))?;
        owned(step_out(rt, r, lean_result))
    }
}

lean_rt::prim! {
    /// `Simp.dsimp e` (`dsimpImpl`), as `simp_impl`.
    fn dsimp_impl[C: Core](rt: H<C>, e: Obj, methods: Obj, ctx: Obj, sref: Obj, mctx: Obj, msref: Obj, cctx: Obj, csref: Obj, _w: Erased) -> Obj {
        let a = [e.borrow().raw(), methods.borrow().raw(), ctx.borrow().raw(), sref.borrow().raw(), mctx.borrow().raw(), msref.borrow().raw(), cctx.borrow().raw(), csref.borrow().raw(), bx(0)].map(|x| x as u64);
        let Some(run) = active_run(rt, methods.borrow().raw()) else {
            return owned(rt.fallback(&a));
        };
        let r = continue_run(rt, &a, run, |&e| vec![e], |m, ctx, e| m.dsimp(ctx, e))?;
        owned(step_out(rt, r, |rt, e| expr(&mut rt.host, e).into_raw()))
    }
}

lean_rt::prim! {
    /// `Leap.nativeSimpStep kind e`: the native run's `pre` (`kind` 0) or `post` step.
    fn native_simp_step[C: Core](rt: H<C>, kind: Ref, e: Obj, methods: Ref, ctx: Ref, sref: Ref, mctx: Ref, msref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        let a = [kind.raw(), e.borrow().raw(), methods.raw(), ctx.raw(), sref.raw(), mctx.raw(), msref.raw(), cctx.raw(), csref.raw(), bx(0)].map(|x| x as u64);
        let Some(run) = active_run(rt, methods.raw()) else {
            return owned(rt.fallback(&a));
        };
        let post = kind.unbox() != 0;
        let r = continue_run(rt, &a[1..], run, step_roots, |m, ctx, e| if post { m.simp_post(ctx, e) } else { m.simp_pre(ctx, e) })?;
        owned(step_out(rt, r, lean_step))
    }
}

lean_rt::prim! {
    /// `Leap.nativeDischarge e`: the native run's discharger.
    fn native_discharge[C: Core](rt: H<C>, e: Obj, methods: Ref, ctx: Ref, sref: Ref, mctx: Ref, msref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        let a = [e.borrow().raw(), methods.raw(), ctx.raw(), sref.raw(), mctx.raw(), msref.raw(), cctx.raw(), csref.raw(), bx(0)].map(|x| x as u64);
        let Some(run) = active_run(rt, methods.raw()) else {
            return owned(rt.fallback(&a));
        };
        let r = continue_run(rt, &a, run, |p: &Option<Expr>| p.iter().copied().collect(), |m, ctx, e| m.discharge_proof(ctx, e))?;
        owned(step_out(rt, r, |rt, p| opt(p.map(|p| expr(&mut rt.host, p).into_raw()))))
    }
}

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    trie::register(rt);
    rt.over_typed("Lean.Meta.Simp.mainCore", main_core::<C>());
    rt.over_typed("Lean.Meta.Simp.simpImpl", simp_impl::<C>());
    rt.over_typed("_private.Lean.Meta.Tactic.Simp.Main.0.Lean.Meta.Simp.dsimpImpl", dsimp_impl::<C>());
    rt.over_typed("Leap.nativeSimpStep", native_simp_step::<C>());
    rt.over_typed("Leap.nativeDischarge", native_discharge::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;

    type Simprocs = lean::MetaSimpSimprocs;

    /// A persistent map node of the names `k{key}` of `keys`.
    fn node(keys: &[usize]) -> Obj<PhmNode<lean::Name, Any>> {
        let names = keys.iter().map(|k| Obj::<lean::Name>::of_str(&format!("k{k}"))).collect::<Vec<_>>();
        Obj::collision(Obj::array_of(names.into_iter()), Obj::array_of(keys.iter().map(|&k| Obj::scalar(k + 10))))
    }

    /// A `Simprocs` whose names are `keys` and whose erased names are `erased`.
    fn erasing(keys: &[usize], erased: &[usize]) -> Obj<Simprocs> {
        let empty = || Obj::<DiscrTree<lean::MetaSimpSimprocEntry>>::collision(Obj::<Array<_>>::empty(), Obj::<Array<_>>::empty());
        Obj::<Simprocs>::new(empty(), empty(), node(keys), node(erased))
    }

    fn state(keys: &[usize]) -> Obj<Simprocs> { erasing(keys, &[]) }

    fn base(key: O, s: &Obj<Simprocs>) -> (O, env::State) { (key, env::State::retain(s.borrow().raw())) }

    #[test]
    fn shared_simp_state_takes_precedence_over_an_earlier_equal_map() {
        let (a, b, t) = (state(&[1]), state(&[1]), state(&[1]));
        let bases = [base(bx(0), &a), base(bx(1), &b)];
        assert_eq!(closest(&bases, b.borrow()), Some(1));
        assert_eq!(closest(&bases, t.borrow()), Some(0));
    }

    #[test]
    fn simp_base_may_lack_the_keys_the_set_erased() {
        // `erase` takes a name out of the set's names: the base it was erased from still qualifies.
        let (full, small) = (state(&[1, 2, 4, 6]), state(&[1]));
        let bases = [base(bx(0), &small), base(bx(1), &full)];
        let t = erasing(&[1, 4, 5, 6], &[2]);
        assert_eq!(closest(&bases, t.borrow()), Some(1));
        let kept = state(&[1, 4, 5, 6]);
        assert_eq!(closest(&bases, kept.borrow()), Some(0));
    }

    #[test]
    fn simp_base_minimizes_additions_and_rejects_removed_keys() {
        let (a, b, c, t) = (state(&[1]), state(&[1, 2]), state(&[9]), state(&[1, 2, 3]));
        let bases = [base(bx(0), &a), base(bx(1), &c), base(bx(2), &b)];
        assert_eq!(closest(&bases, t.borrow()), Some(2));
        assert_eq!(closest(&[base(bx(0), &c)], t.borrow()), None);
    }

    #[test]
    fn equal_simproc_tables_can_have_different_default_interpretations() {
        let default = state(&[1]);
        let alias = default.borrow().copy_ctor();
        let names = [Obj::<lean::Name>::of_str("simprocAttr"), Obj::<lean::Name>::of_str("custom_proc")];
        let bases = [base(names[0].borrow().raw(), &default), base(names[1].borrow().raw(), &alias)];
        assert!(default_simprocs(default.borrow(), &bases));
        assert!(!default_simprocs(alias.borrow(), &bases));
    }

    #[test]
    fn simproc_indexes_hold_every_entry_in_order_with_context_additions() {
        let make_proc = |i: u32| LeanSimproc {
            name: Name(i + 10), post: i % 2 == 0, dsimp: false, native: i % 7 == 0,
            keys: vec![Key::Const(Name(i % 5 + 100), 1), Key::Star],
            h: Rc::new(LeanFn { f: bx(0) }),
        };
        let s = SimprocsOf { default: true, erased: vec![Name(2), Name(12)], natives: vec![(Name(1), true), (Name(2), true)],
            procs: (0..40).map(make_proc).collect(), indexes: Default::default() };
        let compare = |a: &SimpCtx, b: &SimpCtx| {
            assert_eq!(a.lean_simprocs.iter().map(|sp| (sp.name, sp.native)).collect::<Vec<_>>(),
                b.lean_simprocs.iter().map(|sp| (sp.name, sp.native)).collect::<Vec<_>>());
            assert_eq!(serde_json::to_value(&a.lean_simproc_pre).unwrap(), serde_json::to_value(&b.lean_simproc_pre).unwrap());
            assert_eq!(serde_json::to_value(&a.lean_simproc_post).unwrap(), serde_json::to_value(&b.lean_simproc_post).unwrap());
        };
        for erased in [None, Some(Name(13)), None] {
            let mut actual = SimpCtx::new(Vec::new(), SimpCfg::default());
            let mut expected = SimpCtx::new(Vec::new(), SimpCfg::default());
            if let Some(n) = erased { actual.erased_simprocs.insert(n); }
            add_simprocs(&mut actual, &s);
            for sp in &s.procs { expected.add_lean_simproc(sp.clone()); }
            compare(&actual, &expected);
            assert!(actual.erased_simprocs.contains(&Name(12)));
            assert!(actual.listed_simprocs.contains(&Name(1)));
            assert!(!actual.listed_simprocs.contains(&Name(2)));
            actual.add_lean_simproc(make_proc(50));
            expected.add_lean_simproc(make_proc(50));
            // Appending a second set must keep its vector indices after those of the first set.
            add_simprocs(&mut actual, &s);
            for sp in &s.procs { expected.add_lean_simproc(sp.clone()); }
            compare(&actual, &expected);
        }
        assert!(s.indexes.get().is_some());
    }

    fn key(name: &str) -> Obj<lean::DiscrKey> {
        Obj::<lean::DiscrKey>::const_(Obj::of_str(name), Obj::small(0))
    }
    fn trie(values: &[usize], children: Vec<Obj<lean_rt::view::Prod<lean::DiscrKey, DiscrTrie<Nat>>>>) -> Obj<DiscrTrie<Nat>> {
        Obj::<DiscrTrie<Nat>>::new(Obj::array_of(values.iter().map(|&v| Obj::small(v))), Obj::array_of(children.into_iter()))
    }
    fn child(key: Obj<lean::DiscrKey>, trie: Obj<DiscrTrie<Nat>>) -> Obj<lean_rt::view::Prod<lean::DiscrKey, DiscrTrie<Nat>>> {
        Obj::pair(key, trie)
    }

    #[test]
    fn trie_diff_matches_structural_keys_and_keeps_the_first_match() {
        let old = trie(&[], vec![
            child(key("Example.a"), trie(&[10], vec![])),
            child(key("Example.b"), trie(&[20], vec![])),
            child(key("Example.a"), trie(&[30], vec![])),
        ]);
        let shared = trie(&[30], vec![]);
        let new = trie(&[], vec![
            child(key("Example.b"), trie(&[20, 21], vec![])),
            child(key("Example.a"), shared),
            child(key("Example.c"), trie(&[40], vec![])),
        ]);
        let mut added = Vec::new();
        trie_added(Some(old.borrow()), new.borrow(), &mut added);
        assert_eq!(added.iter().map(|v| v.small()).collect::<Vec<_>>(), [Some(21), Some(30), Some(40)]);
    }

}
