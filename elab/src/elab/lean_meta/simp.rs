//! Lean's `Simp.mainCore` on the native simp. The simp context Lean code hands it maps onto a native one: its
//! simp sets are the extensions' states with theorems added and erased, found by comparing persistent maps with
//! the sets' states (shared subtrees skipped by identity); the simprocs and the discharger of `Simp.mkMethods`
//! that the native simp does not implement are Lean functions it calls back. A context that does not map (other
//! methods, a configuration the native simp lacks) runs from IR, and the run log counts why.
use crate::elab::lean_meta::lend::Lend as _;
use super::handles::{expr, to_expr};
use super::syntax::native_name;
/// The persistent hash maps' entries, as the untyped words this module reads them by.
unsafe fn phm_all(n: O, out: &mut Vec<(O, O)>) {
    let mut entries = Vec::new();
    super::phm::phm_all::<Any, Any>(unsafe { Ref::from_raw(n).cast() }, &mut entries);
    out.extend(entries.into_iter().map(|(k, v)| (k.raw(), v.raw())));
}
unsafe fn phm_empty(n: O) -> bool {
    super::phm::phm_empty::<Any, Any>(unsafe { Ref::from_raw(n).cast() })
}
unsafe fn phm_diff(old: Option<O>, new: O, eq: &impl Fn(O, O) -> bool, out: &mut Vec<(O, O, Option<O>)>, removed: &mut bool) {
    let mut changes = Vec::new();
    super::phm::phm_diff::<Any, Any>(old.map(|o| unsafe { Ref::from_raw(o).cast() }), unsafe { Ref::from_raw(new).cast() }, &|a, b| eq(a.raw(), b.raw()), &mut changes, removed);
    out.extend(changes.into_iter().map(|(k, v, o)| (k.raw(), v.raw(), o.map(Ref::raw))));
}
unsafe fn phm_extension(old: O, new: O, eq: &impl Fn(O, O) -> bool, removable: &impl Fn(O) -> bool, limit: usize, changes: &mut usize) -> bool {
    super::phm::phm_extension::<Any, Any>(unsafe { Ref::from_raw(old).cast() }, unsafe { Ref::from_raw(new).cast() }, &|a, b| eq(a.raw(), b.raw()), &|k| removable(k.raw()), limit, changes)
}
use super::{MetaHost, boundary, env, owned, state};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::simp::{SRes, SimpCfg, SimpCtx, Step};
use crate::meta::discr::Key;
use crate::name::Name;
use lean_rt::interp::{R, Rt, trap};
use lean_rt::typed::Erased;
use lean_rt::name::{NameKey, name_eq};
use lean_rt::obj::*;
use rustc_hash::FxHashMap;
use std::rc::Rc;
use std::hash::{Hash, Hasher};

type H<C> = MetaHost<C>;

pub(super) mod trie;

pub(crate) type CongrView = Rc<FxHashMap<Name, Rc<[crate::info::CongrThm]>>>;

fn congr_view<C: Core>(rt: &mut Rt<H<C>>, state: env::State) -> R<CongrView> {
    use lean_rt::{view::{Array, List, Nat, Prod}, views::Name as LeanName};
    type CongrEntries = Array<Prod<LeanName, List<Any>>>;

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
            // `SimpCongrTheorem`: theorem name, function name, hypothesis positions and priority.
            let name = super::syntax::native_name_ref(&mut rt.host, unsafe { thm.field(0).cast() });
            let hyps: Ref<'_, Array<Nat>> = unsafe { thm.field(2).cast() };
            let prio = to_u32(unsafe { thm.field(3).cast() });
            crate::info::CongrThm { name, hyps: hyps.iter().map(to_u32).collect(), prio }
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
fn origin_eq(a: O, b: O) -> bool {
    unsafe {
        if tag(a) != tag(b) {
            return false;
        }
        if tag(a) == 0 {
            return name_eq(Ref::from_raw(ctor_get(a, 0)), Ref::from_raw(ctor_get(b, 0))) && *ctor_scalar(a, 1, 1) == *ctor_scalar(b, 1, 1);
        }
        name_eq(Ref::from_raw(ctor_get(a, 0)), Ref::from_raw(ctor_get(b, 0)))
    }
}

/// `DiscrTree.Key` equality.
fn key_eq(a: O, b: O) -> bool {
    unsafe {
        if is_scalar(a) || is_scalar(b) {
            return a == b;
        }
        if tag(a) != tag(b) {
            return false;
        }
        match tag(a) {
            2 => {
                let (la, lb) = (ctor_get(a, 0), ctor_get(b, 0));
                tag(la) == tag(lb) && lit_eq(ctor_get(la, 0), ctor_get(lb, 0))
            }
            3 | 4 => name_eq(Ref::from_raw(ctor_get(a, 0)), Ref::from_raw(ctor_get(b, 0))) && nat_eq(ctor_get(a, 1), ctor_get(b, 1)),
            _ => name_eq(Ref::from_raw(ctor_get(a, 0)), Ref::from_raw(ctor_get(b, 0))) && nat_eq(ctor_get(a, 1), ctor_get(b, 1)) && nat_eq(ctor_get(a, 2), ctor_get(b, 2)),
        }
    }
}

/// Borrowed discrimination-tree keys, with the same equality as the Lean-object comparison.
#[derive(Clone, Copy)]
struct TreeKey(O);

impl PartialEq for TreeKey {
    fn eq(&self, other: &Self) -> bool { key_eq(self.0, other.0) }
}
impl Eq for TreeKey {}
impl Hash for TreeKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        unsafe {
            let k = self.0;
            is_scalar(k).hash(state);
            if is_scalar(k) {
                k.hash(state);
                return;
            }
            tag(k).hash(state);
            match tag(k) {
                2 => {
                    let literal = ctor_get(k, 0);
                    tag(literal).hash(state);
                    let value = ctor_get(literal, 0);
                    let string = !is_scalar(value) && tag(value) == STRING;
                    string.hash(state);
                    if string { str_bytes(value).hash(state); } else { nat_value::<u64>(value).hash(state); }
                }
                3 | 4 => {
                    NameKey(ctor_get(k, 0)).hash(state);
                    nat_value::<u64>(ctor_get(k, 1)).hash(state);
                }
                _ => {
                    NameKey(ctor_get(k, 0)).hash(state);
                    nat_value::<u64>(ctor_get(k, 1)).hash(state);
                    nat_value::<u64>(ctor_get(k, 2)).hash(state);
                }
            }
        }
    }
}

/// A `Nat` object's value, when it fits the destination.
fn nat_value<T: TryFrom<u64>>(o: O) -> Option<T> {
    unsafe { Ref::from_raw(o).cast::<lean_rt::view::Nat>() }.to_machine()
}

fn nat_eq(a: O, b: O) -> bool {
    let (a, b) = unsafe { (Ref::from_raw(a).cast::<lean_rt::view::Nat>(), Ref::from_raw(b).cast()) };
    a.eq(b)
}

fn lit_eq(a: O, b: O) -> bool {
    unsafe {
        if !is_scalar(a) && tag(a) == STRING {
            return !is_scalar(b) && tag(b) == STRING && str_bytes(a) == str_bytes(b);
        }
    }
    nat_eq(a, b)
}

/// The values a `DiscrTree` trie node `new` has that `old` lacks (by identity), children matched by key.
unsafe fn trie_added(old: Option<O>, new: O, out: &mut Vec<O>) {
    unsafe {
        if old == Some(new) {
            return;
        }
        let vs = ctor_get(new, 0);
        let ovs = old.map(|o| ctor_get(o, 0));
        if ovs != Some(vs) {
            for i in 0..array_size(vs) {
                let v = array_get(vs, i);
                if !ovs.is_some_and(|ovs| (0..array_size(ovs)).any(|j| array_get(ovs, j) == v)) {
                    out.push(v);
                }
            }
        }
        let cs = ctor_get(new, 1);
        if array_size(cs) == 0 { return; }
        let mut old_children = FxHashMap::default();
        if let Some(old) = old {
            let ocs = ctor_get(old, 1);
            for i in 0..array_size(ocs) {
                let child = array_get(ocs, i);
                old_children.entry(TreeKey(ctor_get(child, 0))).or_insert(ctor_get(child, 1));
            }
        }
        for i in 0..array_size(cs) {
            let c = array_get(cs, i);
            let (k, t) = (ctor_get(c, 0), ctor_get(c, 1));
            trie_added(old_children.get(&TreeKey(k)).copied(), t, out);
        }
    }
}

/// The values a `DiscrTree` (its root map) has that `old` lacks.
unsafe fn discr_added(old: Option<O>, new: O, out: &mut Vec<O>) {
    unsafe {
        let mut ch = Vec::new();
        let mut removed = false;
        phm_diff(old, new, &key_eq, &mut ch, &mut removed);
        for (_, t, ot) in ch {
            trie_added(ot, t, out);
        }
    }
}

/// The keys of a `Std.TreeSet` (`Impl.inner size k v l r`, or `leaf`, a scalar).
unsafe fn tree_keys(t: O, out: &mut Vec<O>) {
    unsafe {
        if is_scalar(t) {
            return;
        }
        tree_keys(ctor_get(t, 3), out);
        out.push(ctor_get(t, 1));
        tree_keys(ctor_get(t, 4), out);
    }
}

/// The entries of a `Std.HashMap` (`size`, `buckets` of `AssocList`s).
unsafe fn hashmap_entries(m: O) -> Vec<(O, O)> {
    let mut v = Vec::new();
    unsafe {
        let bs = ctor_get(m, 1);
        for i in 0..array_size(bs) {
            let mut l = array_get(bs, i);
            while !is_scalar(l) {
                v.push((ctor_get(l, 0), ctor_get(l, 1)));
                l = ctor_get(l, 2);
            }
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
    let mut v = Vec::new();
    for (n, ext) in unsafe { hashmap_entries(m.0) } {
        if let Some(s) = scoped_state(rt, ext, env)? {
            v.push((n, s));
        }
    }
    Ok(v)
}

/// The base whose persistent map at field `set` needs the fewest changes to reach `t`. A candidate must retain every
/// key but those `t` erased (its set at field `erased`: `SimpTheorems.erase` and `Simprocs.erase` take an erased name
/// out of the names they keep), and ties follow the registry order, unless the state itself matches.
fn closest(bases: &[(O, env::State)], t: O, set: usize, erased: usize, eq: &impl Fn(O, O) -> bool) -> Option<usize> {
    if let Some(i) = bases.iter().position(|(_, b)| b.0 == t) {
        return Some(i);
    }
    let mut gone = Vec::new();
    unsafe { phm_all(ctor_get(t, erased), &mut gone) };
    let removable = |k: O| gone.iter().any(|&(g, _)| eq(g, k));
    let mut best = None;
    let mut limit = usize::MAX;
    let target = unsafe { ctor_get(t, set) };
    for (i, (_, base)) in bases.iter().enumerate() {
        let map = unsafe { ctor_get(base.0, set) };
        let mut changes = 0;
        if !unsafe { phm_extension(map, target, eq, &removable, limit, &mut changes) } { continue; }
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

/// Lean `Simp.Origin`s by key (references held).
struct HeldOrigins(Vec<(Name, O)>);

impl Drop for HeldOrigins {
    fn drop(&mut self) {
        for &(_, o) in &self.0 {
            dec(o);
        }
    }
}

fn unmapped<T>(why: &str) -> Result<T, String> {
    Err(why.to_string())
}

/// User options elaborated by Lean's `elabSimpConfig`, retained for simproc callbacks.
#[derive(Clone)]
pub struct LeanSimpOptions(env::State);

// Lean's Config has three object fields and one scalar byte per remaining field.
macro_rules! simp_config_scalars {
    ($apply:ident, $cfg:ident, $raw:ident) => {
        $apply!($cfg, $raw,
            0 contextual, 1 memoize, 2 single_pass, 3 zeta, 4 beta, 5 eta,
            7 iota, 8 proj, 9 decide, 10 arith, 11 auto_unfold, 12 dsimp,
            13 fail_if_unchanged, 14 ground, 15 unfold_partial_app, 16 zeta_delta,
            17 index, 18 implicit_def_eq_proofs, 19 zeta_unused, 20 catch_runtime,
            21 zeta_have, 22 let_to_have, 23 congr_consts, 24 bit_vec_of_nat,
            25 warn_exponents, 26 suggestions, 27 locals, 28 instances);
    };
}

fn read_config(raw: O) -> SimpCfg {
    let nat = |i| nat_value(unsafe { ctor_get(raw, i) }).unwrap_or(u32::MAX);
    let mut cfg = SimpCfg {
        max_steps: nat(0),
        max_discharge_depth: nat(1),
        eta_struct: unsafe { *ctor_scalar(raw, 3, 6) },
        max_suggestions: unsafe {
            let value = ctor_get(raw, 2);
            (!is_scalar(value)).then(|| {
                nat_value(ctor_get(value, 0)).unwrap_or(u32::MAX)
            })
        },
        ..Default::default()
    };
    macro_rules! read {
        ($cfg:ident, $raw:ident, $($at:literal $field:ident),*) => {
            $( $cfg.$field = unsafe { *ctor_scalar($raw, 3, $at) != 0 }; )*
        };
    }
    simp_config_scalars!(read, cfg, raw);
    cfg
}

fn lean_config(cfg: &SimpCfg) -> O {
    let raw = unsafe {
        let o = alloc_ctor(0, 3, 29);
        ctor_set(o, 0, bx(cfg.max_steps as usize));
        ctor_set(o, 1, bx(cfg.max_discharge_depth as usize));
        ctor_set(o, 2, opt(cfg.max_suggestions.map(|n| bx(n as usize))));
        *ctor_scalar(o, 3, 6) = cfg.eta_struct;
        o
    };
    macro_rules! write {
        ($cfg:ident, $raw:ident, $($at:literal $field:ident),*) => {
            $( unsafe { *ctor_scalar($raw, 3, $at) = u8::from($cfg.$field) }; )*
        };
    }
    simp_config_scalars!(write, cfg, raw);
    raw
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
                let goals = env::State(super::lean_goals(&mut rt.host, goals));
                rt.call_borrowing(f, &[spec.raw() as u64, stx.0 as u64, goals.0 as u64, kind, recover, bx(0) as u64]).map(|o| unsafe { Obj::from_raw(o as O) })
            });
            drop(meta);
            self.m.set_lctx(lctx);
            let value = result?;
            cfg = read_config(unsafe { ctor_get(value.0, 0) });
            user = Some(LeanSimpOptions(env::State::retain(unsafe { ctor_get(value.0, 1) })));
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
fn closure_of<C: Core>(rt: &Rt<H<C>>, c: O, fixed: usize) -> Option<String> {
    unsafe {
        if is_scalar(c) || tag(c) != CLOSURE || closure_fixed(c) != fixed {
            return None;
        }
        Some(rt.name_of(closure_fun(c) as u32))
    }
}

/// Lean's `DiscrTree.Key` as the native one.
fn native_key<C: Core>(rt: &mut Rt<H<C>>, k: O) -> Result<Key, String> {
    unsafe {
        if is_scalar(k) {
            return Ok(match unbx(k) {
                0 => Key::Star,
                1 => Key::Other,
                _ => Key::Arrow,
            });
        }
        let n = |o: O| nat_value(o).ok_or("key arity".to_string());
        Ok(match tag(k) {
            2 => {
                let l = ctor_get(k, 0);
                if tag(l) == 1 {
                    Key::string(&mut rt.elab().m.st().names, str_ref(ctor_get(l, 0)))
                } else {
                    match nat_value(ctor_get(l, 0)) {
                        Some(v) => Key::Lit(v),
                        None => return unmapped("a key literal beyond u64"),
                    }
                }
            }
            3 => return unmapped("a key of a free variable"),
            4 => Key::Const(native_name(&mut rt.host, ctor_get(k, 0)), n(ctor_get(k, 1))?),
            _ => Key::Proj(native_name(&mut rt.host, ctor_get(k, 0)), n(ctor_get(k, 1))?, n(ctor_get(k, 2))?),
        })
    }
}

/// The simprocs a native simp runs itself instead of calling Lean's back: `reduceIte` and `reduceDIte` (which
/// simplify the condition with Lean's simp, the native ones natively) and `reduceCtorEq`.
fn native_simproc(name: &str) -> bool {
    matches!(name, "reduceIte" | "reduceDIte" | "reduceCtorEq")
}

fn map<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], senv: &Rc<SimpEnv>, cfg: SimpCfg) -> Result<Mapped, String> {
    let (lctx_ctx, methods) = (a[1] as O, a[3] as O);
    let env = unsafe { ctor_get(*cell_val(a[7] as O), 0) };
    let tr = |t: lean_rt::interp::Trap| format!("meta layer: {}", t.0);
    // `Simp.mkMethods`: the default procedures over one simprocs array, and a discharger.
    let pre = closure_of(rt, unsafe { ctor_get(methods, 0) }, 1);
    let post = closure_of(rt, unsafe { ctor_get(methods, 1) }, 1);
    let dpre = closure_of(rt, unsafe { ctor_get(methods, 2) }, 1);
    let dpost = closure_of(rt, unsafe { ctor_get(methods, 3) }, 1);
    let defaults = ["Lean.Meta.Simp.preDefault._boxed", "Lean.Meta.Simp.postDefault._boxed", "Lean.Meta.Simp.dpreDefault._boxed", "Lean.Meta.Simp.dpostDefault._boxed"];
    if [pre, post, dpre, dpost].iter().zip(defaults).any(|(c, d)| c.as_deref() != Some(d)) {
        return unmapped("methods other than mkMethods'");
    }
    let simprocs = unsafe { *closure_args(ctor_get(methods, 0)) };
    if (1..4).any(|i| unsafe { *closure_args(ctor_get(methods, i)) } != simprocs) {
        return unmapped("methods over different simprocs");
    }
    let mut ctx = SimpCtx::new(Vec::new(), cfg);
    // The native simprocs run only as the simprocs array has them: all with the default set, else the ones listed.
    ctx.simprocs = false;
    ctx.discharge_depth = unsafe { *(ctor_scalar(lctx_ctx, 10, 4) as *const u32) };
    // Simp sets: the base set, theorems added (to the first set only, as the native simp has them) and erased,
    // declarations to unfold.
    let thms = unsafe { ctor_get(lctx_ctx, 6) };
    let simp_bases = bases(rt, "Lean.Meta.simpExtensionMapRef", env).map_err(tr)?;
    let (mut entries, mut erased_ids) = (Vec::new(), Vec::new());
    let mut decls = rustc_hash::FxHashSet::default();
    let mut term_origins = HeldOrigins(Vec::new());
    for i in 0..unsafe { array_size(thms) } {
        let t = unsafe { array_get(thms, i) };
        // `SimpTheorems`: `lemmaNames` and `erased`.
        let base = closest(&simp_bases, t, 2, 4, &origin_eq);
        let b = base.map(|j| simp_bases[j].1.0);
        if let Some(j) = base {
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
            } else if !unsafe { phm_empty(ctor_get(simp_bases[j].1.0, 2)) && phm_empty(ctor_get(simp_bases[j].1.0, 3)) } {
                return Err(format!("simp set {} with no native index", rt.elab().m.st_ref().names.display(n)));
            }
        }
        let mut added = Vec::new();
        unsafe {
            discr_added(b.map(|b| ctor_get(b, 0)), ctor_get(t, 0), &mut added);
            discr_added(b.map(|b| ctor_get(b, 1)), ctor_get(t, 1), &mut added);
        }
        if !added.is_empty() && i > 0 {
            return unmapped("theorems added to a later simp set");
        }
        for th in added {
            let (prio, post, origin, lps, proof) = unsafe { (ctor_get(th, 3), *ctor_scalar(th, 5, 0) != 0, ctor_get(th, 4), ctor_get(th, 1), ctor_get(th, 2)) };
            let Some(prio) = nat_value(prio) else {
                return unmapped("a theorem priority beyond u32");
            };
            if unsafe { tag(origin) } == 0 {
                let n = native_name(&mut rt.host, unsafe { ctor_get(origin, 0) });
                let inv = unsafe { *ctor_scalar(origin, 1, 1) != 0 };
                let exact_const = unsafe { tag(proof) } == EXPR_CONST
                    && native_name(&mut rt.host, unsafe { ctor_get(proof, 0) }) == n;
                if exact_const {
                    if decls.insert((n, inv, post)) {
                        entries.push(MappedThm::Decl((n, inv, post, prio)));
                    }
                } else if unsafe { tag(proof) } == EXPR_CONST {
                    let aux = native_name(&mut rt.host, unsafe { ctor_get(proof, 0) });
                    let ks = unsafe { ctor_get(th, 0) };
                    let mut keys = Vec::new();
                    for j in 0..unsafe { array_size(ks) } {
                        keys.push(native_key(rt, unsafe { array_get(ks, j) })?);
                    }
                    let (perm, rfl) = unsafe { (*ctor_scalar(th, 5, 1) != 0, *ctor_scalar(th, 5, 2) != 0) };
                    let origin = crate::elab::simp_stats::Origin::Decl { name: n, post, inv };
                    let proof = crate::elab::simp::LocalProof::Const(aux);
                    entries.push(MappedThm::Aux(crate::elab::simp::LocalThm { proof, post, perm, rfl, backward_rfl: false, origin, keys, prio }));
                } else {
                    let ks = unsafe { ctor_get(th, 0) };
                    let mut keys = Vec::new();
                    for j in 0..unsafe { array_size(ks) } {
                        keys.push(native_key(rt, unsafe { array_get(ks, j) })?);
                    }
                    let levels = (0..unsafe { array_size(lps) })
                        .map(|j| native_name(&mut rt.host, unsafe { array_get(lps, j) })).collect();
                    let (perm, rfl, backward_rfl) = unsafe {
                        (*ctor_scalar(th, 5, 1) != 0, *ctor_scalar(th, 5, 2) != 0, *ctor_scalar(th, 5, 3) != 0)
                    };
                    entries.push(MappedThm::Stored { proof: env::State::retain(proof), levels, post, perm, rfl,
                        backward_rfl, name: n, inv, keys, prio });
                }
            } else {
                if unsafe { array_size(lps) } > 0 {
                    return unmapped("a theorem term with universe parameters");
                }
                let key = native_name(&mut rt.host, unsafe { ctor_get(origin, 0) });
                entries.push(MappedThm::Term { proof: env::State::retain(proof), post, key, prio });
                if !term_origins.0.iter().any(|&(k, _)| k == key) {
                    inc(origin);
                    term_origins.0.push((key, origin));
                }
            }
        }
        let mut erased = Vec::new();
        let mut removed = false;
        unsafe { phm_diff(b.map(|b| ctor_get(b, 4)), ctor_get(t, 4), &origin_eq, &mut erased, &mut removed) };
        for (o, _, _) in erased {
            // `Origin.key`: a declaration with its direction, a hypothesis or term by its name.
            let n = native_name(&mut rt.host, unsafe { ctor_get(o, 0) });
            if unsafe { tag(o) } == 0 {
                erased_ids.push(crate::elab::simp_stats::OriginId::Decl(n, unsafe { *ctor_scalar(o, 1, 1) != 0 }));
                // `SimpTheorems.eraseCore` takes an erased declaration out of `toUnfold` too.
                ctx.unfold.remove(&n);
            } else {
                erased_ids.push(crate::elab::simp_stats::OriginId::Key(n));
            }
        }
        let mut unfold = Vec::new();
        let mut removed = false;
        unsafe { phm_diff(b.map(|b| ctor_get(b, 3)), ctor_get(t, 3), &|x, y| name_eq(Ref::from_raw(x), Ref::from_raw(y)), &mut unfold, &mut removed) };
        // `addLetDeclToUnfold` puts a `let` variable's name among the declarations (`isLetDeclToUnfold`).
        for (n, _, _) in unfold {
            match rt.host.hs.fvar_of.get(&NameKey(n)) {
                Some(&id) => {
                    ctx.add_unfold_fvar(id, rt.elab().m.st_ref().fvar_root(id));
                }
                None => {
                    let n = native_name(&mut rt.host, n);
                    ctx.unfold.insert(n);
                }
            }
        }
    }
    // The caller's `zetaDeltaSet` and the let variables unfolded when it prepared the context.
    let mut zd = Vec::new();
    unsafe { tree_keys(ctor_get(lctx_ctx, 2), &mut zd) };
    for x in zd {
        match rt.host.hs.fvar_of.get(&NameKey(x)) {
            Some(&id) => {
                ctx.add_unfold_fvar(id, rt.elab().m.st_ref().fvar_root(id));
                ctx.index_zeta_set.insert(id);
                ctx.zeta_delta_args.push(id);
            }
            None => return unmapped("an unknown zetaDelta variable"),
        }
    }
    let mut used = Vec::new();
    unsafe { tree_keys(ctor_get(lctx_ctx, 3), &mut used) };
    ctx.init_used_zeta_delta.extend(used.into_iter().filter_map(|x| rt.host.hs.fvar_of.get(&NameKey(x)).copied()));
    ctx.congr_view = Some(congr_view(rt, env::State::retain(unsafe { ctor_get(lctx_ctx, 7) })).map_err(tr)?);
    // Simprocs: the default set turns the native ones on; the Lean ones the native simp does not run are called
    // back.
    take_simprocs(rt, &mut ctx, simprocs, env)?;
    ctx.lean_env = Some(LeanEnv(senv.clone()));
    ctx.lean_well_behaved_discharge = unsafe { *ctor_scalar(methods, 5, 0) != 0 };
    let disch = unsafe { ctor_get(methods, 4) };
    if closure_of(rt, disch, 0).as_deref() != Some("Lean.Meta.Simp.dischargeDefault?._boxed") {
        inc(disch);
        ctx.lean_disch = Some(LeanDisch(Rc::new(LeanFn { f: disch })));
    }
    Ok(Mapped { ctx, added: entries, erased: erased_ids, term_origins })
}

/// The Lean simprocs of `simprocs` (a `SimprocsArray`, borrowed) that the native simp does not implement, into `ctx`,
/// called back in the run's context (`SimpCtx::lean_env`): their erasures too, and the native ones on when the array
/// has the default set.
fn take_simprocs<C: Core>(rt: &mut Rt<H<C>>, ctx: &mut SimpCtx, simprocs: O, env: O) -> Result<(), String> {
    let tr = |t: lean_rt::interp::Trap| format!("meta layer: {}", t.0);
    let sp_bases = bases(rt, "Lean.Meta.Simp.simprocExtensionMapRef", env).map_err(tr)?;
    for i in 0..unsafe { array_size(simprocs) } {
        let sp = unsafe { array_get(simprocs, i) };
        let s = cached_simprocs_of(rt, sp, &sp_bases)?;
        add_simprocs(ctx, &s);
    }
    Ok(())
}

/// `simprocs_of` of `sp` (borrowed), cached per its trees and its default-set interpretation under `sp_bases`.
fn cached_simprocs_of<C: Core>(rt: &mut Rt<H<C>>, sp: O, sp_bases: &[(O, env::State)]) -> Result<Rc<SimprocsOf>, String> {
    // A reference-counted state, held by the cache, keeps its address while the entry lives; a persistent one can be
    // reclaimed with its environment, so it is converted on each call.
    let cached = unsafe { ref_count(sp) != 0 };
    // Equal wrappers share their immutable trees. The source reference keeps those trees alive; the default-set
    // interpretation is recomputed under the current environment's registry.
    let default = default_simprocs(sp, sp_bases);
    let key = (std::array::from_fn(|i| unsafe { ctor_get(sp, i) as usize }), default);
    if cached && let Some((_, s)) = rt.host.simprocs_cache.get(&key) {
        return Ok(s.clone());
    }
    let s = Rc::new(simprocs_of(rt, sp, default)?);
    if cached {
        inc(sp);
        if rt.host.simprocs_cache.len() >= 256 {
            clear_simprocs_cache(rt);
        }
        rt.host.simprocs_cache.insert(key, (sp, s.clone()));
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
fn default_simprocs(sp: O, sp_bases: &[(O, env::State)]) -> bool {
    let default_n = lean_rt::images::mk_name("simprocAttr");
    // `Simprocs`: `simprocNames` and `erased`.
    let base = closest(sp_bases, sp, 2, 3, &|x, y| unsafe { name_eq(Ref::from_raw(x), Ref::from_raw(y)) });
    let default = base.is_some_and(|j| unsafe { name_eq(Ref::from_raw(sp_bases[j].0), Ref::from_raw(default_n)) });
    dec(default_n);
    default
}

/// The `Simprocs` `sp` (borrowed) for a native run.
fn simprocs_of<C: Core>(rt: &mut Rt<H<C>>, sp: O, default: bool) -> Result<SimprocsOf, String> {
    let mut erased = Vec::new();
    unsafe { phm_all(ctor_get(sp, 3), &mut erased) };
    let erased: Vec<Name> = erased.into_iter().map(|(n, _)| native_name(&mut rt.host, n)).collect();
    let mut entries = Vec::new();
    unsafe {
        trie_entries(ctor_get(sp, 0), &mut entries);
        trie_entries(ctor_get(sp, 1), &mut entries);
    }
    let (mut natives, mut procs) = (Vec::new(), Vec::new());
    for e in entries {
        let (ole, proc_) = unsafe { (ctor_get(e, 0), ctor_get(e, 1)) };
        let name = native_name(&mut rt.host, unsafe { ctor_get(ole, 0) });
        let display = rt.elab().m.st_ref().names.display(name);
        let post = unsafe { *ctor_scalar(ole, 2, 0) != 0 };
        let native = native_simproc(&display);
        if native {
            natives.push((name, post));
        }
        let ks = unsafe { ctor_get(ole, 1) };
        let mut keys = Vec::new();
        for j in 0..unsafe { array_size(ks) } {
            keys.push(native_key(rt, unsafe { array_get(ks, j) })?);
        }
        let (dsimp, f) = unsafe { (tag(proc_) == 1, ctor_get(proc_, 0)) };
        inc(f);
        let h = Rc::new(LeanFn { f });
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
unsafe fn trie_entries(root: O, out: &mut Vec<O>) {
    unsafe {
        let mut ts = Vec::new();
        phm_all(root, &mut ts);
        let mut stack: Vec<O> = ts.into_iter().map(|(_, t)| t).collect();
        while let Some(t) = stack.pop() {
            let vs = ctor_get(t, 0);
            for i in 0..array_size(vs) {
                out.push(array_get(vs, i));
            }
            let cs = ctor_get(t, 1);
            for i in 0..array_size(cs) {
                stack.push(ctor_get(array_get(cs, i), 1));
            }
        }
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
    let context = a[1] as O;
    if unsafe { *ctor_scalar(context, 10, 8) } != 0 {
        return main_ir(rt, a, "inDSimp".into());
    }
    let max_discharge = unsafe { *(ctor_scalar(context, 10, 0) as *const u32) };
    let cfg = SimpCfg { max_discharge_depth: max_discharge, ..read_config(unsafe { ctor_get(context, 0) }) };
    // The context shared by the callbacks: `Simp.State` for them is a fresh reference to `s`.
    let sref = unsafe {
        inc(a[2] as O);
        alloc_cell(REF, a[2] as O, bx(0))
    };
    // The callbacks run as `SimpM.run`'s `withSimpContext` runs them: at reducible transparency.
    let meta_ctx = unsafe {
        let cfg = ctor_get(a[4] as O, 0);
        inc(cfg);
        let f = rt.host.fns.config_set_transparency;
        let cfg2 = rt.call(f, &[2, cfg as u64])? as O;
        let m = copy_ctor(a[4] as O);
        dec(ctor_get(m, 0));
        ctor_set(m, 0, cfg2);
        m
    };
    let objs = [a[3] as O, a[1] as O, sref, meta_ctx, a[5] as O, a[6] as O, a[7] as O];
    for &o in &objs[..2] {
        inc(o);
    }
    for &o in &objs[4..] {
        inc(o);
    }
    let old = boundary::enter(rt, a[4] as O, a[5] as O, a[6] as O, a[7] as O)?;
    let senv = Rc::new(SimpEnv { objs });
    let t0 = crate::instr::count();
    let mapped = map(rt, a, &senv, cfg);
    rt.host.simp_counts.mapping += crate::instr::count() - t0;
    let mut m = match mapped {
        Ok(m) => m,
        Err(why) => {
            drop(senv);
            boundary::exit_config(rt, a[5] as O, old)?;
            return main_ir(rt, a, why);
        }
    };
    let run = senv.id();
    state::run_entered(rt, run);
    let t = crate::instr::count();
    m.ctx.steps = nat_value(unsafe { ctor_get(a[2] as O, 4) })
        .unwrap_or(u32::MAX);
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
            return boundary::abort(rt, a[5] as O, old, err);
        }
    };
    let roots: Vec<Expr> = match &r {
        Ok(res) => std::iter::once(res.expr).chain(res.proof).collect(),
        Err(_) => Vec::new(),
    };
    boundary::leave_from(rt, a[5] as O, old, &roots, v0)?;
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
fn lean_origin<C: Core>(rt: &mut Rt<H<C>>, term_origins: &[(Name, O)], o: &crate::elab::simp_stats::Origin) -> O {
    use crate::elab::simp_stats::Origin;
    unsafe {
        match *o {
            Origin::Decl { name, post, inv } => {
                let n = super::syntax::lean_name(&mut rt.host, name);
                inc(n);
                let c = alloc_ctor(0, 1, 2);
                ctor_set(c, 0, n);
                *ctor_scalar(c, 1, 0) = post as u8;
                *ctor_scalar(c, 1, 1) = inv as u8;
                c
            }
            Origin::Fvar(x) => {
                let n = super::handles::fvar_name(&mut rt.host, x).into_raw();
                let c = alloc_ctor(1, 1, 0);
                ctor_set(c, 0, n);
                c
            }
            Origin::Other(k) | Origin::Stx { id: k, .. } => match term_origins.iter().find(|&&(t, _)| t == k) {
                Some(&(_, lo)) => {
                    inc(lo);
                    lo
                }
                None => {
                    let n = super::syntax::lean_name(&mut rt.host, k);
                    inc(n);
                    if let Origin::Stx { ref stx, .. } = *o {
                        super::syntax::mk(2, &[n, super::syntax::to_lean(&mut rt.host, stx)])
                    } else {
                        super::syntax::mk(3, &[n])
                    }
                }
            },
        }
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
        let origins: Vec<O> = origins.iter().map(|o| lean_origin(rt, &[], o)).collect();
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
        let keys: Vec<O> = keys.iter().map(|&k| lean_discr_key(rt, k)).collect();
        let proof = expr(&mut rt.host, *proof).into_raw();
        let keys = lean_rt::prims::array::mk_array(&keys);
        super::syntax::mk(0, &[origin, super::syntax::mk(0, &[keys, proof])])
    }).collect();
    lean_rt::prims::array::mk_array(&entries)
}

fn lean_discr_key<C: Core>(rt: &mut Rt<H<C>>, key: Key) -> O {
    use super::syntax::{lean_name, mk};
    use lean_rt::prims::num::{mk_nat, mk_nat_u64};
    let name = |rt: &mut Rt<H<C>>, n| {
        let o = lean_name(&mut rt.host, n);
        inc(o);
        o
    };
    match key {
        Key::Star => bx(0),
        Key::Other => bx(1),
        Key::Arrow => bx(5),
        Key::Const(n, a) => mk(4, &[name(rt, n), bx(a as usize)]),
        Key::FVar(x, a) => mk(3, &[super::handles::fvar_name(&mut rt.host, x).into_raw(), bx(a as usize)]),
        Key::Proj(n, i, a) => mk(6, &[name(rt, n), bx(i as usize), bx(a as usize)]),
        Key::Str(n) => {
            let text = rt.elab().m.st_ref().names.last_str(n).expect("a string key");
            mk(2, &[mk(1, &[mk_string(text)])])
        }
        Key::Lit(n) => mk(2, &[mk(0, &[mk_nat_u64(n)])]),
        Key::BigLit(id) => {
            let (n, _) = rt.elab().m.info().big_lits.iter().find(|&(_, &v)| id == v).expect("a big literal key");
            mk(2, &[mk(0, &[mk_nat(n.clone().into())])])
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
    let used: Vec<O> = st.used.to_array().iter().map(|o| lean_origin(rt, &m.term_origins.0, o)).collect();
    let counts = |rt: &mut Rt<H<C>>, c: &im::HashMap<crate::elab::simp_stats::OriginId, (crate::elab::simp_stats::Origin, u32)>| {
        let v: Vec<O> = c.values().map(|(o, n)| pair_nat(lean_origin(rt, &m.term_origins.0, o), *n)).collect();
        mk_array(&v)
    };
    let used_counts = counts(rt, &st.diag.used);
    let tried_counts = counts(rt, &st.diag.tried);
    let congr: Vec<O> = st.diag.congr.iter().map(|(&n, &k)| {
        let ln = super::syntax::lean_name(&mut rt.host, n);
        inc(ln);
        pair_nat(ln, k)
    }).collect();
    [mk_array(&used), used_counts, tried_counts, mk_array(&congr), bad_key_entries(rt, &st.diag, |rt, o| lean_origin(rt, &m.term_origins.0, o)), bx(m.ctx.steps as usize)]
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

/// Set the metavariable context of the `Meta.State` in reference `ms_ref` to `m` (consumed).
fn set_mctx(ms_ref: O, m: O) {
    unsafe {
        let st = *cell_val(ms_ref);
        let st2 = if is_exclusive(st) { st } else { copy_ctor(st) };
        if st2 != st {
            dec(st);
        }
        dec(ctor_get(st2, 0));
        ctor_set(st2, 0, m);
        *cell_val(ms_ref) = st2;
    }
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
        let config = env::State(lean_config(&ctx.cfg));
        let user = match &ctx.user_config {
            Some(options) => options.0.clone(),
            None => env::State(rt.call(rt.host.fns.options_empty, &[])? as O),
        };
        let some = |o: O| unsafe {
            inc(o);
            let c = alloc_ctor(1, 1, 0);
            ctor_set(c, 0, o);
            c
        };
        let cached = env::State(ctx.lean_thms.as_ref().filter(|t| same_sets(t)).map_or(bx(0), |t| some(t.thms.0)));
        let full = env::State(current.as_ref().map_or(bx(0), |t| some(t.0)));
        let initial_messages = super::messages::current_logs(rt)?;
        let entry = rt.host.fns.simp_callback_env;
        let args = [config.argument(rt, entry, 0), user.argument(rt, entry, 1), full.argument(rt, entry, 2), cached.argument(rt, entry, 3),
            mk.argument(rt, entry, 4), spec.argument(rt, entry, 5), bx(0) as u64];
        let ex = env::call_io(rt, entry, &args, "simp's callback environment")?;
        drop(spec);
        // `Except String (MethodsRef × Context × … × IO.Ref Core.State × SimpTheoremsArray × SimpTheoremsArray)`.
        if unsafe { tag(ex) } == 0 {
            let msg = unsafe { str_ref(ctor_get(ex, 0)) }.to_string();
            dec(ex);
            return Ok(Err(crate::meta::Ex::error(msg)));
        }
        let mut objs = [bx(0); 7];
        let mut t = unsafe { ctor_get(ex, 0) };
        for o in objs.iter_mut() {
            let x = unsafe { ctor_get(t, 0) };
            inc(x);
            *o = x;
            t = unsafe { ctor_get(t, 1) };
        }
        if is_scalar(full.0) {
            let (thms, base) = unsafe { (ctor_get(t, 0), ctor_get(t, 1)) };
            ctx.lean_thms = Some(LeanThms {
                sets: ctx.sets.clone(), base: ctx.base, thms: env::State::retain(base), version: ctx.overlay_version, full: env::State::retain(thms),
            });
        }
        dec(ex);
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
    use super::syntax::lean_name;
    use lean_rt::prims::array::mk_array;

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
        let os: Vec<O> = ns.iter().map(|&n| lean_name(&mut rt.host, n)).collect();
        mk_array(&os)
    };
    let thms: Vec<O> = thms.into_iter().map(|(t, proof, params, backward)| unsafe {
        let keys: Vec<O> = t.keys.iter().map(|&k| lean_discr_key(rt, k)).collect();
        let thm = alloc_ctor(0, 5, 4);
        ctor_set(thm, 0, mk_array(&keys));
        ctor_set(thm, 1, names(rt, &params));
        ctor_set(thm, 2, expr(&mut rt.host, proof).into_raw());
        ctor_set(thm, 3, bx(t.prio as usize));
        ctor_set(thm, 4, lean_origin(rt, &[], &t.origin));
        for (i, flag) in [t.post, t.perm, t.rfl, backward].into_iter().enumerate() {
            *ctor_scalar(thm, 5, i) = flag as u8;
        }
        thm
    }).collect();
    let mut unfold: Vec<O> = ctx.unfold.iter().map(|&n| lean_name(&mut rt.host, n)).collect();
    unfold.extend(ctx.unfold_fvars.iter().map(|&x| super::handles::fvar_name(&mut rt.host, x).into_raw()));
    let erased: Vec<O> = ctx.erased.iter().map(|&id| {
        let origin = match id {
            OriginId::Decl(name, inv) => Origin::Decl { name, post: true, inv },
            OriginId::Fvar(x) => Origin::Fvar(x),
            OriginId::Key(n) => Origin::Other(n),
        };
        lean_origin(rt, &[], &origin)
    }).collect();
    let has_base = ctx.base.is_some_and(|base| ctx.sets.first() == Some(&base));
    Ok([names(rt, &ctx.sets), bx(has_base as usize), mk_array(&thms), mk_array(&unfold), mk_array(&erased)]
        .map(|o| unsafe { Obj::from_raw(o) }))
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
    super::postponed::write_state(rt, unsafe { Ref::from_raw(ms_ref).cast() }, &postponed,
        unsafe { Ref::from_raw(core_ctx).cast() }, unsafe { Ref::from_raw(meta_ctx).cast() })?;
    let (mctx, checkpoint) = state::run_callback_context(rt, e.id(), &roots)?;
    set_mctx(ms_ref, mctx);
    let c = rt.elab().m.lctx();
    let result = (|| -> R<_> {
        let lctx = state::lean_lctx(rt, c)?;
        let insts = state::lean_insts(rt, c)?;
        let meta_ctx2 = unsafe {
            let m = copy_ctor(meta_ctx);
            dec(ctor_get(m, 2));
            dec(ctor_get(m, 3));
            ctor_set(m, 2, lctx.into_raw());
            ctor_set(m, 3, insts.into_raw());
            m
        };
        let sctx2 = unsafe {
            let s = copy_ctor(sctx);
            *(ctor_scalar(s, 10, 4) as *mut u32) = depth;
            *ctor_scalar(s, 10, 8) = (*ctx).in_dsimp.into();
            s
        };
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
    unsafe {
        let v = ctor_get(r.borrow().raw(), 0);
        inc(v);
        let failed = tag(r.borrow().raw()) != 0;
        drop(r);
        if failed {
            let ex = super::frame::exception(rt, v);
            dec(v);
            return Ok(Err(ex?));
        }
        Ok(Ok(v))
    }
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
    let r = (0..unsafe { array_size(os) }).map(|i| native_origin(rt, unsafe { array_get(os, i) })).collect();
    dec(os);
    r
}

/// Lean's `Simp.Origin` (borrowed) as a native origin.
fn native_origin<C: Core>(rt: &mut Rt<H<C>>, o: O) -> R<crate::elab::simp_stats::Origin> {
    use crate::elab::simp_stats::Origin;
    unsafe {
        let n = ctor_get(o, 0);
        Ok(match tag(o) {
            0 => Origin::Decl { name: native_name(&mut rt.host, n), post: *ctor_scalar(o, 1, 0) != 0, inv: *ctor_scalar(o, 1, 1) != 0 },
            1 => match rt.host.hs.fvar_of.get(&NameKey(n)) {
                Some(&x) => Origin::Fvar(x),
                None => Origin::Other(native_name(&mut rt.host, n)),
            },
            2 => Origin::Stx { id: native_name(&mut rt.host, n), stx: super::syntax::of_lean(&mut rt.host, Ref::from_raw(ctor_get(o, 1)))? },
            _ => Origin::Other(native_name(&mut rt.host, n)),
        })
    }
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
            let listed: Vec<O> = listed.iter().map(|&(n, post)| unsafe {
                let p = alloc_ctor(0, 2, 0);
                ctor_set(p, 0, super::syntax::lean_name(&mut rt.host, n));
                ctor_set(p, 1, bx(post as usize));
                p
            }).collect();
            let listed = lean_rt::prims::array::mk_array(&listed);
            let f = rt.host.fns.simprocs_array;
            let ex = env::call_io(rt, f, &[(!only) as u64, sets as u64, listed as u64, env_root.argument(rt, f, 3), opts, bx(0) as u64], "the simprocs array")?;
            if unsafe { tag(ex) } == 0 {
                let msg = unsafe { str_ref(ctor_get(ex, 0)) }.to_string();
                dec(ex);
                return Ok(Err(crate::meta::Ex::error(msg)));
            }
            let simprocs = unsafe { ctor_get(ex, 0) };
            let sp_bases = bases(rt, "Lean.Meta.Simp.simprocExtensionMapRef", env)?;
            for i in 0..unsafe { array_size(simprocs) } {
                let sp = unsafe { array_get(simprocs, i) };
                let s = match cached_simprocs_of(rt, sp, &sp_bases) {
                    Ok(s) => s,
                    Err(m) => {
                        dec(ex);
                        return Ok(Err(crate::meta::Ex::error(m)));
                    }
                };
                add_simprocs(ctx, &s);
            }
            if rt.trace_frames {
                let names = &rt.elab().m.st_ref().names;
                let procs: Vec<String> = ctx.lean_simprocs.iter().map(|s| names.display(s.name).to_string()).collect();
                eprintln!("[simp] simprocs (only {only}, sets {}, listed {}): {}", sets_n, listed_n, procs.join(" "));
            }
            dec(ex);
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
                for (k, _) in unsafe { hashmap_entries(m.0) } {
                    if native_name(&mut rt.host, k) == n {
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
            let o = super::env::call_io(rt, f, &[ln as u64, bx(0) as u64], "a simp set's extension")?;
            Ok(if is_scalar(o) { None } else { Some(native_name(&mut rt.host, unsafe { ctor_get(o, 0) })) })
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
    let old = boundary::enter(rt, a[4] as O, a[5] as O, a[6] as O, a[7] as O)?;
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
    boundary::leave_from(rt, a[5] as O, old, &rs, m)?;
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

    /// A persistent map node of `keys`, each to its key plus ten.
    fn node(keys: &[usize]) -> O {
        unsafe {
            let ks = lean_rt::prims::array::mk_array(&keys.iter().map(|&k| bx(k)).collect::<Vec<_>>());
            let vs = lean_rt::prims::array::mk_array(&keys.iter().map(|&k| bx(k + 10)).collect::<Vec<_>>());
            let root = alloc_ctor(1, 2, 0);
            ctor_set(root, 0, ks);
            ctor_set(root, 1, vs);
            root
        }
    }

    /// A state whose names (field 2) are `keys` and whose erased names (field 3) are `erased`.
    fn erasing(keys: &[usize], erased: &[usize]) -> O {
        unsafe {
            let state = alloc_ctor(0, 4, 0);
            ctor_set(state, 0, bx(0));
            ctor_set(state, 1, bx(0));
            ctor_set(state, 2, node(keys));
            ctor_set(state, 3, node(erased));
            state
        }
    }

    fn state(keys: &[usize]) -> O { erasing(keys, &[]) }

    #[test]
    fn shared_simp_state_takes_precedence_over_an_earlier_equal_map() {
        let (a, b, t) = (state(&[1]), state(&[1]), state(&[1]));
        let bases = [(bx(0), env::State::retain(a)), (bx(1), env::State::retain(b))];
        assert_eq!(closest(&bases, b, 2, 3, &|x, y| x == y), Some(1));
        assert_eq!(closest(&bases, t, 2, 3, &|x, y| x == y), Some(0));
        for o in [a, b, t] { dec(o); }
    }

    #[test]
    fn simp_base_may_lack_the_keys_the_set_erased() {
        // `erase` takes a name out of the set's names: the base it was erased from still qualifies.
        let (base, small) = (state(&[1, 2, 4, 6]), state(&[1]));
        let bases = [(bx(0), env::State::retain(small)), (bx(1), env::State::retain(base))];
        let t = erasing(&[1, 4, 5, 6], &[2]);
        assert_eq!(closest(&bases, t, 2, 3, &|x, y| x == y), Some(1));
        let kept = state(&[1, 4, 5, 6]);
        assert_eq!(closest(&bases, kept, 2, 3, &|x, y| x == y), Some(0));
        for o in [base, small, t, kept] { dec(o); }
    }

    #[test]
    fn simp_base_minimizes_additions_and_rejects_removed_keys() {
        let (a, b, c, t) = (state(&[1]), state(&[1, 2]), state(&[9]), state(&[1, 2, 3]));
        let bases = [(bx(0), env::State::retain(a)), (bx(1), env::State::retain(c)), (bx(2), env::State::retain(b))];
        assert_eq!(closest(&bases, t, 2, 3, &|x, y| x == y), Some(2));
        assert_eq!(closest(&[(bx(0), env::State::retain(c))], t, 2, 3, &|x, y| x == y), None);
        for o in [a, b, c, t] { dec(o); }
    }

    #[test]
    fn equal_simproc_tables_can_have_different_default_interpretations() {
        let default = state(&[1]);
        let alias = unsafe { copy_ctor(default) };
        let names = [lean_rt::images::mk_name("simprocAttr"), lean_rt::images::mk_name("custom_proc")];
        let bases = [(names[0], env::State::retain(default)), (names[1], env::State::retain(alias))];
        assert!(default_simprocs(default, &bases));
        assert!(!default_simprocs(alias, &bases));
        for o in [default, alias, names[0], names[1]] { dec(o); }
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

    fn key(name: &str) -> O {
        unsafe {
            let key = alloc_ctor(4, 2, 0);
            ctor_set(key, 0, lean_rt::images::mk_name(name));
            ctor_set(key, 1, bx(0));
            key
        }
    }
    fn trie(values: &[O], children: &[O]) -> O {
        unsafe {
            let trie = alloc_ctor(0, 2, 0);
            ctor_set(trie, 0, lean_rt::prims::array::mk_array(values));
            ctor_set(trie, 1, lean_rt::prims::array::mk_array(children));
            trie
        }
    }
    fn child(key: O, trie: O) -> O {
        unsafe {
            let pair = alloc_ctor(0, 2, 0);
            ctor_set(pair, 0, key);
            ctor_set(pair, 1, trie);
            pair
        }
    }

    #[test]
    fn trie_diff_matches_structural_keys_and_keeps_the_first_match() {
        let old = trie(&[], &[
            child(key("Example.a"), trie(&[bx(10)], &[])),
            child(key("Example.b"), trie(&[bx(20)], &[])),
            child(key("Example.a"), trie(&[bx(30)], &[])),
        ]);
        let new = trie(&[], &[
            child(key("Example.b"), trie(&[bx(20), bx(21)], &[])),
            child(key("Example.a"), trie(&[bx(30)], &[])),
            child(key("Example.c"), trie(&[bx(40)], &[])),
        ]);
        let mut added = Vec::new();
        unsafe { trie_added(Some(old), new, &mut added); }
        assert_eq!(added, [bx(21), bx(30), bx(40)]);
        dec(old);
        dec(new);
    }

}
