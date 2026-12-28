//! Two-pass `lean_instantiate_level_mvars` and `lean_instantiate_expr_mvars` matching stock Lean
//! 4.37.0 `src/library/instantiate_mvars.cpp` and `src/library/scope_cache.h`.

use crate::expr::{
    EXPR_APP, EXPR_BVAR, EXPR_CONST, EXPR_FORALL, EXPR_FVAR, EXPR_LAM, EXPR_LET, EXPR_LIT,
    EXPR_MDATA, EXPR_MVAR, EXPR_PROJ, EXPR_SORT, LVL_IMAX, LVL_MAX, LVL_MVAR, LVL_PARAM,
    LVL_SUCC, LVL_ZERO, expr_has_expr_mvar, expr_has_fvar, expr_has_loose_bvars, expr_has_mvar,
    expr_kind, expr_loose_bvar_range, instantiate_at, instantiate_slice, lean_level_mk_imax,
    lean_level_mk_max, lean_level_mk_succ, level_depth, level_eq, level_has_mvar, level_kind,
    map_list_reuse, mk_app, mk_bvar, name_eq, name_hash, update_app, update_binding, update_const,
    update_let, update_mdata, update_proj, update_sort,
};
use lean_rt::obj::{O, Obj, Ref};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use std::hash::{Hash, Hasher};

unsafe extern "C" {
    fn lean_get_lmvar_assignment(mctx: O, mid: O) -> O;
    fn lean_assign_lmvar(mctx: O, mid: O, val: O) -> O;
    fn lean_get_mvar_assignment(mctx: O, mid: O) -> O;
    fn lean_get_delayed_mvar_assignment(mctx: O, mid: O) -> O;
    fn lean_delayed_mvar_assignment_fvars(d: O) -> O;
    fn lean_delayed_mvar_assignment_mvar_id_pending(d: O) -> O;
    fn lean_assign_mvar(mctx: O, mid: O, val: O) -> O;
}

/// Owned `Lean.Name` wrapper with structural equality & Lean's cached hash.
struct OwnedName(Obj);

impl Clone for OwnedName {
    fn clone(&self) -> Self {
        Self(self.0.borrow().to_owned())
    }
}

impl PartialEq for OwnedName {
    fn eq(&self, other: &Self) -> bool {
        name_eq(self.0.borrow(), other.0.borrow())
    }
}

impl Eq for OwnedName {}

impl Hash for OwnedName {
    fn hash<H: Hasher>(&self, state: &mut H) {
        name_hash(self.0.borrow()).hash(state);
    }
}

impl OwnedName {
    fn from_ref(r: Ref<'_>) -> Self {
        Self(r.to_owned())
    }
}

// ============================================================================
// MetavarContext bridge helpers
// ============================================================================

fn get_lmvar_assignment(mctx: &Obj, mid: Ref<'_>) -> Option<Obj> {
    let r = unsafe {
        Obj::from_word(lean_get_lmvar_assignment(
            mctx.borrow().to_owned().into_raw(),
            mid.to_owned().into_raw(),
        ) as u64)
    };
    if r.borrow().is_scalar() {
        None
    } else {
        Some(r.borrow().field(0).to_owned())
    }
}

fn assign_lmvar(mctx: &mut Obj, mid: Ref<'_>, val: Ref<'_>) {
    let cur = std::mem::replace(mctx, Obj::scalar(0));
    *mctx = unsafe {
        Obj::from_word(lean_assign_lmvar(
            cur.into_raw(),
            mid.to_owned().into_raw(),
            val.to_owned().into_raw(),
        ) as u64)
    };
}

fn get_mvar_assignment(mctx: &Obj, mid: Ref<'_>) -> Option<Obj> {
    let r = unsafe {
        Obj::from_word(lean_get_mvar_assignment(
            mctx.borrow().to_owned().into_raw(),
            mid.to_owned().into_raw(),
        ) as u64)
    };
    if r.borrow().is_scalar() {
        None
    } else {
        Some(r.borrow().field(0).to_owned())
    }
}

fn assign_mvar(mctx: &mut Obj, mid: Ref<'_>, val: Ref<'_>) {
    let cur = std::mem::replace(mctx, Obj::scalar(0));
    *mctx = unsafe {
        Obj::from_word(lean_assign_mvar(
            cur.into_raw(),
            mid.to_owned().into_raw(),
            val.to_owned().into_raw(),
        ) as u64)
    };
}

fn get_delayed_mvar_assignment(mctx: &Obj, mid: Ref<'_>) -> Option<Obj> {
    let r = unsafe {
        Obj::from_word(lean_get_delayed_mvar_assignment(
            mctx.borrow().to_owned().into_raw(),
            mid.to_owned().into_raw(),
        ) as u64)
    };
    if r.borrow().is_scalar() {
        None
    } else {
        Some(r.borrow().field(0).to_owned())
    }
}

fn delayed_assignment_fvars(d: Ref<'_>) -> Obj {
    unsafe { Obj::from_word(lean_delayed_mvar_assignment_fvars(d.to_owned().into_raw()) as u64) }
}

fn delayed_assignment_mvar_id_pending(d: Ref<'_>) -> Obj {
    unsafe { Obj::from_word(lean_delayed_mvar_assignment_mvar_id_pending(d.to_owned().into_raw()) as u64) }
}

// ============================================================================
// Level normalization helpers (exact match with `src/kernel/level.cpp`)
// ============================================================================

fn is_explicit_level(mut l: Ref<'_>) -> bool {
    loop {
        match level_kind(l) {
            LVL_ZERO => return true,
            LVL_SUCC => l = l.field(0),
            _ => return false,
        }
    }
}

fn is_not_zero_level(l: Ref<'_>) -> bool {
    match level_kind(l) {
        LVL_ZERO | LVL_PARAM | LVL_MVAR => false,
        LVL_SUCC => true,
        LVL_MAX => is_not_zero_level(l.field(0)) || is_not_zero_level(l.field(1)),
        LVL_IMAX => is_not_zero_level(l.field(1)),
        _ => false,
    }
}

fn to_offset_level(mut l: Ref<'_>) -> (Ref<'_>, u32) {
    let mut k = 0u32;
    while level_kind(l) == LVL_SUCC {
        l = l.field(0);
        k += 1;
    }
    (l, k)
}

fn mk_level_max(l1: Obj, l2: Obj) -> Obj {
    let r1 = l1.borrow();
    let r2 = l2.borrow();
    if is_explicit_level(r1) && is_explicit_level(r2) {
        return if level_depth(r1) >= level_depth(r2) { l1 } else { l2 };
    }
    if level_eq(r1, r2) {
        return l1;
    }
    if level_kind(r1) == LVL_ZERO {
        return l2;
    }
    if level_kind(r2) == LVL_ZERO {
        return l1;
    }
    if level_kind(r2) == LVL_MAX && (level_eq(r2.field(0), r1) || level_eq(r2.field(1), r1)) {
        return l2;
    }
    if level_kind(r1) == LVL_MAX && (level_eq(r1.field(0), r2) || level_eq(r1.field(1), r2)) {
        return l1;
    }
    let (b1, k1) = to_offset_level(r1);
    let (b2, k2) = to_offset_level(r2);
    if level_eq(b1, b2) {
        return if k1 > k2 { l1 } else { l2 };
    }
    unsafe { Obj::from_word(lean_level_mk_max(l1.into_raw(), l2.into_raw()) as u64) }
}

fn mk_level_imax(l1: Obj, l2: Obj) -> Obj {
    let r1 = l1.borrow();
    let r2 = l2.borrow();
    if is_not_zero_level(r2) {
        return mk_level_max(l1, l2);
    }
    if level_kind(r2) == LVL_ZERO {
        return l2;
    }
    if level_kind(r1) == LVL_ZERO || (level_kind(r1) == LVL_SUCC && level_kind(r1.field(0)) == LVL_ZERO) {
        return l2;
    }
    if level_eq(r1, r2) {
        return l1;
    }
    unsafe { Obj::from_word(lean_level_mk_imax(l1.into_raw(), l2.into_raw()) as u64) }
}

fn update_level_succ(l: Ref<'_>, new_arg: Obj) -> Obj {
    if l.field(0).same(new_arg.borrow()) {
        l.to_owned()
    } else {
        unsafe { Obj::from_word(lean_level_mk_succ(new_arg.into_raw()) as u64) }
    }
}

fn update_level_max(l: Ref<'_>, new_lhs: Obj, new_rhs: Obj) -> Obj {
    if l.field(0).same(new_lhs.borrow()) && l.field(1).same(new_rhs.borrow()) {
        l.to_owned()
    } else if level_kind(l) == LVL_MAX {
        mk_level_max(new_lhs, new_rhs)
    } else {
        mk_level_imax(new_lhs, new_rhs)
    }
}

// ============================================================================
// Level metavariable instantiation
// ============================================================================

struct InstantiateLMVarsFn {
    cache: FxHashMap<usize, Obj>,
    saved: Vec<Obj>,
}

impl InstantiateLMVarsFn {
    fn new() -> Self {
        Self { cache: FxHashMap::default(), saved: Vec::new() }
    }

    fn visit(&mut self, mctx: &mut Obj, l: Ref<'_>) -> Obj {
        if !level_has_mvar(l) {
            return l.to_owned();
        }
        let shared = l.is_shared();
        if shared {
            if let Some(hit) = self.cache.get(&(l.addr())) {
                return hit.borrow().to_owned();
            }
        }
        let res = match level_kind(l) {
            LVL_SUCC => {
                let s = self.visit(mctx, l.field(0));
                update_level_succ(l, s)
            }
            LVL_MAX | LVL_IMAX => {
                let a = self.visit(mctx, l.field(0));
                let b = self.visit(mctx, l.field(1));
                update_level_max(l, a, b)
            }
            LVL_MVAR => {
                let mid = l.field(0);
                let Some(a) = get_lmvar_assignment(mctx, mid) else {
                    return l.to_owned();
                };
                if !level_has_mvar(a.borrow()) {
                    return a;
                }
                let a_new = self.visit(mctx, a.borrow());
                if !a.borrow().same(a_new.borrow()) {
                    self.saved.push(a);
                    assign_lmvar(mctx, mid, a_new.borrow());
                }
                return a_new;
            }
            _ => unreachable!(),
        };
        if shared {
            self.cache.insert(l.addr(), res.borrow().to_owned());
        }
        res
    }
}

// ============================================================================
// Beta reduction helper (`apply_beta` from `src/kernel/instantiate.cpp`)
// ============================================================================

fn mk_rev_app(mut f: Obj, rev_args: &[Obj]) -> Obj {
    for a in rev_args.iter().rev() {
        f = mk_app(f, a.borrow().to_owned());
    }
    f
}

fn apply_beta_rec(e: Ref<'_>, i: usize, rev_args: &[Obj], preserve_data: bool, zeta: bool) -> Obj {
    let num = rev_args.len();
    match expr_kind(e) {
        EXPR_LAM => {
            if i + 1 < num {
                apply_beta_rec(e.field(2), i + 1, rev_args, preserve_data, zeta)
            } else {
                let refs: SmallVec<[Ref<'_>; 16]> = rev_args.iter().map(Obj::borrow).collect();
                instantiate_slice(e.field(2), &refs, false)
            }
        }
        EXPR_LET => {
            if zeta && i < num {
                let next = instantiate_slice(e.field(3), &[e.field(2)], false);
                apply_beta_rec(next.borrow(), i, rev_args, preserve_data, zeta)
            } else {
                let n = num - i;
                let subst: SmallVec<[Ref<'_>; 16]> = rev_args[n..].iter().map(Obj::borrow).collect();
                let inst = instantiate_slice(e, &subst, false);
                mk_rev_app(inst, &rev_args[..n])
            }
        }
        EXPR_MDATA if !preserve_data => {
            apply_beta_rec(e.field(1), i, rev_args, preserve_data, zeta)
        }
        _ => {
            let n = num - i;
            let subst: SmallVec<[Ref<'_>; 16]> = rev_args[n..].iter().map(Obj::borrow).collect();
            let inst = instantiate_slice(e, &subst, false);
            mk_rev_app(inst, &rev_args[..n])
        }
    }
}

fn apply_beta(f: Obj, rev_args: &[Obj], preserve_data: bool, zeta: bool) -> Obj {
    if rev_args.is_empty() {
        return f;
    }
    apply_beta_rec(f.borrow(), 0, rev_args, preserve_data, zeta)
}

fn get_app_fn(mut e: Ref<'_>) -> Ref<'_> {
    while expr_kind(e) == EXPR_APP {
        e = e.field(0);
    }
    e
}

fn get_app_num_args(mut e: Ref<'_>) -> usize {
    let mut n = 0;
    while expr_kind(e) == EXPR_APP {
        e = e.field(0);
        n += 1;
    }
    n
}

// ============================================================================
// Pass 1: Direct MVars + level MVars
// ============================================================================

struct InstantiateDirectFn {
    level_fn: InstantiateLMVarsFn,
    already_normalized: FxHashSet<OwnedName>,
    has_updateable_delayed: bool,
    cache: FxHashMap<usize, Obj>,
    saved: Vec<Obj>,
}

impl InstantiateDirectFn {
    fn new() -> Self {
        Self {
            level_fn: InstantiateLMVarsFn::new(),
            already_normalized: FxHashSet::default(),
            has_updateable_delayed: false,
            cache: FxHashMap::default(),
            saved: Vec::new(),
        }
    }

    fn get_assignment(&mut self, mctx: &mut Obj, mid: Ref<'_>) -> Option<Obj> {
        let a = get_mvar_assignment(mctx, mid)?;
        let key = OwnedName::from_ref(mid);
        if !expr_has_mvar(a.borrow()) || self.already_normalized.contains(&key) {
            return Some(a);
        }
        self.already_normalized.insert(key);
        let a_new = self.visit(mctx, a.borrow());
        if !a.borrow().same(a_new.borrow()) {
            self.saved.push(a);
            assign_mvar(mctx, mid, a_new.borrow());
        }
        Some(a_new)
    }

    fn visit_nonmvar_app(&mut self, mctx: &mut Obj, e: Ref<'_>) -> Obj {
        let new_a = self.visit(mctx, e.field(1));
        let fn_ = e.field(0);
        let new_f = if expr_kind(fn_) == EXPR_APP {
            self.visit_nonmvar_app(mctx, fn_)
        } else {
            self.visit(mctx, fn_)
        };
        update_app(e, new_f, new_a)
    }

    fn visit_app_beta(&mut self, mctx: &mut Obj, f_new: Obj, e: Ref<'_>) -> Obj {
        let mut args: SmallVec<[Obj; 16]> = SmallVec::new();
        let mut curr = e;
        while expr_kind(curr) == EXPR_APP {
            args.push(self.visit(mctx, curr.field(1)));
            curr = curr.field(0);
        }
        apply_beta(f_new, &args, false, true)
    }

    fn visit_app(&mut self, mctx: &mut Obj, e: Ref<'_>) -> Obj {
        let f = get_app_fn(e);
        if expr_kind(f) != EXPR_MVAR {
            return self.visit_nonmvar_app(mctx, e);
        }
        let mid = f.field(0);
        if let Some(f_new) = self.get_assignment(mctx, mid) {
            return self.visit_app_beta(mctx, f_new, e);
        }
        if let Some(d) = get_delayed_mvar_assignment(mctx, mid) {
            let pending = delayed_assignment_mvar_id_pending(d.borrow());
            if self.get_assignment(mctx, pending.borrow()).is_some() {
                self.has_updateable_delayed = true;
            }
        }
        self.visit_nonmvar_app(mctx, e)
    }

    fn visit_mvar(&mut self, mctx: &mut Obj, e: Ref<'_>) -> Obj {
        let mid = e.field(0);
        if let Some(r) = self.get_assignment(mctx, mid) {
            return r;
        }
        if let Some(d) = get_delayed_mvar_assignment(mctx, mid) {
            let pending = delayed_assignment_mvar_id_pending(d.borrow());
            if self.get_assignment(mctx, pending.borrow()).is_some() {
                self.has_updateable_delayed = true;
            }
        }
        e.to_owned()
    }

    fn visit(&mut self, mctx: &mut Obj, e: Ref<'_>) -> Obj {
        if !expr_has_mvar(e) {
            return e.to_owned();
        }
        let shared = e.is_shared();
        if shared {
            if let Some(hit) = self.cache.get(&(e.addr())) {
                return hit.borrow().to_owned();
            }
        }
        let res = match expr_kind(e) {
            EXPR_SORT => {
                let u = self.level_fn.visit(mctx, e.field(0));
                update_sort(e, u)
            }
            EXPR_CONST => {
                let ls = map_list_reuse(e.field(1), &mut |u| self.level_fn.visit(mctx, u));
                update_const(e, ls)
            }
            EXPR_MVAR => return self.visit_mvar(mctx, e),
            EXPR_MDATA => {
                let ne = self.visit(mctx, e.field(1));
                update_mdata(e, ne)
            }
            EXPR_PROJ => {
                let ne = self.visit(mctx, e.field(2));
                update_proj(e, ne)
            }
            EXPR_APP => self.visit_app(mctx, e),
            EXPR_LAM | EXPR_FORALL => {
                let nd = self.visit(mctx, e.field(1));
                let nb = self.visit(mctx, e.field(2));
                update_binding(e, nd, nb)
            }
            EXPR_LET => {
                let nt = self.visit(mctx, e.field(1));
                let nv = self.visit(mctx, e.field(2));
                let nb = self.visit(mctx, e.field(3));
                update_let(e, nt, nv, nb)
            }
            _ => unreachable!(),
        };
        if shared {
            self.cache.insert(e.addr(), res.borrow().to_owned());
        }
        res
    }
}

// ============================================================================
// Pass 2: `LiftFn`, `ScopeCache`, and `InstantiateDelayedFn`
// ============================================================================

struct LiftFn {
    cache: FxHashMap<(usize, u32, u32), Obj>,
    origin: FxHashMap<usize, (Obj, u32)>,
    saved: Vec<Obj>,
}

impl LiftFn {
    fn new() -> Self {
        Self { cache: FxHashMap::default(), origin: FxHashMap::default(), saved: Vec::new() }
    }

    fn apply(&mut self, e: Ref<'_>, cutoff: u32, amount: u32) -> Obj {
        if cutoff >= expr_loose_bvar_range(e) {
            return e.to_owned();
        }
        if expr_kind(e) == EXPR_BVAR {
            let idx = e.field(0);
            let next = if idx.is_scalar() {
                crate::expr::nat_obj(idx.unbox() + amount as usize)
            } else {
                Obj::big_int(idx.big_number().expect("Nat") + amount)
            };
            return mk_bvar(next);
        }
        if e.is_shared() {
            if let Some((orig, s)) = self.origin.get(&(e.addr())) {
                if cutoff <= *s {
                    let orig_owned = orig.borrow().to_owned();
                    let total = *s + amount;
                    return self.apply(orig_owned.borrow(), 0, total);
                }
            }
        }
        let k = (e.addr(), cutoff, amount);
        let cache_it = cutoff == 0 || e.is_shared();
        if cache_it {
            if let Some(hit) = self.cache.get(&k) {
                return hit.borrow().to_owned();
            }
        }
        let r = match expr_kind(e) {
            EXPR_MDATA => {
                let ne = self.apply(e.field(1), cutoff, amount);
                update_mdata(e, ne)
            }
            EXPR_PROJ => {
                let ne = self.apply(e.field(2), cutoff, amount);
                update_proj(e, ne)
            }
            EXPR_APP => {
                let nf = self.apply(e.field(0), cutoff, amount);
                let na = self.apply(e.field(1), cutoff, amount);
                update_app(e, nf, na)
            }
            EXPR_LAM | EXPR_FORALL => {
                let nd = self.apply(e.field(1), cutoff, amount);
                let nb = self.apply(e.field(2), cutoff + 1, amount);
                update_binding(e, nd, nb)
            }
            EXPR_LET => {
                let nt = self.apply(e.field(1), cutoff, amount);
                let nv = self.apply(e.field(2), cutoff, amount);
                let nb = self.apply(e.field(3), cutoff + 1, amount);
                update_let(e, nt, nv, nb)
            }
            _ => unreachable!(),
        };
        if cache_it {
            self.saved.push(e.to_owned());
            self.cache.insert(k, r.borrow().to_owned());
        }
        if cutoff == 0 {
            self.origin.insert(r.borrow().addr(), (e.to_owned(), amount));
        }
        r
    }

    fn lift(&mut self, e: Ref<'_>, amount: u32) -> Obj {
        if amount == 0 || !expr_has_loose_bvars(e) {
            return e.to_owned();
        }
        self.apply(e, 0, amount)
    }
}

/// Arena-indexed port of `src/library/scope_cache.h`.
struct ScopeGenNode {
    generation: u32,
    tail: Option<usize>,
}

struct CacheEntry {
    result: Obj,
    scope_level: u32,
    scope_gen_idx: usize,
    result_scope: u32,
}

struct ScopeCache {
    cache: FxHashMap<(usize, u32), Vec<CacheEntry>>,
    arena: Vec<ScopeGenNode>,
    head: usize,
    gen_counter: u32,
    scope: u32,
}

impl ScopeCache {
    fn new() -> Self {
        Self {
            cache: FxHashMap::default(),
            arena: vec![ScopeGenNode { generation: 0, tail: None }],
            head: 0,
            gen_counter: 0,
            scope: 0,
        }
    }

    fn scope(&self) -> u32 {
        self.scope
    }

    fn push(&mut self) {
        self.scope += 1;
        self.gen_counter += 1;
        let idx = self.arena.len();
        self.arena.push(ScopeGenNode { generation: self.gen_counter, tail: Some(self.head) });
        self.head = idx;
    }

    fn pop(&mut self) {
        self.scope -= 1;
        self.head = self.arena[self.head].tail.expect("pop past root scope");
    }

    fn rewind(arena: &[ScopeGenNode], cur_scope: u32, cur_head: usize, stack: &mut Vec<CacheEntry>) {
        while let Some(top) = stack.last_mut() {
            if top.result_scope > cur_scope {
                stack.pop();
                continue;
            }
            while top.scope_level > cur_scope {
                top.scope_gen_idx = arena[top.scope_gen_idx].tail.unwrap();
                top.scope_level -= 1;
            }
            let mut cur_node = cur_head;
            for _ in (top.scope_level..cur_scope).rev() {
                cur_node = arena[cur_node].tail.unwrap();
            }
            if arena[top.scope_gen_idx].generation == arena[cur_node].generation {
                return;
            }
            let mut entry_node = top.scope_gen_idx;
            let mut level = top.scope_level;
            let mut matched = false;
            while level > top.result_scope {
                entry_node = arena[entry_node].tail.unwrap();
                cur_node = arena[cur_node].tail.unwrap();
                level -= 1;
                if arena[entry_node].generation == arena[cur_node].generation {
                    top.scope_level = level;
                    top.scope_gen_idx = entry_node;
                    matched = true;
                    break;
                }
            }
            if matched {
                return;
            }
            stack.pop();
        }
    }

    fn lookup(&mut self, key: (usize, u32), result_scope: &mut u32) -> Option<Obj> {
        let stack = self.cache.get_mut(&key)?;
        Self::rewind(&self.arena, self.scope, self.head, stack);
        let top = stack.last()?;
        if top.scope_level != self.scope {
            return None;
        }
        *result_scope = (*result_scope).max(top.result_scope);
        Some(top.result.borrow().to_owned())
    }

    fn insert(&mut self, key: (usize, u32), result: Obj, result_scope: u32) -> Obj {
        let stack = self.cache.entry(key).or_default();
        Self::rewind(&self.arena, self.scope, self.head, stack);
        let shared = if let Some(top) = stack.last()
            && top.result_scope == result_scope
        {
            top.result.borrow().to_owned()
        } else {
            result
        };
        while let Some(top) = stack.last() {
            if top.scope_level >= result_scope {
                stack.pop();
            } else {
                break;
            }
        }
        let ret = shared.borrow().to_owned();
        stack.push(CacheEntry {
            result: shared,
            scope_level: self.scope,
            scope_gen_idx: self.head,
            result_scope,
        });
        ret
    }
}

struct FVarSubstEntry {
    depth: u32,
    scope: u32,
    value: Obj,
}

struct InstantiateDelayedFn {
    fvar_subst: FxHashMap<OwnedName, FVarSubstEntry>,
    depth: u32,
    cache: ScopeCache,
    lift: LiftFn,
    result_scope: u32,
    already_normalized: FxHashSet<OwnedName>,
    saved: Vec<Obj>,
    resolvable_expr_cache: FxHashMap<usize, bool>,
    resolvable_pending_cache: FxHashMap<OwnedName, u8>,
}

impl InstantiateDelayedFn {
    fn new() -> Self {
        Self {
            fvar_subst: FxHashMap::default(),
            depth: 0,
            cache: ScopeCache::new(),
            lift: LiftFn::new(),
            result_scope: 0,
            already_normalized: FxHashSet::default(),
            saved: Vec::new(),
            resolvable_expr_cache: FxHashMap::default(),
            resolvable_pending_cache: FxHashMap::default(),
        }
    }

    fn in_outer_mode(&self) -> bool {
        self.fvar_subst.is_empty()
    }

    fn is_resolvable_pending(&mut self, mctx: &Obj, pending: Ref<'_>) -> bool {
        let key = OwnedName::from_ref(pending);
        if let Some(&v) = self.resolvable_pending_cache.get(&key) {
            return v == 1;
        }
        self.resolvable_pending_cache.insert(key.clone(), 0);
        let Some(a) = get_mvar_assignment(mctx, pending) else {
            self.resolvable_pending_cache.insert(key, 2);
            return false;
        };
        let ok = self.is_resolvable_expr(mctx, a.borrow());
        self.resolvable_pending_cache.insert(key, if ok { 1 } else { 2 });
        ok
    }

    fn is_resolvable_expr(&mut self, mctx: &Obj, e: Ref<'_>) -> bool {
        if !expr_has_expr_mvar(e) {
            return true;
        }
        let shared = e.is_shared();
        if shared {
            if let Some(&hit) = self.resolvable_expr_cache.get(&(e.addr())) {
                return hit;
            }
        }
        let r = self.is_resolvable_expr_core(mctx, e);
        if shared {
            self.resolvable_expr_cache.insert(e.addr(), r);
        }
        r
    }

    fn is_resolvable_expr_core(&mut self, mctx: &Obj, e: Ref<'_>) -> bool {
        match expr_kind(e) {
            EXPR_MVAR => false,
            EXPR_APP => {
                let f = get_app_fn(e);
                if expr_kind(f) == EXPR_MVAR {
                    let mid = f.field(0);
                    let Some(d) = get_delayed_mvar_assignment(mctx, mid) else {
                        return false;
                    };
                    let fvars = delayed_assignment_fvars(d.borrow());
                    if fvars.borrow().array_size() > get_app_num_args(e) {
                        return false;
                    }
                    let pending = delayed_assignment_mvar_id_pending(d.borrow());
                    if !self.is_resolvable_pending(mctx, pending.borrow()) {
                        return false;
                    }
                    let mut curr = e;
                    while expr_kind(curr) == EXPR_APP {
                        if !self.is_resolvable_expr(mctx, curr.field(1)) {
                            return false;
                        }
                        curr = curr.field(0);
                    }
                    return true;
                }
                self.is_resolvable_expr(mctx, e.field(0)) && self.is_resolvable_expr(mctx, e.field(1))
            }
            EXPR_LAM | EXPR_FORALL => {
                self.is_resolvable_expr(mctx, e.field(1)) && self.is_resolvable_expr(mctx, e.field(2))
            }
            EXPR_LET => {
                self.is_resolvable_expr(mctx, e.field(1))
                    && self.is_resolvable_expr(mctx, e.field(2))
                    && self.is_resolvable_expr(mctx, e.field(3))
            }
            EXPR_MDATA => self.is_resolvable_expr(mctx, e.field(1)),
            EXPR_PROJ => self.is_resolvable_expr(mctx, e.field(2)),
            _ => true,
        }
    }

    fn lookup_fvar(&mut self, fid: Ref<'_>) -> Option<Obj> {
        let key = OwnedName::from_ref(fid);
        let entry = self.fvar_subst.get(&key)?;
        self.result_scope = self.result_scope.max(entry.scope);
        let d = self.depth - entry.depth;
        if d == 0 {
            Some(entry.value.borrow().to_owned())
        } else {
            let v = entry.value.borrow().to_owned();
            Some(self.lift.lift(v.borrow(), d))
        }
    }

    fn get_assignment(&mut self, mctx: &mut Obj, mid: Ref<'_>) -> Option<Obj> {
        let a = get_mvar_assignment(mctx, mid)?;
        if self.in_outer_mode() {
            let key = OwnedName::from_ref(mid);
            if self.already_normalized.contains(&key) {
                return Some(a);
            }
            self.already_normalized.insert(key);
            let a_new = self.visit(mctx, a.borrow());
            if !a.borrow().same(a_new.borrow()) {
                self.saved.push(a);
                assign_mvar(mctx, mid, a_new.borrow());
            }
            Some(a_new)
        } else {
            Some(self.visit(mctx, a.borrow()))
        }
    }

    fn visit_delayed(&mut self, mctx: &mut Obj, fvars: Ref<'_>, pending: Ref<'_>, e: Ref<'_>) -> Obj {
        let mut args: SmallVec<[Obj; 16]> = SmallVec::new();
        let mut curr = e;
        while expr_kind(curr) == EXPR_APP {
            args.push(self.visit(mctx, curr.field(1)));
            curr = curr.field(0);
        }
        let fvar_count = fvars.array_size();
        let extra_count = args.len() - fvar_count;

        self.cache.push();
        let mut saved_entries: Vec<(OwnedName, Option<FVarSubstEntry>)> = Vec::with_capacity(fvar_count);
        for i in 0..fvar_count {
            let fv = fvars.array_get(i);
            let fid = OwnedName::from_ref(fv.field(0));
            let val = args[args.len() - 1 - i].borrow().to_owned();
            let old = self.fvar_subst.insert(
                fid.clone(),
                FVarSubstEntry { depth: self.depth, scope: self.cache.scope(), value: val },
            );
            saved_entries.push((fid, old));
        }

        let pending_val = get_mvar_assignment(mctx, pending).expect("resolvable pending mvar");
        let val_new = self.visit(mctx, pending_val.borrow());

        self.cache.pop();
        self.result_scope = self.result_scope.min(self.cache.scope());

        for (fid, old) in saved_entries.into_iter().rev() {
            match old {
                Some(entry) => {
                    self.fvar_subst.insert(fid, entry);
                }
                None => {
                    self.fvar_subst.remove(&fid);
                }
            }
        }

        apply_beta(val_new, &args[..extra_count], false, true)
    }

    fn visit_nonmvar_app(&mut self, mctx: &mut Obj, e: Ref<'_>) -> Obj {
        let new_a = self.visit(mctx, e.field(1));
        let fn_ = e.field(0);
        let new_f = if expr_kind(fn_) == EXPR_APP {
            self.visit_nonmvar_app(mctx, fn_)
        } else {
            self.visit(mctx, fn_)
        };
        update_app(e, new_f, new_a)
    }

    fn visit_app(&mut self, mctx: &mut Obj, e: Ref<'_>) -> Obj {
        let f = get_app_fn(e);
        if expr_kind(f) != EXPR_MVAR {
            return self.visit_nonmvar_app(mctx, e);
        }
        let mid = f.field(0);
        let Some(d) = get_delayed_mvar_assignment(mctx, mid) else {
            return self.visit_nonmvar_app(mctx, e);
        };
        let fvars = delayed_assignment_fvars(d.borrow());
        let pending = delayed_assignment_mvar_id_pending(d.borrow());
        if fvars.borrow().array_size() > get_app_num_args(e) {
            return self.visit_nonmvar_app(mctx, e);
        }
        if self.is_resolvable_pending(mctx, pending.borrow()) {
            self.visit_delayed(mctx, fvars.borrow(), pending.borrow(), e)
        } else {
            let _ = self.get_assignment(mctx, pending.borrow());
            self.visit_nonmvar_app(mctx, e)
        }
    }

    fn visit(&mut self, mctx: &mut Obj, e: Ref<'_>) -> Obj {
        if (!expr_has_fvar(e) || self.in_outer_mode()) && !expr_has_expr_mvar(e) {
            return e.to_owned();
        }
        let shared = e.is_shared();
        if shared {
            if let Some(hit) = self.cache.lookup((e.addr(), self.depth), &mut self.result_scope) {
                return hit;
            }
        }
        let saved_result_scope = self.result_scope;
        self.result_scope = 0;

        let mut r = match expr_kind(e) {
            EXPR_FVAR => {
                let r = self.lookup_fvar(e.field(0)).unwrap_or_else(|| e.to_owned());
                self.result_scope = saved_result_scope.max(self.result_scope);
                return r;
            }
            EXPR_MVAR => {
                let r = e.to_owned();
                self.result_scope = saved_result_scope.max(self.result_scope);
                return r;
            }
            EXPR_MDATA => {
                let ne = self.visit(mctx, e.field(1));
                update_mdata(e, ne)
            }
            EXPR_PROJ => {
                let ne = self.visit(mctx, e.field(2));
                update_proj(e, ne)
            }
            EXPR_APP => self.visit_app(mctx, e),
            EXPR_LAM | EXPR_FORALL => {
                let nd = self.visit(mctx, e.field(1));
                self.depth += 1;
                let nb = self.visit(mctx, e.field(2));
                self.depth -= 1;
                update_binding(e, nd, nb)
            }
            EXPR_LET => {
                let nt = self.visit(mctx, e.field(1));
                let nv = self.visit(mctx, e.field(2));
                self.depth += 1;
                let nb = self.visit(mctx, e.field(3));
                self.depth -= 1;
                update_let(e, nt, nv, nb)
            }
            EXPR_BVAR | EXPR_LIT | EXPR_SORT | EXPR_CONST => e.to_owned(),
            _ => unreachable!(),
        };
        if shared {
            r = self.cache.insert((e.addr(), self.depth), r, self.result_scope);
        }
        self.result_scope = saved_result_scope.max(self.result_scope);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_instantiate_level_mvars(m: O, l: O) -> O {
    let mut mctx = unsafe { Obj::from_word(m as u64) };
    let l_obj = unsafe { Obj::from_word(l as u64) };
    let l_new = InstantiateLMVarsFn::new().visit(&mut mctx, l_obj.borrow());
    Obj::ctor(0, [mctx, l_new], 0).into_raw()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_instantiate_expr_mvars(m: O, e: O) -> O {
    let mut mctx = unsafe { Obj::from_word(m as u64) };
    let e_obj = unsafe { Obj::from_word(e as u64) };
    let mut pass1 = InstantiateDirectFn::new();
    let e1 = pass1.visit(&mut mctx, e_obj.borrow());
    let e2 = if !pass1.has_updateable_delayed {
        e1
    } else {
        InstantiateDelayedFn::new().visit(&mut mctx, e1.borrow())
    };
    let _ = instantiate_at;
    Obj::ctor(0, [mctx, e2], 0).into_raw()
}
