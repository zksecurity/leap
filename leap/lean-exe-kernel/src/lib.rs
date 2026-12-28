//! Standalone in-process kernel static library (`libleap_exe_kernel.a`) for direct-LLVM Leap
//! executables.
//!
//! Provides the eight Lean 4.37.0 kernel C-ABI externs (`lean_add_decl`,
//! `lean_add_decl_without_checking`, `lean_elab_add_decl`, `lean_elab_add_decl_without_checking`,
//! `lean_kernel_check`, `lean_kernel_whnf`, `lean_kernel_is_def_eq`, `lean_mk_cases_on`) using
//! only the public `leap_kernel::parse::Input` and `leap_kernel::limits` APIs, with zero edits
//! under `kernel/`.
//!
//! Because this archive runs in-process alongside arbitrary user code and FFI in standalone
//! executables, Leap's kernel soundness proof does NOT cover standalone executables built with it
//! (matching stock Lean's in-process `libleancpp.a`).

mod cases_on;
#[forbid(unsafe_code)]
mod dto;
#[forbid(unsafe_code)]
mod worker;

use dto::{
    DCtor, DDecl, DExpr, DHints, DInductResult, DInductive, DKernelError, DLevel, DLocalDecl,
    DMutualDef, DName, DSafety, DSignature,
};
use lean_rt::obj::{O, Obj, Ref, bx, mark_mt};
use num_bigint::BigUint;
use num_traits::ToPrimitive;
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, LazyLock, Mutex, Weak};
use worker::{EnvBranch, LimitsSpec, Reply, Request, run_request, signal_worker_cancel};

unsafe extern "C" {
    fn lean_environment_find(env: O, n: O) -> O;
    fn lean_environment_add(env: O, cinfo: O) -> O;
    fn lean_environment_quot_init(env: O) -> u8;
    fn lean_environment_mark_quot_init(env: O) -> O;
    fn lean_elab_environment_to_kernel_env(env: O) -> O;
    fn lean_elab_environment_update_base_after_kernel_add(env: O, kenv: O) -> O;

    fn lean_mk_inductive_val(
        name: O,
        lparams: O,
        ty: O,
        nparams: O,
        nindices: O,
        all: O,
        ctors: O,
        num_nested: O,
        is_rec: u8,
        is_unsafe: u8,
        is_reflexive: u8,
    ) -> O;
    fn lean_mk_constructor_val(
        name: O,
        lparams: O,
        ty: O,
        induct: O,
        cidx: O,
        nparams: O,
        nfields: O,
        is_unsafe: u8,
    ) -> O;
    fn lean_mk_recursor_val(
        name: O,
        lparams: O,
        ty: O,
        all: O,
        nparams: O,
        nindices: O,
        nmotives: O,
        nminors: O,
        rules: O,
        k: u8,
        is_unsafe: u8,
    ) -> O;
    fn lean_mk_quot_val(name: O, lparams: O, ty: O, kind: u8) -> O;

    fn lean_mk_empty_local_ctx(u: O) -> O;
    fn lean_local_ctx_mk_local_decl(lctx: O, fvar_id: O, user_name: O, ty: O, bi: u8) -> O;
    fn lean_local_ctx_mk_let_decl(lctx: O, fvar_id: O, user_name: O, ty: O, val: O) -> O;
    fn lean_local_ctx_find(lctx: O, fvar_id: O) -> O;

    fn lean_name_mk_string(p: O, s: O) -> O;
    fn lean_name_mk_numeral(p: O, n: O) -> O;
    fn lean_level_mk_zero(u: O) -> O;
    fn lean_level_mk_succ(u: O) -> O;
    fn lean_level_mk_max(u: O, v: O) -> O;
    fn lean_level_mk_imax(u: O, v: O) -> O;
    fn lean_level_mk_param(n: O) -> O;

    fn lean_expr_mk_bvar(idx: O) -> O;
    fn lean_expr_mk_fvar(id: O) -> O;
    fn lean_expr_mk_sort(u: O) -> O;
    fn lean_expr_mk_const(n: O, us: O) -> O;
    fn lean_expr_mk_app(f: O, a: O) -> O;
    fn lean_expr_mk_lambda(n: O, d: O, b: O, bi: u8) -> O;
    fn lean_expr_mk_forall(n: O, d: O, b: O, bi: u8) -> O;
    fn lean_expr_mk_let(n: O, t: O, v: O, b: O, nondep: u8) -> O;
    fn lean_expr_mk_lit(l: O) -> O;
    fn lean_expr_mk_proj(s: O, idx: O, e: O) -> O;

    fn lean_st_ref_get(r: O) -> O;
    fn lean_io_promise_result_opt(p: O) -> O;
    fn lean_task_map_core(f: O, t: O, prio: u32, sync: u8, keep_alive: u8) -> O;
}

const EXPR_BVAR: u8 = 0;
const EXPR_FVAR: u8 = 1;
const EXPR_MVAR: u8 = 2;
const EXPR_SORT: u8 = 3;
const EXPR_CONST: u8 = 4;
const EXPR_APP: u8 = 5;
const EXPR_LAM: u8 = 6;
const EXPR_FORALL: u8 = 7;
const EXPR_LET: u8 = 8;
const EXPR_LIT: u8 = 9;
const EXPR_MDATA: u8 = 10;
const EXPR_PROJ: u8 = 11;

const LVL_ZERO: u8 = 0;
const LVL_SUCC: u8 = 1;
const LVL_MAX: u8 = 2;
const LVL_IMAX: u8 = 3;
const LVL_PARAM: u8 = 4;
const LVL_MVAR: u8 = 5;

// ============================================================================
// Persistent `Kernel.Environment` -> `Arc<EnvBranch>` registry
// ============================================================================

struct RetainedObj(O);
unsafe impl Send for RetainedObj {}
unsafe impl Sync for RetainedObj {}

impl RetainedObj {
    fn from_ref(r: Ref<'_>) -> Self {
        let raw = r.to_owned().into_raw();
        mark_mt(raw);
        Self(raw)
    }
    fn is_only_owner(&self) -> bool {
        let r = unsafe { Ref::from_word(self.0 as u64) };
        !r.is_scalar() && !r.is_shared()
    }
}

impl Drop for RetainedObj {
    fn drop(&mut self) {
        let _ = unsafe { Obj::from_word(self.0 as u64) };
    }
}

static BRANCH_REGISTRY: LazyLock<Mutex<FxHashMap<(usize, bool), (RetainedObj, Arc<EnvBranch>)>>> =
    LazyLock::new(|| Mutex::new(FxHashMap::default()));

fn is_empty_const_map(const_map: Ref<'_>) -> bool {
    // ConstMap { map₁ : ImportedConsts ConstantInfo, map₂ : PHashMap Name ConstantInfo }
    let map1 = const_map.field(0);
    let tree = map1.field(1);
    let imported_empty = !tree.is_scalar()
        && tree.obj_tag() == 1 // ImportedTree.merged
        && tree.field(1).is_scalar() // entry? == none
        && tree.field(2).array_size() == 0; // children == #[]
    if !imported_empty {
        return false;
    }
    let map2 = const_map.field(1);
    // PersistentHashMap is a 1-field structure (`root : Node`) — erased to `Node`!
    // Node.entries = tag 0, field 0 = Array Entry, where Entry.null = scalar 0.
    if map2.is_scalar() || map2.obj_tag() != 0 {
        return false;
    }
    let entries = map2.field(0);
    let sz = entries.array_size();
    for i in 0..sz {
        if !entries.array_get(i).is_scalar() {
            return false;
        }
    }
    true
}

fn env_quot_init(kenv: Ref<'_>) -> bool {
    unsafe { lean_environment_quot_init(kenv.to_owned().into_raw()) != 0 }
}

fn elab_env_to_kernel_env(env: Obj) -> Obj {
    unsafe { Obj::from_word(lean_elab_environment_to_kernel_env(env.into_raw()) as u64) }
}

fn elab_env_update_base(env: Obj, new_kenv: Obj) -> Obj {
    unsafe { Obj::from_word(lean_elab_environment_update_base_after_kernel_add(env.into_raw(), new_kenv.into_raw()) as u64) }
}

fn mk_bvar(idx: usize) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_bvar(nat_obj(idx).into_raw()) as u64) }
}

fn mk_fvar(id: Obj) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_fvar(id.into_raw()) as u64) }
}

fn mk_sort(u: Obj) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_sort(u.into_raw()) as u64) }
}

fn mk_const(n: Obj, us: Obj) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_const(n.into_raw(), us.into_raw()) as u64) }
}

fn mk_app(f: Obj, a: Obj) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_app(f.into_raw(), a.into_raw()) as u64) }
}

fn mk_lambda(n: Obj, d: Obj, b: Obj, bi: u8) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_lambda(n.into_raw(), d.into_raw(), b.into_raw(), bi) as u64) }
}

fn mk_forall(n: Obj, d: Obj, b: Obj, bi: u8) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_forall(n.into_raw(), d.into_raw(), b.into_raw(), bi) as u64) }
}

fn mk_let(n: Obj, t: Obj, v: Obj, b: Obj, nondep: bool) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_let(n.into_raw(), t.into_raw(), v.into_raw(), b.into_raw(), nondep as u8) as u64) }
}

fn mk_lit(lit: Obj) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_lit(lit.into_raw()) as u64) }
}

fn mk_proj(s: Obj, idx: usize, e: Obj) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_proj(s.into_raw(), nat_obj(idx).into_raw(), e.into_raw()) as u64) }
}

fn lookup_branch(kenv: Ref<'_>) -> Result<Arc<EnvBranch>, DKernelError> {
    let const_map = kenv.field(0);
    let quot_init = env_quot_init(kenv);
    let key = (const_map.addr(), quot_init);
    {
        let reg = BRANCH_REGISTRY.lock().unwrap();
        if let Some((_, branch)) = reg.get(&key) {
            return Ok(Arc::clone(branch));
        }
    }
    if !quot_init && is_empty_const_map(const_map) {
        return Ok(EnvBranch::empty());
    }
    Err(DKernelError::Other(
        "standalone kernel cannot operate on an environment not built from an empty checked prefix".into(),
    ))
}

fn register_branch(kenv: Ref<'_>, branch: Arc<EnvBranch>) {
    let const_map = kenv.field(0);
    let quot_init = env_quot_init(kenv);
    let key = (const_map.addr(), quot_init);
    let mut reg = BRANCH_REGISTRY.lock().unwrap();
    if reg.len() > 64 {
        reg.retain(|_, (obj, _)| !obj.is_only_owner());
    }
    reg.insert(key, (RetainedObj::from_ref(const_map), branch));
}

// ============================================================================
// CancelToken live mirroring (per-request `Arc<AtomicBool>`)
// ============================================================================

static NEXT_CANCEL_ID: AtomicU64 = AtomicU64::new(1);
static CANCEL_WATCHERS: LazyLock<Mutex<FxHashMap<u64, Weak<AtomicBool>>>> =
    LazyLock::new(|| Mutex::new(FxHashMap::default()));

struct CancelGuard {
    req_id: Option<u64>,
    _watcher_task: Option<Obj>,
}

impl Drop for CancelGuard {
    fn drop(&mut self) {
        if let Some(id) = self.req_id {
            CANCEL_WATCHERS.lock().unwrap().remove(&id);
        }
    }
}

unsafe extern "C" fn cancel_listener_cb(req_id_box: O, _opt_unit: O) -> O {
    let req_id = unsafe { Ref::from_word(req_id_box as u64) }.unbox() as u64;
    if let Some(flag) = CANCEL_WATCHERS
        .lock()
        .unwrap()
        .get(&req_id)
        .and_then(Weak::upgrade)
    {
        flag.store(true, Ordering::Release);
    }
    signal_worker_cancel(req_id);
    bx(0)
}

fn arm_cancel_token(cancel_tk_opt: Ref<'_>) -> (u64, Arc<AtomicBool>, CancelGuard) {
    if cancel_tk_opt.is_scalar() {
        return (0, Arc::new(AtomicBool::new(false)), CancelGuard { req_id: None, _watcher_task: None });
    }
    let tk = cancel_tk_opt.field(0);
    // CancelToken { promise : IO.Promise Unit, setRef : IO.Ref Bool }
    let set_ref = tk.field(1);
    let is_set_obj = unsafe { Obj::from_word(lean_st_ref_get(set_ref.addr() as O) as u64) };
    let already_set = is_set_obj.borrow().unbox() != 0;
    let cancel = Arc::new(AtomicBool::new(already_set));
    if already_set {
        return (0, cancel, CancelGuard { req_id: None, _watcher_task: None });
    }
    let req_id = NEXT_CANCEL_ID.fetch_add(1, Ordering::Relaxed);
    CANCEL_WATCHERS.lock().unwrap().insert(req_id, Arc::downgrade(&cancel));
    let promise = tk.field(0);
    let task = unsafe { Obj::from_word(lean_io_promise_result_opt(promise.addr() as O) as u64) };
    let id_obj = Obj::scalar(req_id as usize);
    let closure = Obj::closure_from_ptr(cancel_listener_cb as *const () as usize, 2, 1, |_| id_obj.borrow().to_owned());
    let mapped = unsafe {
        Obj::from_word(lean_task_map_core(
            closure.into_raw(),
            task.into_raw(),
            0,
            1, // sync: fires inline on promise resolution without waiting for a worker slot
            0,
        ) as u64)
    };
    (req_id, cancel, CancelGuard { req_id: Some(req_id), _watcher_task: Some(mapped) })
}

// ============================================================================
// Lean <-> DTO conversion (caller thread only)
// ============================================================================

fn lean_to_dname(n: Ref<'_>) -> Arc<DName> {
    if n.is_scalar() {
        return DName::root();
    }
    let p = lean_to_dname(n.field(0));
    if n.obj_tag() == 1 {
        Arc::new(DName::Str(p, Arc::from(n.field(1).str())))
    } else {
        let num = lean_nat_to_biguint(n.field(1));
        Arc::new(DName::Num(p, num))
    }
}

fn lean_nat_to_biguint(n: Ref<'_>) -> BigUint {
    if n.is_scalar() {
        BigUint::from(n.unbox())
    } else {
        n.big_number()
            .and_then(|bi| bi.to_biguint())
            .unwrap_or_default()
    }
}

fn lean_to_dlevel(l: Ref<'_>, decl_name: Option<&Arc<DName>>) -> Result<Arc<DLevel>, DKernelError> {
    if l.is_scalar() {
        return Ok(Arc::new(DLevel::Zero));
    }
    match l.obj_tag() as u8 {
        LVL_ZERO => Ok(Arc::new(DLevel::Zero)),
        LVL_SUCC => Ok(Arc::new(DLevel::Succ(lean_to_dlevel(l.field(0), decl_name)?))),
        LVL_MAX => Ok(Arc::new(DLevel::Max(
            lean_to_dlevel(l.field(0), decl_name)?,
            lean_to_dlevel(l.field(1), decl_name)?,
        ))),
        LVL_IMAX => Ok(Arc::new(DLevel::IMax(
            lean_to_dlevel(l.field(0), decl_name)?,
            lean_to_dlevel(l.field(1), decl_name)?,
        ))),
        LVL_PARAM => Ok(Arc::new(DLevel::Param(lean_to_dname(l.field(0))))),
        LVL_MVAR => Err(DKernelError::Other("universe level contains metavariables".into())),
        _ => Err(DKernelError::Other("invalid Lean.Level constructor".into())),
    }
}

fn lean_list_to_dnames(mut l: Ref<'_>) -> Vec<Arc<DName>> {
    let mut out = Vec::new();
    while !l.is_scalar() {
        out.push(lean_to_dname(l.field(0)));
        l = l.field(1);
    }
    out
}

fn lean_list_to_dlevels(mut l: Ref<'_>, decl_name: Option<&Arc<DName>>) -> Result<Vec<Arc<DLevel>>, DKernelError> {
    let mut out = Vec::new();
    while !l.is_scalar() {
        out.push(lean_to_dlevel(l.field(0), decl_name)?);
        l = l.field(1);
    }
    Ok(out)
}

/// Convert a Lean `Expr` to `DExpr`.
/// If `fvar_to_bvar` is `None` (declaration checking), any `fvar` or `mvar` yields the exact
/// `DeclHasFVars` / `DeclHasMVars` error.
/// If `fvar_to_bvar` is `Some((map, depth))` (query checking), known `fvar`s are bound to de Bruijn
/// index `depth + offset`, while loose bvars, unknown fvars, or mvars are rejected.
fn lean_to_dexpr(
    e: Ref<'_>,
    decl_name: Option<&Arc<DName>>,
    fvar_map: Option<&FxHashMap<Arc<DName>, u32>>,
    depth: u32,
    memo: &mut FxHashMap<(usize, u32), Arc<DExpr>>,
) -> Result<Arc<DExpr>, DKernelError> {
    if e.is_shared() {
        if let Some(hit) = memo.get(&(e.addr(), depth)) {
            return Ok(Arc::clone(hit));
        }
    }
    let res = match e.obj_tag() as u8 {
        EXPR_BVAR => {
            let idx = e.field(0);
            if !idx.is_scalar() || idx.unbox() > u32::MAX as usize {
                return Err(DKernelError::Other("bound variable index out of range".into()));
            }
            let v = idx.unbox() as u32;
            if fvar_map.is_some() && v >= depth {
                return Err(DKernelError::Other("query term contains loose bound variables".into()));
            }
            Arc::new(DExpr::BVar(v))
        }
        EXPR_FVAR => {
            let fid = lean_to_dname(e.field(0));
            if let Some(map) = fvar_map {
                if let Some(&pos) = map.get(&fid) {
                    // `pos` is 0 for innermost local, `n-1` for outermost local; under `depth` binders:
                    Arc::new(DExpr::BVar(depth + pos))
                } else {
                    return Err(DKernelError::Other(format!("unknown local variable in query")));
                }
            } else {
                let dn = decl_name.cloned().unwrap_or_else(DName::root);
                return Err(DKernelError::DeclHasFVars {
                    name: dn,
                    expr: Arc::new(DExpr::Const(fid, Vec::new())),
                });
            }
        }
        EXPR_MVAR => {
            let mid = lean_to_dname(e.field(0));
            if fvar_map.is_some() {
                return Err(DKernelError::Other("query term contains metavariables".into()));
            }
            let dn = decl_name.cloned().unwrap_or_else(DName::root);
            return Err(DKernelError::DeclHasMVars {
                name: dn,
                expr: Arc::new(DExpr::Const(mid, Vec::new())),
            });
        }
        EXPR_SORT => {
            let u = lean_to_dlevel(e.field(0), decl_name)?;
            Arc::new(DExpr::Sort(u))
        }
        EXPR_CONST => {
            let cn = lean_to_dname(e.field(0));
            let us = lean_list_to_dlevels(e.field(1), decl_name)?;
            Arc::new(DExpr::Const(cn, us))
        }
        EXPR_APP => {
            let f = lean_to_dexpr(e.field(0), decl_name, fvar_map, depth, memo)?;
            let a = lean_to_dexpr(e.field(1), decl_name, fvar_map, depth, memo)?;
            Arc::new(DExpr::App(f, a))
        }
        EXPR_LAM => {
            let bn = lean_to_dname(e.field(0));
            let bi = e.scalar_field::<u8>(3, 8);
            let d = lean_to_dexpr(e.field(1), decl_name, fvar_map, depth, memo)?;
            let b = lean_to_dexpr(e.field(2), decl_name, fvar_map, depth + 1, memo)?;
            Arc::new(DExpr::Lam(bn, bi, d, b))
        }
        EXPR_FORALL => {
            let bn = lean_to_dname(e.field(0));
            let bi = e.scalar_field::<u8>(3, 8);
            let d = lean_to_dexpr(e.field(1), decl_name, fvar_map, depth, memo)?;
            let b = lean_to_dexpr(e.field(2), decl_name, fvar_map, depth + 1, memo)?;
            Arc::new(DExpr::Pi(bn, bi, d, b))
        }
        EXPR_LET => {
            let bn = lean_to_dname(e.field(0));
            let nondep = e.scalar_field::<u8>(4, 8) != 0;
            let t = lean_to_dexpr(e.field(1), decl_name, fvar_map, depth, memo)?;
            let v = lean_to_dexpr(e.field(2), decl_name, fvar_map, depth, memo)?;
            let b = lean_to_dexpr(e.field(3), decl_name, fvar_map, depth + 1, memo)?;
            Arc::new(DExpr::Let(bn, t, v, b, nondep))
        }
        EXPR_LIT => {
            let lit = e.field(0);
            if lit.obj_tag() == 0 {
                Arc::new(DExpr::Nat(lean_nat_to_biguint(lit.field(0))))
            } else {
                Arc::new(DExpr::Str(Arc::from(lit.field(0).str())))
            }
        }
        EXPR_MDATA => {
            // The kernel ignores MData wrappers.
            return lean_to_dexpr(e.field(1), decl_name, fvar_map, depth, memo);
        }
        EXPR_PROJ => {
            let sn = lean_to_dname(e.field(0));
            let idx = e.field(1);
            if !idx.is_scalar() || idx.unbox() > u32::MAX as usize {
                return Err(DKernelError::Other("invalid projection index".into()));
            }
            let inner = lean_to_dexpr(e.field(2), decl_name, fvar_map, depth, memo)?;
            Arc::new(DExpr::Proj(sn, idx.unbox() as u32, inner))
        }
        _ => return Err(DKernelError::Other("invalid Lean.Expr constructor".into())),
    };
    if e.is_shared() {
        memo.insert((e.addr(), depth), Arc::clone(&res));
    }
    Ok(res)
}

fn lean_hints_to_dhints(h: Ref<'_>) -> DHints {
    if h.is_scalar() {
        if h.unbox() == 0 { DHints::Opaque } else { DHints::Abbrev }
    } else {
        DHints::Regular(h.scalar_field::<u32>(0, 0))
    }
}

fn lean_safety_to_dsafety(s: u8) -> DSafety {
    match s {
        0 => DSafety::Unsafe,
        1 => DSafety::Safe,
        _ => DSafety::Partial,
    }
}

fn count_pi_binders(e: &DExpr) -> u32 {
    let mut cur = e;
    let mut n = 0u32;
    while let DExpr::Pi(_, _, _, b) = cur {
        n += 1;
        cur = b;
    }
    n
}

fn lean_cval_to_dsig(cval: Ref<'_>) -> Result<DSignature, DKernelError> {
    let name = lean_to_dname(cval.field(0));
    let params = lean_list_to_dnames(cval.field(1));
    let mut memo = FxHashMap::default();
    let ty = lean_to_dexpr(cval.field(2), Some(&name), None, 0, &mut memo)?;
    Ok(DSignature { name, params, ty })
}

fn lean_decl_to_ddecl(decl: Ref<'_>) -> Result<DDecl, DKernelError> {
    if decl.is_scalar() {
        // Declaration.quotDecl = tag 4 (0 fields -> scalar 4)
        return Ok(DDecl::Quot);
    }
    match decl.obj_tag() {
        0 => {
            // axiomDecl (val : AxiomVal { toConstantVal, isUnsafe })
            let val = decl.field(0);
            let sig = lean_cval_to_dsig(val.field(0))?;
            let unsafe_ = val.scalar_field::<u8>(1, 0) != 0;
            Ok(DDecl::Axiom { sig, unsafe_ })
        }
        1 => {
            // defnDecl (val : DefinitionVal { toConstantVal, value, hints, safety, all })
            let val = decl.field(0);
            let sig = lean_cval_to_dsig(val.field(0))?;
            let mut memo = FxHashMap::default();
            let value = lean_to_dexpr(val.field(1), Some(&sig.name), None, 0, &mut memo)?;
            let hints = lean_hints_to_dhints(val.field(2));
            let safety = lean_safety_to_dsafety(val.scalar_field::<u8>(4, 0));
            Ok(DDecl::Definition { sig, value, hints, safety })
        }
        2 => {
            // thmDecl (val : TheoremVal { toConstantVal, value, all })
            let val = decl.field(0);
            let sig = lean_cval_to_dsig(val.field(0))?;
            let mut memo = FxHashMap::default();
            let value = lean_to_dexpr(val.field(1), Some(&sig.name), None, 0, &mut memo)?;
            Ok(DDecl::Theorem { sig, value })
        }
        3 => {
            // opaqueDecl (val : OpaqueVal { toConstantVal, value, isUnsafe, all })
            let val = decl.field(0);
            let sig = lean_cval_to_dsig(val.field(0))?;
            let mut memo = FxHashMap::default();
            let value = lean_to_dexpr(val.field(1), Some(&sig.name), None, 0, &mut memo)?;
            let unsafe_ = val.scalar_field::<u8>(3, 0) != 0;
            Ok(DDecl::Opaque { sig, value, unsafe_ })
        }
        4 => Ok(DDecl::Quot),
        5 => {
            // mutualDefnDecl (defns : List DefinitionVal)
            let mut cur = decl.field(0);
            let mut defs = Vec::new();
            let mut safety = None;
            while !cur.is_scalar() {
                let val = cur.field(0);
                let sig = lean_cval_to_dsig(val.field(0))?;
                let mut memo = FxHashMap::default();
                let value = lean_to_dexpr(val.field(1), Some(&sig.name), None, 0, &mut memo)?;
                let hints = lean_hints_to_dhints(val.field(2));
                let s = lean_safety_to_dsafety(val.scalar_field::<u8>(4, 0));
                if let Some(prev) = safety {
                    if prev != s {
                        return Err(DKernelError::Other(
                            "invalid mutual definition, declarations must have the same safety annotation".into(),
                        ));
                    }
                } else {
                    safety = Some(s);
                }
                defs.push(DMutualDef { sig, value, hints });
                cur = cur.field(1);
            }
            let Some(safety) = safety else {
                return Err(DKernelError::Other("empty mutual definition".into()));
            };
            if safety == DSafety::Safe {
                return Err(DKernelError::Other("invalid mutual definition, must be unsafe or partial".into()));
            }
            Ok(DDecl::MutualDefinitions { defs, safety })
        }
        6 => {
            // inductDecl (lparams : List Name) (nparams : Nat) (types : List InductiveType) (isUnsafe : Bool)
            let lparams = lean_list_to_dnames(decl.field(0));
            let np = decl.field(1);
            if !np.is_scalar() || np.unbox() > u32::MAX as usize {
                return Err(DKernelError::Other("inductive parameter count out of range".into()));
            }
            let nparams = np.unbox() as u32;
            let unsafe_ = decl.scalar_field::<u8>(3, 0) != 0;
            let mut types = Vec::new();
            let mut cur_t = decl.field(2);
            while !cur_t.is_scalar() {
                let it = cur_t.field(0);
                let tname = lean_to_dname(it.field(0));
                let mut memo = FxHashMap::default();
                let tty = lean_to_dexpr(it.field(1), Some(&tname), None, 0, &mut memo)?;
                let total_pi = count_pi_binders(&tty);
                let indices = total_pi.saturating_sub(nparams);
                let mut ctors = Vec::new();
                let mut cur_c = it.field(2);
                while !cur_c.is_scalar() {
                    let ct = cur_c.field(0);
                    let cname = lean_to_dname(ct.field(0));
                    let mut cmemo = FxHashMap::default();
                    let cty = lean_to_dexpr(ct.field(1), Some(&cname), None, 0, &mut cmemo)?;
                    let c_pi = count_pi_binders(&cty);
                    let fields = c_pi.saturating_sub(nparams);
                    ctors.push(DCtor { name: cname, ty: cty, fields });
                    cur_c = cur_c.field(1);
                }
                types.push(DInductive { name: tname, ty: tty, indices, ctors });
                cur_t = cur_t.field(1);
            }
            Ok(DDecl::Inductive { lparams, nparams, types, unsafe_ })
        }
        _ => Err(DKernelError::Other("invalid Lean.Declaration constructor".into())),
    }
}

fn dname_to_lean(n: &DName) -> Obj {
    match n {
        DName::Anon => Obj::scalar(0),
        DName::Str(p, s) => {
            let lp = dname_to_lean(p);
            unsafe { Obj::from_word(lean_name_mk_string(lp.into_raw(), Obj::string(s).into_raw()) as u64) }
        }
        DName::Num(p, num) => {
            let lp = dname_to_lean(p);
            let ln = biguint_to_lean_nat(num);
            unsafe { Obj::from_word(lean_name_mk_numeral(lp.into_raw(), ln.into_raw()) as u64) }
        }
    }
}

fn nat_obj(n: usize) -> Obj {
    if n <= (usize::MAX >> 1) {
        Obj::scalar(n)
    } else {
        Obj::big_int(num_bigint::BigInt::from(n))
    }
}

fn biguint_to_lean_nat(n: &BigUint) -> Obj {
    if let Some(v) = n.to_usize() {
        nat_obj(v)
    } else {
        Obj::big_int(num_bigint::BigInt::from(n.clone()))
    }
}

fn dnames_to_lean_list(ns: &[Arc<DName>]) -> Obj {
    let mut acc = Obj::scalar(0);
    for n in ns.iter().rev() {
        acc = Obj::ctor(1, [dname_to_lean(n), acc], 0);
    }
    acc
}

fn dlevel_to_lean(l: &DLevel) -> Obj {
    match l {
        DLevel::Zero => unsafe { Obj::from_word(lean_level_mk_zero(bx(0)) as u64) },
        DLevel::Succ(u) => {
            let lu = dlevel_to_lean(u);
            unsafe { Obj::from_word(lean_level_mk_succ(lu.into_raw()) as u64) }
        }
        DLevel::Max(a, b) => {
            let la = dlevel_to_lean(a);
            let lb = dlevel_to_lean(b);
            unsafe { Obj::from_word(lean_level_mk_max(la.into_raw(), lb.into_raw()) as u64) }
        }
        DLevel::IMax(a, b) => {
            let la = dlevel_to_lean(a);
            let lb = dlevel_to_lean(b);
            unsafe { Obj::from_word(lean_level_mk_imax(la.into_raw(), lb.into_raw()) as u64) }
        }
        DLevel::Param(p) => {
            let lp = dname_to_lean(p);
            unsafe { Obj::from_word(lean_level_mk_param(lp.into_raw()) as u64) }
        }
    }
}

fn dlevels_to_lean_list(ls: &[Arc<DLevel>]) -> Obj {
    let mut acc = Obj::scalar(0);
    for l in ls.iter().rev() {
        acc = Obj::ctor(1, [dlevel_to_lean(l), acc], 0);
    }
    acc
}

fn dexpr_to_lean(e: &DExpr, free_fvars: &FxHashMap<u32, Obj>) -> Obj {
    match e {
        DExpr::BVar(i) => mk_bvar(*i as usize),
        DExpr::Free(i) => {
            if let Some(fv) = free_fvars.get(i) {
                fv.borrow().to_owned()
            } else {
                mk_fvar(dname_to_lean(&DName::Str(DName::root(), Arc::from(format!("_fvar_{i}")))))
            }
        }
        DExpr::Sort(u) => mk_sort(dlevel_to_lean(u)),
        DExpr::Const(n, us) => mk_const(dname_to_lean(n), dlevels_to_lean_list(us)),
        DExpr::App(f, a) => mk_app(dexpr_to_lean(f, free_fvars), dexpr_to_lean(a, free_fvars)),
        DExpr::Lam(bn, bi, d, b) => {
            mk_lambda(dname_to_lean(bn), dexpr_to_lean(d, free_fvars), dexpr_to_lean(b, free_fvars), *bi)
        }
        DExpr::Pi(bn, bi, d, b) => {
            mk_forall(dname_to_lean(bn), dexpr_to_lean(d, free_fvars), dexpr_to_lean(b, free_fvars), *bi)
        }
        DExpr::Let(bn, t, v, b, nondep) => mk_let(
            dname_to_lean(bn),
            dexpr_to_lean(t, free_fvars),
            dexpr_to_lean(v, free_fvars),
            dexpr_to_lean(b, free_fvars),
            *nondep,
        ),
        DExpr::Nat(n) => mk_lit(Obj::ctor(0, [biguint_to_lean_nat(n)], 0)),
        DExpr::Str(s) => mk_lit(Obj::ctor(1, [Obj::string(s)], 0)),
        DExpr::Proj(sn, idx, inner) => mk_proj(dname_to_lean(sn), *idx as usize, dexpr_to_lean(inner, free_fvars)),
    }
}

fn build_lctx_for_error(locals: &[DLocalDecl]) -> (Obj, FxHashMap<u32, Obj>) {
    let mut lctx = unsafe { Obj::from_word(lean_mk_empty_local_ctx(bx(0)) as u64) };
    let mut free_fvars = FxHashMap::default();
    for d in locals {
        let fid_name = dname_to_lean(&DName::Str(DName::root(), Arc::from(format!("_kfvar_{}", d.index))));
        let fvar_expr = mk_fvar(fid_name.borrow().to_owned());
        let user_name = dname_to_lean(&d.name);
        let ty = dexpr_to_lean(&d.ty, &free_fvars);
        lctx = if let Some(v) = &d.value {
            let val = dexpr_to_lean(v, &free_fvars);
            unsafe {
                Obj::from_word(lean_local_ctx_mk_let_decl(
                    lctx.into_raw(),
                    fid_name.into_raw(),
                    user_name.into_raw(),
                    ty.into_raw(),
                    val.into_raw(),
                ) as u64)
            }
        } else {
            unsafe {
                Obj::from_word(lean_local_ctx_mk_local_decl(
                    lctx.into_raw(),
                    fid_name.into_raw(),
                    user_name.into_raw(),
                    ty.into_raw(),
                    0,
                ) as u64)
            }
        };
        free_fvars.insert(d.index, fvar_expr);
    }
    (lctx, free_fvars)
}

fn derror_to_lean_except(env: Ref<'_>, orig_decl: Option<Ref<'_>>, err: DKernelError) -> O {
    let empty_fv = FxHashMap::default();
    let ex = match err {
        DKernelError::UnknownConstant(n) => Obj::ctor(0, [env.to_owned(), dname_to_lean(&n)], 0),
        DKernelError::AlreadyDeclared(n) => Obj::ctor(1, [env.to_owned(), dname_to_lean(&n)], 0),
        DKernelError::DeclTypeMismatch { given_type } => {
            if let Some(d) = orig_decl {
                Obj::ctor(2, [env.to_owned(), d.to_owned(), dexpr_to_lean(&given_type, &empty_fv)], 0)
            } else {
                Obj::ctor(12, [Obj::string("declaration type mismatch")], 0)
            }
        }
        DKernelError::DeclHasMVars { name, expr } => {
            Obj::ctor(3, [env.to_owned(), dname_to_lean(&name), dexpr_to_lean(&expr, &empty_fv)], 0)
        }
        DKernelError::DeclHasFVars { name, expr } => {
            Obj::ctor(4, [env.to_owned(), dname_to_lean(&name), dexpr_to_lean(&expr, &empty_fv)], 0)
        }
        DKernelError::FunExpected { locals, expr } => {
            let (lctx, fvs) = build_lctx_for_error(&locals);
            Obj::ctor(5, [env.to_owned(), lctx, dexpr_to_lean(&expr, &fvs)], 0)
        }
        DKernelError::TypeExpected { locals, expr } => {
            let (lctx, fvs) = build_lctx_for_error(&locals);
            Obj::ctor(6, [env.to_owned(), lctx, dexpr_to_lean(&expr, &fvs)], 0)
        }
        DKernelError::LetTypeMismatch { locals, name, given_type, expected_type } => {
            let (lctx, fvs) = build_lctx_for_error(&locals);
            Obj::ctor(
                7,
                [
                    env.to_owned(),
                    lctx,
                    dname_to_lean(&name),
                    dexpr_to_lean(&given_type, &fvs),
                    dexpr_to_lean(&expected_type, &fvs),
                ],
                0,
            )
        }
        DKernelError::ExprTypeMismatch { locals, expr, expected_type } => {
            let (lctx, fvs) = build_lctx_for_error(&locals);
            Obj::ctor(
                8,
                [
                    env.to_owned(),
                    lctx,
                    dexpr_to_lean(&expr, &fvs),
                    dexpr_to_lean(&expected_type, &fvs),
                ],
                0,
            )
        }
        DKernelError::AppTypeMismatch { locals, app, fn_type, arg_type } => {
            let (lctx, fvs) = build_lctx_for_error(&locals);
            Obj::ctor(
                9,
                [
                    env.to_owned(),
                    lctx,
                    dexpr_to_lean(&app, &fvs),
                    dexpr_to_lean(&fn_type, &fvs),
                    dexpr_to_lean(&arg_type, &fvs),
                ],
                0,
            )
        }
        DKernelError::InvalidProj { locals, proj } => {
            let (lctx, fvs) = build_lctx_for_error(&locals);
            Obj::ctor(10, [env.to_owned(), lctx, dexpr_to_lean(&proj, &fvs)], 0)
        }
        DKernelError::ThmTypeIsNotProp { name, ty } => {
            Obj::ctor(11, [env.to_owned(), dname_to_lean(&name), dexpr_to_lean(&ty, &empty_fv)], 0)
        }
        DKernelError::Other(msg) => Obj::ctor(12, [Obj::string(&msg)], 0),
        DKernelError::DeterministicTimeout => Obj::scalar(13),
        DKernelError::ExcessiveMemory => Obj::scalar(14),
        DKernelError::DeepRecursion => Obj::scalar(15),
        DKernelError::Interrupted => Obj::scalar(16),
    };
    // Except.error = tag 0
    Obj::ctor(0, [ex], 0).into_raw()
}

// ============================================================================
// Duplicate-name enforcement & Lean `Kernel.Environment` updates
// ============================================================================

fn env_contains(kenv: Ref<'_>, name: Ref<'_>) -> bool {
    let r = unsafe {
        Obj::from_word(lean_environment_find(kenv.to_owned().into_raw(), name.to_owned().into_raw()) as u64)
    };
    !r.borrow().is_scalar()
}

fn check_decl_duplicates(kenv: Ref<'_>, decl: Ref<'_>) -> Option<Obj> {
    if decl.is_scalar() {
        // quotDecl: skip if already initialized, otherwise check all 4 names
        if env_quot_init(kenv) {
            return None;
        }
        let q = dname_to_lean(&DName::str(DName::root(), "Quot"));
        for suffix in [None, Some("mk"), Some("lift"), Some("ind")] {
            let n = match suffix {
                None => q.borrow().to_owned(),
                Some(s) => unsafe {
                    Obj::from_word(lean_name_mk_string(q.borrow().to_owned().into_raw(), Obj::string(s).into_raw()) as u64)
                },
            };
            if env_contains(kenv, n.borrow()) {
                return Some(n);
            }
        }
        return None;
    }
    match decl.obj_tag() {
        0..=3 => {
            let name = decl.field(0).field(0).field(0);
            if env_contains(kenv, name) { Some(name.to_owned()) } else { None }
        }
        5 => {
            let mut cur = decl.field(0);
            while !cur.is_scalar() {
                let name = cur.field(0).field(0).field(0);
                if env_contains(kenv, name) {
                    return Some(name.to_owned());
                }
                cur = cur.field(1);
            }
            None
        }
        6 => {
            let mut cur_t = decl.field(2);
            while !cur_t.is_scalar() {
                let it = cur_t.field(0);
                let tname = it.field(0);
                if env_contains(kenv, tname) {
                    return Some(tname.to_owned());
                }
                let rec = unsafe {
                    Obj::from_word(lean_name_mk_string(tname.to_owned().into_raw(), Obj::string("rec").into_raw()) as u64)
                };
                if env_contains(kenv, rec.borrow()) {
                    return Some(rec);
                }
                let mut cur_c = it.field(2);
                while !cur_c.is_scalar() {
                    let cname = cur_c.field(0).field(0);
                    if env_contains(kenv, cname) {
                        return Some(cname.to_owned());
                    }
                    cur_c = cur_c.field(1);
                }
                cur_t = cur_t.field(1);
            }
            None
        }
        _ => None,
    }
}

fn env_add_cinfo(kenv: Obj, cinfo: Obj) -> Obj {
    unsafe { Obj::from_word(lean_environment_add(kenv.into_raw(), cinfo.into_raw()) as u64) }
}

fn add_quot_to_lean_env(mut kenv: Obj) -> Obj {
    let empty_fv = FxHashMap::default();
    let root = DName::root();
    let u_name = DName::str(Arc::clone(&root), "u");
    let v_name = DName::str(Arc::clone(&root), "v");
    let eq_name = DName::str(Arc::clone(&root), "Eq");
    let quot_name = DName::str(Arc::clone(&root), "Quot");
    let quot_mk = DName::str(Arc::clone(&quot_name), "mk");
    let quot_lift = DName::str(Arc::clone(&quot_name), "lift");
    let quot_ind = DName::str(Arc::clone(&quot_name), "ind");

    let u = Arc::new(DLevel::Param(Arc::clone(&u_name)));
    let v = Arc::new(DLevel::Param(Arc::clone(&v_name)));
    let sort_u = Arc::new(DExpr::Sort(Arc::clone(&u)));
    let sort_v = Arc::new(DExpr::Sort(Arc::clone(&v)));
    let prop = Arc::new(DExpr::Sort(Arc::new(DLevel::Zero)));
    let a_nm = DName::str(Arc::clone(&root), "α");
    let b_nm = DName::str(Arc::clone(&root), "β");
    let r_nm = DName::str(Arc::clone(&root), "r");
    let x_nm = DName::str(Arc::clone(&root), "a");
    let y_nm = DName::str(Arc::clone(&root), "b");
    let f_nm = DName::str(Arc::clone(&root), "f");
    let q_nm = DName::str(Arc::clone(&root), "q");
    let mk_nm = DName::str(Arc::clone(&root), "mk");
    let anon = Arc::clone(&root);

    let bvar = |i: u32| Arc::new(DExpr::BVar(i));
    let app = |f: Arc<DExpr>, a: Arc<DExpr>| Arc::new(DExpr::App(f, a));
    let pi = |n: &Arc<DName>, bi: u8, d: Arc<DExpr>, b: Arc<DExpr>| {
        Arc::new(DExpr::Pi(Arc::clone(n), bi, d, b))
    };
    let arrow = |d: Arc<DExpr>, b: Arc<DExpr>| pi(&anon, 0, d, b);
    let r_ty = arrow(bvar(0), arrow(bvar(1), Arc::clone(&prop)));
    let quot_u = Arc::new(DExpr::Const(Arc::clone(&quot_name), vec![Arc::clone(&u)]));
    let quot_mk_u = Arc::new(DExpr::Const(Arc::clone(&quot_mk), vec![Arc::clone(&u)]));
    let eq_v = Arc::new(DExpr::Const(eq_name, vec![Arc::clone(&v)]));

    let ty_quot = pi(&a_nm, 1, Arc::clone(&sort_u), pi(&r_nm, 0, Arc::clone(&r_ty), Arc::clone(&sort_u)));
    let ty_mk = pi(
        &a_nm,
        1,
        Arc::clone(&sort_u),
        pi(&r_nm, 0, Arc::clone(&r_ty), pi(&x_nm, 0, bvar(1), app(app(Arc::clone(&quot_u), bvar(2)), bvar(1)))),
    );
    let sanity = pi(
        &x_nm,
        0,
        bvar(3),
        pi(
            &y_nm,
            0,
            bvar(4),
            arrow(
                app(app(bvar(4), bvar(1)), bvar(0)),
                app(app(app(eq_v, bvar(4)), app(bvar(3), bvar(2))), app(bvar(3), bvar(1))),
            ),
        ),
    );
    let ty_lift = pi(
        &a_nm,
        1,
        Arc::clone(&sort_u),
        pi(
            &r_nm,
            1,
            Arc::clone(&r_ty),
            pi(
                &b_nm,
                1,
                Arc::clone(&sort_v),
                pi(&f_nm, 0, arrow(bvar(2), bvar(2)), arrow(sanity, arrow(app(app(Arc::clone(&quot_u), bvar(4)), bvar(3)), bvar(3)))),
            ),
        ),
    );
    let mk_ty = pi(&x_nm, 0, bvar(2), app(bvar(1), app(app(app(quot_mk_u, bvar(3)), bvar(2)), bvar(0))));
    let body_ind = pi(&q_nm, 0, app(app(Arc::clone(&quot_u), bvar(3)), bvar(2)), app(bvar(2), bvar(0)));
    let ty_ind = pi(
        &a_nm,
        1,
        sort_u,
        pi(&r_nm, 1, r_ty, pi(&b_nm, 1, arrow(app(app(quot_u, bvar(1)), bvar(0)), prop), pi(&mk_nm, 0, mk_ty, body_ind))),
    );

    let items: [(Arc<DName>, Vec<Arc<DName>>, Arc<DExpr>, u8); 4] = [
        (quot_name, vec![Arc::clone(&u_name)], ty_quot, 0),
        (quot_mk, vec![Arc::clone(&u_name)], ty_mk, 1),
        (quot_lift, vec![Arc::clone(&u_name), v_name], ty_lift, 2),
        (quot_ind, vec![u_name], ty_ind, 3),
    ];
    for (name, lps, ty, kind) in items {
        let qv = unsafe {
            Obj::from_word(lean_mk_quot_val(
                dname_to_lean(&name).into_raw(),
                dnames_to_lean_list(&lps).into_raw(),
                dexpr_to_lean(&ty, &empty_fv).into_raw(),
                kind,
            ) as u64)
        };
        // ConstantInfo.quotInfo = tag 4
        kenv = env_add_cinfo(kenv, Obj::ctor(4, [qv], 0));
    }
    unsafe { Obj::from_word(lean_environment_mark_quot_init(kenv.into_raw()) as u64) }
}

fn add_induct_result_to_lean_env(mut kenv: Obj, res: DInductResult) -> Obj {
    let empty_fv = FxHashMap::default();
    for ind in res.inductives {
        let iv = unsafe {
            Obj::from_word(lean_mk_inductive_val(
                dname_to_lean(&ind.name).into_raw(),
                dnames_to_lean_list(&ind.lparams).into_raw(),
                dexpr_to_lean(&ind.ty, &empty_fv).into_raw(),
                nat_obj(ind.nparams).into_raw(),
                nat_obj(ind.nindices).into_raw(),
                dnames_to_lean_list(&ind.all).into_raw(),
                dnames_to_lean_list(&ind.ctors).into_raw(),
                nat_obj(ind.num_nested).into_raw(),
                ind.is_rec as u8,
                ind.is_unsafe as u8,
                ind.is_reflexive as u8,
            ) as u64)
        };
        // ConstantInfo.inductInfo = tag 5
        kenv = env_add_cinfo(kenv, Obj::ctor(5, [iv], 0));
    }
    for c in res.constructors {
        let cv = unsafe {
            Obj::from_word(lean_mk_constructor_val(
                dname_to_lean(&c.name).into_raw(),
                dnames_to_lean_list(&c.lparams).into_raw(),
                dexpr_to_lean(&c.ty, &empty_fv).into_raw(),
                dname_to_lean(&c.induct).into_raw(),
                nat_obj(c.cidx).into_raw(),
                nat_obj(c.nparams).into_raw(),
                nat_obj(c.nfields).into_raw(),
                c.is_unsafe as u8,
            ) as u64)
        };
        // ConstantInfo.ctorInfo = tag 6
        kenv = env_add_cinfo(kenv, Obj::ctor(6, [cv], 0));
    }
    for r in res.recursors {
        let mut rules_list = Obj::scalar(0);
        for rule in r.rules.iter().rev() {
            // RecursorRule { ctor : Name, nfields : Nat, rhs : Expr }
            let rr = Obj::ctor(
                0,
                [
                    dname_to_lean(&rule.ctor),
                    nat_obj(rule.nfields),
                    dexpr_to_lean(&rule.rhs, &empty_fv),
                ],
                0,
            );
            rules_list = Obj::ctor(1, [rr, rules_list], 0);
        }
        let rv = unsafe {
            Obj::from_word(lean_mk_recursor_val(
                dname_to_lean(&r.name).into_raw(),
                dnames_to_lean_list(&r.lparams).into_raw(),
                dexpr_to_lean(&r.ty, &empty_fv).into_raw(),
                dnames_to_lean_list(&r.all).into_raw(),
                nat_obj(r.nparams).into_raw(),
                nat_obj(r.nindices).into_raw(),
                nat_obj(r.nmotives).into_raw(),
                nat_obj(r.nminors).into_raw(),
                rules_list.into_raw(),
                r.k as u8,
                r.is_unsafe as u8,
            ) as u64)
        };
        // ConstantInfo.recInfo = tag 7
        kenv = env_add_cinfo(kenv, Obj::ctor(7, [rv], 0));
    }
    kenv
}

fn install_decl_in_lean_env(mut kenv: Obj, decl: Ref<'_>, induct_res: Option<DInductResult>) -> Obj {
    if decl.is_scalar() {
        return add_quot_to_lean_env(kenv);
    }
    match decl.obj_tag() {
        0 => env_add_cinfo(kenv, Obj::ctor(0, [decl.field(0).to_owned()], 0)), // axiomInfo
        1 => env_add_cinfo(kenv, Obj::ctor(1, [decl.field(0).to_owned()], 0)), // defnInfo
        2 => env_add_cinfo(kenv, Obj::ctor(2, [decl.field(0).to_owned()], 0)), // thmInfo
        3 => env_add_cinfo(kenv, Obj::ctor(3, [decl.field(0).to_owned()], 0)), // opaqueInfo
        4 => add_quot_to_lean_env(kenv),
        5 => {
            let mut cur = decl.field(0);
            while !cur.is_scalar() {
                kenv = env_add_cinfo(kenv, Obj::ctor(1, [cur.field(0).to_owned()], 0));
                cur = cur.field(1);
            }
            kenv
        }
        6 => {
            if let Some(res) = induct_res {
                add_induct_result_to_lean_env(kenv, res)
            } else {
                kenv
            }
        }
        _ => kenv,
    }
}

// ============================================================================
// Checked / Unchecked add entry points
// ============================================================================

fn add_decl_core(
    kenv: Obj,
    max_heartbeats: usize,
    max_rec_depth: usize,
    decl: Ref<'_>,
    cancel_tk_opt: Ref<'_>,
    check: bool,
) -> Result<Obj, O> {
    // Stock `quotDecl` is idempotent if `quotInit` is already set.
    if decl.is_scalar() && env_quot_init(kenv.borrow()) {
        return Ok(kenv);
    }
    if let Some(dup_name) = check_decl_duplicates(kenv.borrow(), decl) {
        let ex = Obj::ctor(1, [kenv, dup_name], 0);
        return Err(Obj::ctor(0, [ex], 0).into_raw());
    }
    let branch = match lookup_branch(kenv.borrow()) {
        Ok(b) => b,
        Err(e) => return Err(derror_to_lean_except(kenv.borrow(), Some(decl), e)),
    };
    let ddecl = match lean_decl_to_ddecl(decl) {
        Ok(d) => d,
        Err(e) => return Err(derror_to_lean_except(kenv.borrow(), Some(decl), e)),
    };

    // Unchecked additions (except Inductive, which still needs kernel recursor generation)
    // record a provisional step without mutating the live checked `Input`.
    // Note: unlike stock Lean (which inserts unchecked declarations directly without checking them),
    // any subsequent checked kernel call on this branch replays provisional steps through `Input`,
    // so an ill-typed unchecked declaration succeeds here and surfaces as an error on that later call.
    if !check && !matches!(ddecl, DDecl::Inductive { .. }) {
        let new_branch = EnvBranch::extend(branch, ddecl, false);
        let new_kenv = install_decl_in_lean_env(kenv, decl, None);
        register_branch(new_kenv.borrow(), new_branch);
        return Ok(new_kenv);
    }

    let (req_id, cancel, _cancel_guard) = arm_cancel_token(cancel_tk_opt);
    let limits = LimitsSpec {
        heartbeats: max_heartbeats as u64,
        max_rec_depth: u32::try_from(max_rec_depth).unwrap_or(u32::MAX),
    };
    match run_request(Request::AddDecl { branch, decl: ddecl, limits, req_id, cancel }) {
        Reply::Added { new_branch, induct } => {
            let new_kenv = install_decl_in_lean_env(kenv, decl, induct);
            register_branch(new_kenv.borrow(), new_branch);
            Ok(new_kenv)
        }
        Reply::Err(e) => Err(derror_to_lean_except(kenv.borrow(), Some(decl), e)),
        _ => unreachable!(),
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_add_decl(
    env_raw: O,
    max_heartbeats: usize,
    max_rec_depth: usize,
    decl_raw: O,
    cancel_tk_raw: O,
) -> O {
    let kenv = unsafe { Obj::from_word(env_raw as u64) };
    let decl = unsafe { Ref::from_word(decl_raw as u64) };
    let cancel_tk = unsafe { Ref::from_word(cancel_tk_raw as u64) };
    match add_decl_core(kenv, max_heartbeats, max_rec_depth, decl, cancel_tk, true) {
        Ok(new_kenv) => Obj::ctor(1, [new_kenv], 0).into_raw(),
        Err(err_except) => err_except,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_add_decl_without_checking(env_raw: O, decl_raw: O) -> O {
    let kenv = unsafe { Obj::from_word(env_raw as u64) };
    let decl = unsafe { Ref::from_word(decl_raw as u64) };
    match add_decl_core(kenv, 0, 0, decl, Ref::scalar(0), false) {
        Ok(new_kenv) => Obj::ctor(1, [new_kenv], 0).into_raw(),
        Err(err_except) => err_except,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_elab_add_decl(
    env_raw: O,
    max_heartbeats: usize,
    max_rec_depth: usize,
    decl_raw: O,
    cancel_tk_raw: O,
) -> O {
    let env = unsafe { Obj::from_word(env_raw as u64) };
    let decl = unsafe { Ref::from_word(decl_raw as u64) };
    let cancel_tk = unsafe { Ref::from_word(cancel_tk_raw as u64) };
    // Resolve `toKernelEnv` (including any pending Lean tasks) before entering the session lock.
    let kenv = elab_env_to_kernel_env(env.borrow().to_owned());
    match add_decl_core(kenv, max_heartbeats, max_rec_depth, decl, cancel_tk, true) {
        Ok(new_kenv) => {
            let new_env = elab_env_update_base(env, new_kenv);
            Obj::ctor(1, [new_env], 0).into_raw()
        }
        Err(err_except) => err_except,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_elab_add_decl_without_checking(env_raw: O, decl_raw: O) -> O {
    let env = unsafe { Obj::from_word(env_raw as u64) };
    let decl = unsafe { Ref::from_word(decl_raw as u64) };
    let kenv = elab_env_to_kernel_env(env.borrow().to_owned());
    match add_decl_core(kenv, 0, 0, decl, Ref::scalar(0), false) {
        Ok(new_kenv) => {
            let new_env = elab_env_update_base(env, new_kenv);
            Obj::ctor(1, [new_env], 0).into_raw()
        }
        Err(err_except) => err_except,
    }
}

// ============================================================================
// Queries: `lean_kernel_check`, `lean_kernel_whnf`, `lean_kernel_is_def_eq`
// ============================================================================

struct QueryLocal {
    index: usize,
    fvar_id: Arc<DName>,
    lean_fvar: Obj,
    user_name: Arc<DName>,
    bi: u8,
    lean_ty: Obj,
    lean_val: Option<Obj>,
}

fn collect_fvars_and_lparams(
    e: Ref<'_>,
    fvars: &mut Vec<Obj>,
    fvar_seen: &mut FxHashSet<Arc<DName>>,
    lparams: &mut Vec<Arc<DName>>,
    lparam_seen: &mut FxHashSet<Arc<DName>>,
    expr_seen: &mut FxHashSet<usize>,
) {
    if e.is_shared() && !expr_seen.insert(e.addr()) {
        return;
    }
    fn collect_level(l: Ref<'_>, lparams: &mut Vec<Arc<DName>>, seen: &mut FxHashSet<Arc<DName>>) {
        if l.is_scalar() {
            return;
        }
        match l.obj_tag() as u8 {
            LVL_SUCC => collect_level(l.field(0), lparams, seen),
            LVL_MAX | LVL_IMAX => {
                collect_level(l.field(0), lparams, seen);
                collect_level(l.field(1), lparams, seen);
            }
            LVL_PARAM => {
                let n = lean_to_dname(l.field(0));
                if seen.insert(Arc::clone(&n)) {
                    lparams.push(n);
                }
            }
            _ => {}
        }
    }
    match e.obj_tag() as u8 {
        EXPR_FVAR => {
            let fid = lean_to_dname(e.field(0));
            if fvar_seen.insert(fid) {
                fvars.push(e.field(0).to_owned());
            }
        }
        EXPR_SORT => collect_level(e.field(0), lparams, lparam_seen),
        EXPR_CONST => {
            let mut ls = e.field(1);
            while !ls.is_scalar() {
                collect_level(ls.field(0), lparams, lparam_seen);
                ls = ls.field(1);
            }
        }
        EXPR_APP => {
            collect_fvars_and_lparams(e.field(0), fvars, fvar_seen, lparams, lparam_seen, expr_seen);
            collect_fvars_and_lparams(e.field(1), fvars, fvar_seen, lparams, lparam_seen, expr_seen);
        }
        EXPR_LAM | EXPR_FORALL => {
            collect_fvars_and_lparams(e.field(1), fvars, fvar_seen, lparams, lparam_seen, expr_seen);
            collect_fvars_and_lparams(e.field(2), fvars, fvar_seen, lparams, lparam_seen, expr_seen);
        }
        EXPR_LET => {
            collect_fvars_and_lparams(e.field(1), fvars, fvar_seen, lparams, lparam_seen, expr_seen);
            collect_fvars_and_lparams(e.field(2), fvars, fvar_seen, lparams, lparam_seen, expr_seen);
            collect_fvars_and_lparams(e.field(3), fvars, fvar_seen, lparams, lparam_seen, expr_seen);
        }
        EXPR_MDATA => collect_fvars_and_lparams(e.field(1), fvars, fvar_seen, lparams, lparam_seen, expr_seen),
        EXPR_PROJ => collect_fvars_and_lparams(e.field(2), fvars, fvar_seen, lparams, lparam_seen, expr_seen),
        _ => {}
    }
}

struct PreparedQuery {
    locals: Vec<QueryLocal>,
    lparams: Vec<Arc<DName>>,
    closed_terms: Vec<Arc<DExpr>>,
}

fn prepare_query(lctx: Ref<'_>, terms: &[Ref<'_>]) -> Result<PreparedQuery, DKernelError> {
    let mut queue: Vec<Obj> = Vec::new();
    let mut fvar_seen: FxHashSet<Arc<DName>> = FxHashSet::default();
    let mut lparams: Vec<Arc<DName>> = Vec::new();
    let mut lparam_seen: FxHashSet<Arc<DName>> = FxHashSet::default();
    let mut expr_seen: FxHashSet<usize> = FxHashSet::default();

    for &t in terms {
        collect_fvars_and_lparams(t, &mut queue, &mut fvar_seen, &mut lparams, &mut lparam_seen, &mut expr_seen);
    }

    let mut locals: Vec<QueryLocal> = Vec::new();
    let mut qi = 0;
    while qi < queue.len() {
        let fid_obj = queue[qi].borrow().to_owned();
        qi += 1;
        let opt = unsafe {
            Obj::from_word(lean_local_ctx_find(lctx.to_owned().into_raw(), fid_obj.borrow().to_owned().into_raw()) as u64)
        };
        if opt.borrow().is_scalar() {
            return Err(DKernelError::Other("query term references unknown free variable".into()));
        }
        let ldecl = opt.borrow().field(0);
        let index = ldecl.field(0).unbox();
        let fvar_id = lean_to_dname(ldecl.field(1));
        let user_name = lean_to_dname(ldecl.field(2));
        let lean_ty = ldecl.field(3).to_owned();
        let (bi, lean_val) = if ldecl.obj_tag() == 0 {
            // cdecl (index, fvarId, userName, type, bi, kind)
            (ldecl.scalar_field::<u8>(4, 0), None)
        } else {
            // ldecl (index, fvarId, userName, type, value, nondep, kind)
            (0u8, Some(ldecl.field(4).to_owned()))
        };
        collect_fvars_and_lparams(lean_ty.borrow(), &mut queue, &mut fvar_seen, &mut lparams, &mut lparam_seen, &mut expr_seen);
        if let Some(ref v) = lean_val {
            collect_fvars_and_lparams(v.borrow(), &mut queue, &mut fvar_seen, &mut lparams, &mut lparam_seen, &mut expr_seen);
        }
        let lean_fvar = mk_fvar(fid_obj);
        locals.push(QueryLocal { index, fvar_id, lean_fvar, user_name, bi, lean_ty, lean_val });
    }

    // Dependency order: ascending `LocalDecl.index`.
    locals.sort_by_key(|l| l.index);

    // Convert each local's type (and value) under the prefix of earlier locals, and close each term.
    let n = locals.len();
    let mut closed_binders: Vec<(Arc<DName>, u8, Arc<DExpr>, Option<Arc<DExpr>>)> = Vec::with_capacity(n);
    for i in 0..n {
        let mut prefix_map: FxHashMap<Arc<DName>, u32> = FxHashMap::default();
        for j in 0..i {
            // local j is at de Bruijn index (i - 1 - j) relative to local i
            prefix_map.insert(Arc::clone(&locals[j].fvar_id), (i - 1 - j) as u32);
        }
        let mut memo = FxHashMap::default();
        let dty = lean_to_dexpr(locals[i].lean_ty.borrow(), None, Some(&prefix_map), 0, &mut memo)?;
        let dval = match &locals[i].lean_val {
            Some(v) => Some(lean_to_dexpr(v.borrow(), None, Some(&prefix_map), 0, &mut memo)?),
            None => None,
        };
        closed_binders.push((Arc::clone(&locals[i].user_name), locals[i].bi, dty, dval));
    }

    let mut full_map: FxHashMap<Arc<DName>, u32> = FxHashMap::default();
    for i in 0..n {
        full_map.insert(Arc::clone(&locals[i].fvar_id), (n - 1 - i) as u32);
    }

    let mut closed_terms = Vec::with_capacity(terms.len());
    for &t in terms {
        let mut memo = FxHashMap::default();
        let mut body = lean_to_dexpr(t, None, Some(&full_map), 0, &mut memo)?;
        for (bn, bi, dty, dval) in closed_binders.iter().rev() {
            body = match dval {
                Some(v) => Arc::new(DExpr::Let(Arc::clone(bn), Arc::clone(dty), Arc::clone(v), body, false)),
                None => Arc::new(DExpr::Lam(Arc::clone(bn), *bi, Arc::clone(dty), body)),
            };
        }
        closed_terms.push(body);
    }

    Ok(PreparedQuery { locals, lparams, closed_terms })
}

/// Strip the `n` closing binders from a query answer (`Lam` for `whnf_under`, `Pi` for `infer_under`)
/// and substitute the original `LocalContext` `FVar`s back in place of their de Bruijn indices.
fn reopen_query_result(mut e: &DExpr, locals: &[QueryLocal]) -> Obj {
    let n = locals.len();
    for _ in 0..n {
        match e {
            DExpr::Lam(_, _, _, b) | DExpr::Pi(_, _, _, b) | DExpr::Let(_, _, _, b, _) => e = b,
            _ => break,
        }
    }
    fn convert_reopened(e: &DExpr, locals: &[QueryLocal], depth: u32) -> Obj {
        let n = locals.len() as u32;
        match e {
            DExpr::BVar(i) => {
                if *i >= depth && (*i - depth) < n {
                    let local_idx = (n - 1 - (*i - depth)) as usize;
                    locals[local_idx].lean_fvar.borrow().to_owned()
                } else {
                    mk_bvar(*i as usize)
                }
            }
            DExpr::Free(_) => dexpr_to_lean(e, &FxHashMap::default()),
            DExpr::Sort(u) => mk_sort(dlevel_to_lean(u)),
            DExpr::Const(nm, us) => mk_const(dname_to_lean(nm), dlevels_to_lean_list(us)),
            DExpr::App(f, a) => mk_app(convert_reopened(f, locals, depth), convert_reopened(a, locals, depth)),
            DExpr::Lam(bn, bi, d, b) => mk_lambda(
                dname_to_lean(bn),
                convert_reopened(d, locals, depth),
                convert_reopened(b, locals, depth + 1),
                *bi,
            ),
            DExpr::Pi(bn, bi, d, b) => mk_forall(
                dname_to_lean(bn),
                convert_reopened(d, locals, depth),
                convert_reopened(b, locals, depth + 1),
                *bi,
            ),
            DExpr::Let(bn, t, v, b, nondep) => mk_let(
                dname_to_lean(bn),
                convert_reopened(t, locals, depth),
                convert_reopened(v, locals, depth),
                convert_reopened(b, locals, depth + 1),
                *nondep,
            ),
            DExpr::Nat(v) => mk_lit(Obj::ctor(0, [biguint_to_lean_nat(v)], 0)),
            DExpr::Str(s) => mk_lit(Obj::ctor(1, [Obj::string(s)], 0)),
            DExpr::Proj(sn, idx, inner) => {
                mk_proj(dname_to_lean(sn), *idx as usize, convert_reopened(inner, locals, depth))
            }
        }
    }
    convert_reopened(e, locals, 0)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_kernel_check(env_raw: O, lctx_raw: O, a_raw: O) -> O {
    let env = unsafe { Obj::from_word(env_raw as u64) };
    let lctx = unsafe { Obj::from_word(lctx_raw as u64) };
    let a = unsafe { Obj::from_word(a_raw as u64) };
    let kenv = elab_env_to_kernel_env(env);
    let branch = match lookup_branch(kenv.borrow()) {
        Ok(b) => b,
        Err(e) => return derror_to_lean_except(kenv.borrow(), None, e),
    };
    let pq = match prepare_query(lctx.borrow(), &[a.borrow()]) {
        Ok(pq) => pq,
        Err(e) => return derror_to_lean_except(kenv.borrow(), None, e),
    };
    let num_binders = pq.locals.len();
    match run_request(Request::Check {
        branch,
        params: pq.lparams,
        expr: Arc::clone(&pq.closed_terms[0]),
        num_binders,
    }) {
        Reply::Term(ty) => {
            let out = reopen_query_result(&ty, &pq.locals);
            Obj::ctor(1, [out], 0).into_raw()
        }
        Reply::Err(e) => derror_to_lean_except(kenv.borrow(), None, e),
        _ => unreachable!(),
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_kernel_whnf(env_raw: O, lctx_raw: O, a_raw: O) -> O {
    let env = unsafe { Obj::from_word(env_raw as u64) };
    let lctx = unsafe { Obj::from_word(lctx_raw as u64) };
    let a = unsafe { Obj::from_word(a_raw as u64) };
    let kenv = elab_env_to_kernel_env(env);
    let branch = match lookup_branch(kenv.borrow()) {
        Ok(b) => b,
        Err(e) => return derror_to_lean_except(kenv.borrow(), None, e),
    };
    let pq = match prepare_query(lctx.borrow(), &[a.borrow()]) {
        Ok(pq) => pq,
        Err(e) => return derror_to_lean_except(kenv.borrow(), None, e),
    };
    let num_binders = pq.locals.len();
    match run_request(Request::Whnf {
        branch,
        params: pq.lparams,
        expr: Arc::clone(&pq.closed_terms[0]),
        num_binders,
    }) {
        Reply::Term(w) => {
            let out = reopen_query_result(&w, &pq.locals);
            Obj::ctor(1, [out], 0).into_raw()
        }
        Reply::Err(e) => derror_to_lean_except(kenv.borrow(), None, e),
        _ => unreachable!(),
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_kernel_is_def_eq(env_raw: O, lctx_raw: O, a_raw: O, b_raw: O) -> O {
    let env = unsafe { Obj::from_word(env_raw as u64) };
    let lctx = unsafe { Obj::from_word(lctx_raw as u64) };
    let a = unsafe { Obj::from_word(a_raw as u64) };
    let b = unsafe { Obj::from_word(b_raw as u64) };
    let kenv = elab_env_to_kernel_env(env);
    let branch = match lookup_branch(kenv.borrow()) {
        Ok(b) => b,
        Err(e) => return derror_to_lean_except(kenv.borrow(), None, e),
    };
    let pq = match prepare_query(lctx.borrow(), &[a.borrow(), b.borrow()]) {
        Ok(pq) => pq,
        Err(e) => return derror_to_lean_except(kenv.borrow(), None, e),
    };
    let num_binders = pq.locals.len();
    match run_request(Request::IsDefEq {
        branch,
        params: pq.lparams,
        a: Arc::clone(&pq.closed_terms[0]),
        b: Arc::clone(&pq.closed_terms[1]),
        num_binders,
    }) {
        Reply::Bool(eq) => Obj::ctor(1, [Obj::scalar(eq as usize)], 0).into_raw(),
        Reply::Err(e) => derror_to_lean_except(kenv.borrow(), None, e),
        _ => unreachable!(),
    }
}
