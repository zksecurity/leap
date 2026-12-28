//! Standalone port of stock Lean 4.37.0 `lean_mk_cases_on` (`src/library/constructions/cases_on.cpp`).
//!
//! Constructs the `I.casesOn` `Declaration` outside the kernel from `env.find? n` and
//! `env.find? (n ++ `rec)`, returning `Except Kernel.Exception Declaration`.

use lean_rt::obj::{O, Obj, Ref, bx};

#[inline]
fn ptr_of(r: Ref<'_>) -> O {
    r.addr() as O
}
use smallvec::SmallVec;

unsafe extern "C" {
    fn lean_environment_find(env: O, n: O) -> O;
    fn lean_mk_definition_val(name: O, lparams: O, ty: O, val: O, hints: O, safety: u8, all: O) -> O;
    fn lean_name_mk_string(p: O, s: O) -> O;
    fn lean_name_mk_numeral(p: O, n: O) -> O;
    fn lean_level_mk_zero(u: O) -> O;
    fn lean_level_mk_param(n: O) -> O;
    fn lean_expr_mk_fvar(n: O) -> O;
    fn lean_expr_mk_const(n: O, ls: O) -> O;
    fn lean_expr_mk_app(f: O, a: O) -> O;
    fn lean_expr_mk_lambda(n: O, d: O, b: O, bi: u8) -> O;
    fn lean_expr_mk_forall(n: O, d: O, b: O, bi: u8) -> O;
    fn lean_expr_instantiate1(a: O, e: O) -> O;
    fn lean_expr_abstract(e: O, subst: O) -> O;
    fn lean_expr_abstract_range(e: O, n: O, subst: O) -> O;
    fn lean_name_eq(a: O, b: O) -> u8;
}

const EXPR_FVAR: u8 = 1;
const EXPR_APP: u8 = 5;
const EXPR_FORALL: u8 = 7;

fn mk_str_name(p: Obj, s: &str) -> Obj {
    unsafe { Obj::from_word(lean_name_mk_string(p.into_raw(), Obj::string(s).into_raw()) as u64) }
}

fn nat_obj(n: usize) -> Obj {
    if n <= (usize::MAX >> 1) {
        Obj::scalar(n)
    } else {
        Obj::big_int(num_bigint::BigInt::from(n))
    }
}

fn mk_num_name(p: Obj, n: usize) -> Obj {
    unsafe { Obj::from_word(lean_name_mk_numeral(p.into_raw(), nat_obj(n).into_raw()) as u64) }
}

fn name_eq(a: Ref<'_>, b: Ref<'_>) -> bool {
    unsafe { lean_name_eq(ptr_of(a), ptr_of(b)) != 0 }
}

fn env_find(env: Ref<'_>, n: Ref<'_>) -> Option<Obj> {
    let r = unsafe { Obj::from_word(lean_environment_find(env.to_owned().into_raw(), n.to_owned().into_raw()) as u64) };
    if r.borrow().is_scalar() {
        None
    } else {
        Some(r.borrow().field(0).to_owned())
    }
}

fn mk_fvar(n: Obj) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_fvar(n.into_raw()) as u64) }
}

fn mk_const(n: Obj, ls: Obj) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_const(n.into_raw(), ls.into_raw()) as u64) }
}

fn mk_app(f: Obj, a: Obj) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_app(f.into_raw(), a.into_raw()) as u64) }
}

fn mk_apps(mut f: Obj, args: &[Obj]) -> Obj {
    for a in args {
        f = mk_app(f, a.borrow().to_owned());
    }
    f
}

fn mk_lambda(n: Obj, d: Obj, b: Obj, bi: u8) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_lambda(n.into_raw(), d.into_raw(), b.into_raw(), bi) as u64) }
}

fn mk_forall(n: Obj, d: Obj, b: Obj, bi: u8) -> Obj {
    unsafe { Obj::from_word(lean_expr_mk_forall(n.into_raw(), d.into_raw(), b.into_raw(), bi) as u64) }
}

fn instantiate1(a: Ref<'_>, e: Ref<'_>) -> Obj {
    unsafe { Obj::from_word(lean_expr_instantiate1(ptr_of(a), ptr_of(e)) as u64) }
}

fn get_app_fn(mut e: Ref<'_>) -> Ref<'_> {
    while e.obj_tag() as u8 == EXPR_APP {
        e = e.field(0);
    }
    e
}

fn mk_pi_unit(c: Ref<'_>, unit: Ref<'_>) -> Obj {
    if c.obj_tag() as u8 == EXPR_FORALL {
        let body = mk_pi_unit(c.field(2), unit);
        mk_forall(c.field(0).to_owned(), c.field(1).to_owned(), body, 0)
    } else {
        unit.to_owned()
    }
}

fn mk_fun_unit(c: Ref<'_>, unit: Ref<'_>) -> Obj {
    if c.obj_tag() as u8 == EXPR_FORALL {
        let body = mk_fun_unit(c.field(2), unit);
        mk_lambda(c.field(0).to_owned(), c.field(1).to_owned(), body, 0)
    } else {
        unit.to_owned()
    }
}

fn is_type_former_arg(c_ids: &[Obj], arg: Ref<'_>) -> bool {
    let f = get_app_fn(arg);
    f.obj_tag() as u8 == EXPR_FVAR && c_ids.iter().any(|id| name_eq(id.borrow(), f.field(0)))
}

struct LocalEntry {
    fvar: Obj,
    user_name: Obj,
    ty: Obj,
    bi: u8,
}

struct SimpleLCtx {
    prefix: Obj,
    next_id: usize,
    entries: Vec<LocalEntry>,
}

impl SimpleLCtx {
    fn new() -> Self {
        Self {
            prefix: mk_str_name(Obj::scalar(0), "_casesOn"),
            next_id: 1,
            entries: Vec::new(),
        }
    }

    fn mk_local(&mut self, user_name: Obj, ty: Obj, bi: u8) -> (usize, Obj) {
        let id = mk_num_name(self.prefix.borrow().to_owned(), self.next_id);
        self.next_id += 1;
        let fvar = mk_fvar(id);
        let idx = self.entries.len();
        self.entries.push(LocalEntry { fvar: fvar.borrow().to_owned(), user_name, ty, bi });
        (idx, fvar)
    }

    fn mk_binding(&self, is_lam: bool, indices: &[usize], body: Obj) -> Obj {
        let arr = Obj::array(indices.iter().map(|&idx| self.entries[idx].fvar.borrow().to_owned()));
        let mut r = unsafe { Obj::from_word(lean_expr_abstract(ptr_of(body.borrow()), ptr_of(arr.borrow())) as u64) };
        for i in (0..indices.len()).rev() {
            let entry = &self.entries[indices[i]];
            let abs_ty = unsafe {
                Obj::from_word(lean_expr_abstract_range(
                    ptr_of(entry.ty.borrow()),
                    ptr_of(nat_obj(i).borrow()),
                    ptr_of(arr.borrow()),
                ) as u64)
            };
            r = if is_lam {
                mk_lambda(entry.user_name.borrow().to_owned(), abs_ty, r, entry.bi)
            } else {
                mk_forall(entry.user_name.borrow().to_owned(), abs_ty, r, entry.bi)
            };
        }
        r
    }
}

fn list_len(mut l: Ref<'_>) -> usize {
    let mut n = 0;
    while !l.is_scalar() {
        n += 1;
        l = l.field(1);
    }
    n
}

fn list_to_vec(mut l: Ref<'_>) -> Vec<Obj> {
    let mut v = Vec::new();
    while !l.is_scalar() {
        v.push(l.field(0).to_owned());
        l = l.field(1);
    }
    v
}

fn lparams_to_levels(lparams: Ref<'_>) -> Obj {
    let names = list_to_vec(lparams);
    let mut acc = Obj::scalar(0);
    for n in names.into_iter().rev() {
        let lvl = unsafe { Obj::from_word(lean_level_mk_param(n.into_raw()) as u64) };
        acc = Obj::ctor(1, [lvl, acc], 0);
    }
    acc
}

fn mk_unit(elim_lvl: Ref<'_>) -> Obj {
    let punit = mk_str_name(Obj::scalar(0), "PUnit");
    let ls = Obj::ctor(1, [elim_lvl.to_owned(), Obj::scalar(0)], 0);
    mk_const(punit, ls)
}

fn mk_unit_mk(elim_lvl: Ref<'_>) -> Obj {
    let punit = mk_str_name(Obj::scalar(0), "PUnit");
    let unit = mk_str_name(punit, "unit");
    let ls = Obj::ctor(1, [elim_lvl.to_owned(), Obj::scalar(0)], 0);
    mk_const(unit, ls)
}

fn except_other(msg: &str) -> O {
    // Kernel.Exception.other (tag 12, 1 obj: String) wrapped in Except.error (tag 0, 1 obj)
    let ex = Obj::ctor(12, [Obj::string(msg)], 0);
    Obj::ctor(0, [ex], 0).into_raw()
}

/// `@[extern "lean_mk_cases_on"]`
/// `opaque mkCasesOnImp (env : Kernel.Environment) (declName : @& Name) : Except Kernel.Exception Declaration`
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_mk_cases_on(env_raw: O, decl_name_raw: O) -> O {
    let env = unsafe { Obj::from_word(env_raw as u64) };
    let n = unsafe { Ref::from_word(decl_name_raw as u64) };

    let Some(ind_cinfo) = env_find(env.borrow(), n) else {
        // Kernel.Exception.unknownConstant (tag 0: env, name)
        let ex = Obj::ctor(0, [env, n.to_owned()], 0);
        return Obj::ctor(0, [ex], 0).into_raw();
    };
    // ConstantInfo.inductInfo is tag 5
    if ind_cinfo.borrow().obj_tag() != 5 {
        return except_other("error in 'casesOn' generation, declaration is not an inductive datatype");
    }
    let ind_val = ind_cinfo.borrow().field(0);
    let ind_cval = ind_val.field(0);
    let ind_lparams = ind_cval.field(1);

    let rec_name = mk_str_name(n.to_owned(), "rec");
    let Some(rec_cinfo) = env_find(env.borrow(), rec_name.borrow()) else {
        let ex = Obj::ctor(0, [env, rec_name], 0);
        return Obj::ctor(0, [ex], 0).into_raw();
    };
    // ConstantInfo.recInfo is tag 7
    if rec_cinfo.borrow().obj_tag() != 7 {
        return except_other("error in 'casesOn' generation, missing recursor");
    }
    let rec_val = rec_cinfo.borrow().field(0);
    let rec_cval = rec_val.field(0);
    let rec_lparams = rec_cval.field(1);
    let mut rec_type = rec_cval.field(2).to_owned();
    let rec_all = list_to_vec(rec_val.field(1));
    let num_params = rec_val.field(2).unbox();
    let num_indices = rec_val.field(3).unbox();
    let num_motives = rec_val.field(4).unbox();
    let num_minors = rec_val.field(5).unbox();
    let rec_is_unsafe = rec_val.scalar_field::<u8>(7, 1) != 0;

    let mut lctx = SimpleLCtx::new();
    let mut rec_fvars: Vec<usize> = Vec::new();
    while rec_type.borrow().obj_tag() as u8 == EXPR_FORALL {
        let bn = rec_type.borrow().field(0).to_owned();
        let dom = rec_type.borrow().field(1).to_owned();
        let bi = rec_type.borrow().scalar_field::<u8>(3, 8);
        let (idx, fvar) = lctx.mk_local(bn, dom, bi);
        rec_type = instantiate1(rec_type.borrow().field(2), fvar.borrow());
        rec_fvars.push(idx);
    }

    let lvls = lparams_to_levels(rec_lparams);
    let elim_to_prop = list_len(rec_lparams) == list_len(ind_lparams);
    let elim_lvl = if elim_to_prop {
        unsafe { Obj::from_word(lean_level_mk_zero(bx(0)) as u64) }
    } else {
        lvls.borrow().field(0).to_owned()
    };
    let unit = mk_unit(elim_lvl.borrow());
    let star = mk_unit_mk(elim_lvl.borrow());

    let mut cases_on_params: Vec<usize> = Vec::new();
    let rec_cnst = mk_const(rec_name, lvls);
    let mut rec_args: Vec<Obj> = Vec::new();

    for &fv_idx in &rec_fvars[..num_params] {
        cases_on_params.push(fv_idx);
        rec_args.push(lctx.entries[fv_idx].fvar.borrow().to_owned());
    }

    let mut c_ids: Vec<Obj> = Vec::with_capacity(num_motives);
    let mut c_main_id: Option<Obj> = None;
    for j in 0..num_motives {
        let fv_idx = rec_fvars[num_params + j];
        let fv_id = lctx.entries[fv_idx].fvar.borrow().field(0).to_owned();
        c_ids.push(fv_id.borrow().to_owned());
        if j < rec_all.len() && name_eq(rec_all[j].borrow(), n) {
            cases_on_params.push(fv_idx);
            rec_args.push(lctx.entries[fv_idx].fvar.borrow().to_owned());
            c_main_id = Some(fv_id);
        } else {
            let f_unit = mk_fun_unit(lctx.entries[fv_idx].ty.borrow(), unit.borrow());
            rec_args.push(f_unit);
        }
    }
    let c_main_id = c_main_id.unwrap_or_else(|| Obj::scalar(0));

    let first_idx_pos = num_params + num_motives + num_minors;
    for k in 0..(num_indices + 1) {
        cases_on_params.push(rec_fvars[first_idx_pos + k]);
    }

    let mut process_minor = |minor_fv_idx: usize, is_main: bool| {
        let mut minor_non_rec_params: Vec<usize> = Vec::new();
        let mut minor_params: Vec<usize> = Vec::new();
        let minor_user_name = lctx.entries[minor_fv_idx].user_name.borrow().to_owned();
        let minor_bi = lctx.entries[minor_fv_idx].bi;
        let mut minor_type = lctx.entries[minor_fv_idx].ty.borrow().to_owned();
        while minor_type.borrow().obj_tag() as u8 == EXPR_FORALL {
            let bn = minor_type.borrow().field(0).to_owned();
            let curr_type = minor_type.borrow().field(1).to_owned();
            let bi = minor_type.borrow().scalar_field::<u8>(3, 8);
            let (loc_idx, loc_fvar) = lctx.mk_local(bn.borrow().to_owned(), curr_type.borrow().to_owned(), bi);
            let mut it = curr_type.borrow();
            while it.obj_tag() as u8 == EXPR_FORALL {
                it = it.field(2);
            }
            if is_type_former_arg(&c_ids, it) {
                let head_id = get_app_fn(it).field(0);
                if name_eq(head_id, c_main_id.borrow()) {
                    minor_params.push(loc_idx);
                } else {
                    let unit_ty = mk_pi_unit(curr_type.borrow(), unit.borrow());
                    let (new_idx, _) = lctx.mk_local(bn, unit_ty, bi);
                    minor_params.push(new_idx);
                }
            } else {
                minor_params.push(loc_idx);
                if is_main {
                    minor_non_rec_params.push(loc_idx);
                }
            }
            minor_type = instantiate1(minor_type.borrow().field(2), loc_fvar.borrow());
        }
        if is_main {
            let new_c_ty = lctx.mk_binding(false, &minor_non_rec_params, minor_type);
            let (new_c_idx, new_c_fvar) = lctx.mk_local(minor_user_name, new_c_ty, minor_bi);
            cases_on_params.push(new_c_idx);
            let non_rec_objs: SmallVec<[Obj; 8]> = minor_non_rec_params
                .iter()
                .map(|&idx| lctx.entries[idx].fvar.borrow().to_owned())
                .collect();
            let new_c_app = mk_apps(new_c_fvar, &non_rec_objs);
            let rec_arg = lctx.mk_binding(true, &minor_params, new_c_app);
            rec_args.push(rec_arg);
        } else {
            let rec_arg = lctx.mk_binding(true, &minor_params, star.borrow().to_owned());
            rec_args.push(rec_arg);
        }
    };

    let mut minor_idx = 0usize;
    for j_name in &rec_all {
        let Some(j_cinfo) = env_find(env.borrow(), j_name.borrow()) else {
            return except_other("error in 'casesOn' generation, missing mutual inductive");
        };
        let j_val = j_cinfo.borrow().field(0);
        let num_ctors = list_len(j_val.field(4));
        let is_main = name_eq(j_name.borrow(), n);
        for _ in 0..num_ctors {
            process_minor(rec_fvars[num_params + num_motives + minor_idx], is_main);
            minor_idx += 1;
        }
    }
    while minor_idx < num_minors {
        process_minor(rec_fvars[num_params + num_motives + minor_idx], false);
        minor_idx += 1;
    }

    for k in 0..(num_indices + 1) {
        let fv_idx = rec_fvars[first_idx_pos + k];
        rec_args.push(lctx.entries[fv_idx].fvar.borrow().to_owned());
    }

    let cases_on_name = mk_str_name(n.to_owned(), "casesOn");
    let cases_on_type = lctx.mk_binding(false, &cases_on_params, rec_type);
    let cases_on_value = lctx.mk_binding(true, &cases_on_params, mk_apps(rec_cnst, &rec_args));

    // ReducibilityHints.abbrev = scalar 1; DefinitionSafety: unsafe=0, safe=1
    let safety = if rec_is_unsafe { 0u8 } else { 1u8 };
    let all_list = Obj::ctor(1, [cases_on_name.borrow().to_owned(), Obj::scalar(0)], 0);
    let def_val = unsafe {
        Obj::from_word(lean_mk_definition_val(
            cases_on_name.into_raw(),
            rec_lparams.to_owned().into_raw(),
            cases_on_type.into_raw(),
            cases_on_value.into_raw(),
            bx(1),
            safety,
            all_list.into_raw(),
        ) as u64)
    };
    // Declaration.defnDecl = tag 1 (1 obj: DefinitionVal)
    let decl = Obj::ctor(1, [def_val], 0);
    // Except.ok = tag 1
    Obj::ctor(1, [decl], 0).into_raw()
}
