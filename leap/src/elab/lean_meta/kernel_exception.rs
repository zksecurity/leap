//! A kernel refusal as Lean reports it: the kernel's structured exception ([`Report`]) read back into the engine's
//! terms, in the local context of the exception's locals, and logged through Lean's
//! `Kernel.Exception.toMessageData` (`LeapMeta.logKernelException`), whose text `#guard_msgs` compares.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::{MetaHost, env, handles, state, syntax};
use crate::core::{Core, KernelReport, RefusalSource};
use crate::env::{Const, Store};
use crate::expr::{BI, E, Expr};
use crate::kernel::report::{Binder, Exception, Level as RLevel, Part, Report, Term};
use crate::level::Level;
use crate::meta::Transparency;
use crate::name::Name;
use lean_rt::interp::{R, Rt};
use lean_rt::obj::*;
use rustc_hash::{FxHashMap, FxHashSet};

type H<C> = MetaHost<C>;

/// The report's names, levels and terms as the engine's: terms on demand, a local by its free variable.
struct Reader<'a> {
    rep: &'a Report,
    source: &'a RefusalSource,
    names: Vec<Name>,
    levels: Vec<Level>,
    terms: Vec<Option<Expr>>,
    locals: Vec<Expr>,
}

impl Reader<'_> {
    fn binder(&self, m: &mut impl Core, b: Binder, i: usize) -> (Name, BI) {
        // A binder of a constructor's type (in the failing block or an earlier declaration): its name and kind there.
        if b.name.is_none()
            && let Some((c, k)) = b.origin
            && let Some(mut t) = find_decl(m, self.source, self.names[c as usize]).map(|c| c.ty)
        {
            for _ in 0..k {
                let E::Pi(_, _, _, body) = m.st_ref().get(t) else { break };
                t = body;
            }
            if let E::Pi(n, bi, ..) = m.st_ref().get(t) {
                return (n, bi);
            }
        }
        let st = m.st();
        let n = match b.name {
            Some(n) => self.names[n as usize],
            // A local the kernel opened itself.
            None => st.names.of(&format!("_x_{i}")),
        };
        let bi = match b.info {
            1 => BI::Implicit,
            2 => BI::StrictImplicit,
            3 => BI::Inst,
            _ => BI::Default,
        };
        (n, bi)
    }

    /// Term `i`, its children (earlier in the table) read first.
    fn term(&mut self, m: &mut impl Core, i: u32) -> Expr {
        if let Some(e) = self.terms[i as usize] {
            return e;
        }
        let e = match self.rep.terms[i as usize].clone() {
            Term::Bound(j) => m.st().bvar(j),
            Term::Free(j) => self.locals[j as usize],
            Term::Sort(l) => m.st().sort(self.levels[l as usize]),
            Term::Const(n, us) => {
                let us: Vec<Level> = us.iter().map(|&l| self.levels[l as usize]).collect();
                m.st().cnst(self.names[n as usize], &us)
            }
            Term::App(f, a) => {
                let (f, a) = (self.term(m, f), self.term(m, a));
                m.st().app(f, a)
            }
            Term::Lam(b, t, body) => {
                let (n, bi) = self.binder(m, b, i as usize);
                let (t, body) = (self.term(m, t), self.term(m, body));
                m.st().lam(n, bi, t, body)
            }
            Term::Pi(b, t, body) => {
                let (n, bi) = self.binder(m, b, i as usize);
                let (t, body) = (self.term(m, t), self.term(m, body));
                m.st().pi(n, bi, t, body)
            }
            Term::Let(b, t, v, body) => {
                let (n, _) = self.binder(m, b, i as usize);
                let (t, v, body) = (self.term(m, t), self.term(m, v), self.term(m, body));
                m.st().mk(E::Let(n, t, v, body, false))
            }
            Term::Proj(s, j, y) => {
                let y = self.term(m, y);
                m.st().proj(self.names[s as usize], j, y)
            }
            Term::Nat(s) => {
                let n: num_bigint::BigUint = s.parse().expect("a natural number literal");
                match num_traits::ToPrimitive::to_u64(&n) {
                    Some(k) => m.st().nat_lit(k),
                    None => {
                        let k = m.st().ex.bignats.intern(n);
                        m.st().mk(E::BigNat(k))
                    }
                }
            }
            Term::Str(s) => {
                let k = m.st().ex.strs.intern(s.as_str().into());
                m.st().mk(E::Str(k))
            }
            Term::ByteArray(bs) => {
                let k = m.st().ex.byte_arrays.intern(bs.as_slice().into());
                m.st().mk(E::ByteArray(k))
            }
        };
        self.terms[i as usize] = Some(e);
        e
    }
}

/// The report as `kernelException`'s arguments, its terms read into the engine in the local context of its locals
/// (current while it is held), the constants the kernel installed provisionally added as auxiliary declarations.
struct Read {
    kind: usize,
    name: Option<Name>,
    exprs: Vec<Expr>,
    msg: String,
    /// The local context before.
    saved: crate::meta::Ctx,
    aux: usize,
    provisional: Vec<crate::env::Const>,
}

fn read<C: Core>(rt: &mut Rt<H<C>>, rep: &Report, source: &RefusalSource) -> Read {
    let e = rt.elab();
    let saved = e.m.lctx();
    // The exception's local context is its own locals only.
    e.m.set_lctx(crate::meta::Ctx::default());
    let st = e.m.st();
    let mut names = Vec::with_capacity(rep.names.len());
    for parts in &rep.names {
        let n = parts.iter().fold(Name::ANON, |p, c| match c {
            Part::Str(s) => st.names.str(p, s),
            Part::Num(k) => st.names.num(p, *k),
        });
        names.push(n);
    }
    let mut levels = Vec::with_capacity(rep.levels.len());
    for l in &rep.levels {
        let x = match *l {
            RLevel::Zero => crate::level::LevelStore::ZERO,
            RLevel::Succ(a) => st.lv.succ(levels[a as usize]),
            RLevel::Max(a, b) => st.lv.max(levels[a as usize], levels[b as usize]),
            RLevel::IMax(a, b) => st.lv.imax(levels[a as usize], levels[b as usize]),
            RLevel::Param(n) => st.lv.param(names[n as usize]),
        };
        levels.push(x);
    }
    let mut r = Reader { rep, source, names, levels, terms: vec![None; rep.terms.len()], locals: Vec::new() };
    let mut budget = MAX_RECOVERY_WORK;
    // The kernel's locals, then its bound context, whose terms refer to the bound locals before them by index.
    let free = rep.locals.len() - rep.bound as usize;
    let use_query_locals = !source.query_terms.is_empty() && source.query_locals.len() == free;
    let mut orig_query_fvars: Vec<u32> = Vec::new();
    for (i, l) in rep.locals[..free].iter().enumerate() {
        let e = rt.elab();
        let k_ty = r.term(&mut e.m, l.ty);
        let k_val = l.value.map(|v| r.term(&mut e.m, v));
        let (n, bi, ty, value) = if use_query_locals {
            let ql = &source.query_locals[i];
            let orig_ty = replace_fvars(e.m.st(), ql.ty, &orig_query_fvars, &r.locals);
            let orig_val = ql.value.map(|v| replace_fvars(e.m.st(), v, &orig_query_fvars, &r.locals));
            let ty = adopt_if_same(e.m.st(), k_ty, orig_ty, &mut budget);
            let value = match (k_val, orig_val) {
                (Some(kv), Some(ov)) => Some(adopt_if_same(e.m.st(), kv, ov, &mut budget)),
                (kv, _) => kv,
            };
            orig_query_fvars.push(ql.fvar_id);
            (ql.name, ql.bi, ty, value)
        } else {
            let (n, bi) = r.binder(&mut e.m, l.binder, i);
            (n, bi, k_ty, k_val)
        };
        let x = e.m.push_local(n, ty, value, bi, false);
        r.locals.push(x);
    }
    let lctx_after_free = rt.elab().m.lctx();
    let mut bound: Vec<Expr> = Vec::new();
    let mut bound_info: Vec<(Expr, Option<Expr>)> = Vec::new();
    for (offset, l) in rep.locals[free..].iter().enumerate() {
        let i = free + offset;
        let e = rt.elab();
        let (n, bi) = r.binder(&mut e.m, l.binder, i);
        let ty = r.term(&mut e.m, l.ty);
        let value = l.value.map(|v| r.term(&mut e.m, v));
        let st = e.m.st();
        let ty = st.instantiate_rev(ty, &bound);
        let value = value.map(|v| st.instantiate_rev(v, &bound));
        bound_info.push((ty, value));
        let x = e.m.push_local(n, ty, value, bi, false);
        bound.push(x);
    }
    // The kernel's environment at the refusal: the constants it installed provisionally, kept temporarily in the
    // engine while formatting / type-inferring mismatch terms and attached to the exception's checked environment
    // overlay so callers catching the exception still see them after `release`.
    let aux = rt.elab().m.aux_len();
    let mut provisional = Vec::with_capacity(rep.provisional.len());
    for (n, ps, ty) in &rep.provisional {
        let e = rt.elab();
        let cname = r.names[*n as usize];
        let mut ty = r.term(&mut e.m, *ty);
        if let Some(orig) = find_decl(&e.m, source, cname).cloned() {
            ty = adopt_if_same(e.m.st(), ty, orig.ty, &mut budget);
        }
        let c = crate::env::Const {
            name: cname,
            lparams: ps.iter().map(|&p| r.names[p as usize]).collect(),
            ty,
            kind: crate::env::Kind::Axiom,
            unsafe_: false,
        };
        e.m.add_aux(c.clone(), crate::modules::Exported::Absent);
        provisional.push(c);
    }
    let e = rt.elab();
    let roots = collect_roots(&mut e.m, source, use_query_locals, &orig_query_fvars, &r.locals);
    let mut term = |i: u32| {
        let t = r.term(&mut e.m, i);
        e.m.st().instantiate_rev(t, &bound)
    };
    let (kind, name, exprs, msg): (usize, Option<Name>, Vec<Expr>, &str) = match &rep.exception {
        Exception::UnknownConstant { name } => (0, Some(r.names[*name as usize]), vec![], ""),
        Exception::AlreadyDeclared { name } => (1, Some(r.names[*name as usize]), vec![], ""),
        Exception::DeclTypeMismatch { name, expected_type, given_type } => {
            let mut expected = term(*expected_type);
            let mut given = term(*given_type);
            let decl_name = r.names[*name as usize];
            if let Some(decl) = find_decl(&e.m, source, decl_name).cloned() {
                expected = adopt_if_same(e.m.st(), expected, decl.ty, &mut budget);
                if let Some(val) = decl.ready_value() {
                    given = named_kernel_type(&mut e.m, val, given, false, &mut budget);
                }
            }
            (2, Some(decl_name), vec![expected, given], "")
        }
        Exception::DeclHasMVars { name, expr } => {
            let mut expr = term(*expr);
            let decl_name = r.names[*name as usize];
            if let Some(decl) = find_decl(&e.m, source, decl_name).cloned() {
                expr = recover_decl_expr(e.m.st(), expr, &decl, &mut budget);
            }
            (3, Some(decl_name), vec![expr], "")
        }
        Exception::DeclHasFVars { name, expr } => {
            let mut expr = term(*expr);
            let decl_name = r.names[*name as usize];
            if let Some(decl) = find_decl(&e.m, source, decl_name).cloned() {
                expr = recover_decl_expr(e.m.st(), expr, &decl, &mut budget);
            }
            (4, Some(decl_name), vec![expr], "")
        }
        Exception::FunExpected { expr } => {
            let mut expr = term(*expr);
            recover_site_expr(&mut e.m, &roots, lctx_after_free, &bound, &bound_info, &mut expr, &mut [], &mut budget);
            (5, None, vec![expr], "")
        }
        Exception::TypeExpected { expr } => {
            let mut expr = term(*expr);
            recover_site_expr(&mut e.m, &roots, lctx_after_free, &bound, &bound_info, &mut expr, &mut [], &mut budget);
            (6, None, vec![expr], "")
        }
        Exception::LetTypeMismatch { name, given_type, expected_type } => {
            let mut given = term(*given_type);
            let mut expected = term(*expected_type);
            let mut let_name = r.names[*name as usize];
            recover_site_let(&mut e.m, &roots, lctx_after_free, &bound, &bound_info, &mut let_name, &mut given, &mut expected, &mut budget);
            (7, Some(let_name), vec![given, expected], "")
        }
        Exception::ExprTypeMismatch { expr, expected_type } => {
            let mut expr = term(*expr);
            let mut expected = term(*expected_type);
            recover_site_expr(&mut e.m, &roots, lctx_after_free, &bound, &bound_info, &mut expr, &mut [&mut expected], &mut budget);
            (8, None, vec![expr, expected], "")
        }
        Exception::AppTypeMismatch { app, fn_type, arg_type } => {
            let mut app = term(*app);
            let mut fn_type = term(*fn_type);
            let mut arg_type = term(*arg_type);
            recover_site_expr(&mut e.m, &roots, lctx_after_free, &bound, &bound_info, &mut app, &mut [&mut fn_type, &mut arg_type], &mut budget);
            let (fn_type, arg_type) = app_mismatch_types(&mut e.m, app, fn_type, arg_type, &mut budget);
            (9, None, vec![app, fn_type, arg_type], "")
        }
        Exception::InvalidProj { proj } => {
            let mut proj = term(*proj);
            recover_site_expr(&mut e.m, &roots, lctx_after_free, &bound, &bound_info, &mut proj, &mut [], &mut budget);
            (10, None, vec![proj], "")
        }
        Exception::ThmTypeIsNotProp { name, ty } => {
            let mut ty = term(*ty);
            let decl_name = r.names[*name as usize];
            if let Some(decl) = find_decl(&e.m, source, decl_name).cloned() {
                ty = adopt_if_same(e.m.st(), ty, decl.ty, &mut budget);
            }
            (11, Some(decl_name), vec![ty], "")
        }
        Exception::Other(m) => (12, None, vec![], m.as_str()),
        Exception::DeterministicTimeout => (13, None, vec![], ""),
        Exception::ExcessiveMemory => (14, None, vec![], ""),
        Exception::DeepRecursion => (15, None, vec![], ""),
        Exception::Interrupted => (16, None, vec![], ""),
    };
    Read { kind, name, exprs, msg: msg.to_string(), saved, aux, provisional }
}

fn find_decl<'a>(m: &'a impl Core, source: &'a RefusalSource, name: Name) -> Option<&'a Const> {
    source.decls.iter().find(|c| c.name == name)
        .or_else(|| m.env_get(name))
        .or_else(|| m.find(name))
}

fn collect_roots(
    m: &mut impl Core, source: &RefusalSource, use_query_locals: bool, orig_query_fvars: &[u32], locals: &[Expr],
) -> Vec<Expr> {
    let mut roots = Vec::new();
    if !source.query_terms.is_empty() && use_query_locals {
        for &qt in &source.query_terms {
            roots.push(replace_fvars(m.st(), qt, orig_query_fvars, locals));
        }
    }
    for c in &source.decls {
        roots.push(c.ty);
        if let Some(val) = c.ready_value() {
            roots.push(val);
        }
    }
    roots
}

fn recover_decl_expr(st: &mut Store, expr: Expr, decl: &Const, budget: &mut usize) -> Expr {
    if same_up_to_binders(st, expr, decl.ty, budget) {
        return adopt_binders(st, expr, decl.ty, budget);
    }
    if let Some(val) = decl.ready_value() && same_up_to_binders(st, expr, val, budget) {
        return adopt_binders(st, expr, val, budget);
    }
    expr
}

fn replace_fvars(st: &mut Store, e: Expr, old_ids: &[u32], new_fvars: &[Expr]) -> Expr {
    if old_ids.is_empty() || !st.ex.has_fvar(e) || !st.ex.closed(e) {
        return e;
    }
    let abs = st.abstract_fvars(e, old_ids);
    st.instantiate_rev(abs, new_fvars)
}

/// The types of an application type mismatch with their binders named: the kernel's terms keep no binder names or
/// kinds where it instantiated a declaration's type, which `inferType` and `ensurePi` (`whnf` at `Transparency::All`)
/// of the function and the argument give back.
fn app_mismatch_types(m: &mut impl Core, app: Expr, fn_type: Expr, arg_type: Expr, budget: &mut usize) -> (Expr, Expr) {
    let E::App(f, a) = m.st_ref().get(app) else { return (fn_type, arg_type) };
    (named_kernel_type(m, f, fn_type, true, budget), named_kernel_type(m, a, arg_type, false, budget))
}

/// `x`'s inferred type under kernel transparency (`ensurePi`'d for a function) where it matches `kernel` up to
/// binder names/kinds (or zeta reduction of `let`s, or `ensurePi` unfolding of `kernel`), else `kernel`.
fn named_kernel_type(m: &mut impl Core, x: Expr, kernel: Expr, ensure_pi: bool, budget: &mut usize) -> Expr {
    if *budget == 0 {
        return kernel;
    }
    m.with_transparency(Transparency::All, |m| {
        m.with_smart_unfolding(false, |m| {
            let Ok(t) = m.infer(x) else { return kernel };
            let t = m.instantiate_mvars(t);
            if m.st_ref().ex.has_any_mvar(t) {
                return kernel;
            }
            let t = if ensure_pi && !matches!(m.st_ref().get(t), E::Pi(..)) {
                m.whnf(t).unwrap_or(t)
            } else {
                t
            };
            let st = m.st();
            if same_up_to_binders(st, t, kernel, budget) {
                return adopt_binders(st, kernel, t, budget);
            }
            let z = zeta_reduce(st, t, budget);
            if same_up_to_binders(st, z, kernel, budget) {
                return st.strip_mdata(t);
            }
            if ensure_pi && !matches!(st.get(kernel), E::Pi(..)) && *budget > 0 && let Ok(kw) = m.whnf(kernel) {
                let st = m.st();
                if same_up_to_binders(st, t, kw, budget) {
                    return adopt_binders(st, kw, t, budget);
                }
                if same_up_to_binders(st, z, kw, budget) {
                    return st.strip_mdata(t);
                }
            }
            kernel
        })
    })
}

#[derive(Clone)]
struct MatchedBinder {
    name: Name,
    bi: BI,
    ty: Expr,
    value: Option<Expr>,
}

/// Total work budget (node visits, structural comparisons, zeta reductions, and binder adoptions combined) for
/// recovering binder metadata on a single kernel exception.
const MAX_RECOVERY_WORK: usize = 50_000;
/// Maximum number of candidate `let` values inferred in `find_let_site`, bounding worst-case elaboration work.
const MAX_LET_INFER_CANDIDATES: usize = 8;
/// Budget charged per candidate `m.infer` in `find_let_site`.
const LET_INFER_COST: usize = 256;
/// Maximum number of non-context `let` bodies instantiated when descending through `let`s the NbE kernel
/// evaluated in its environment rather than pushing into `bound`.
const MAX_LET_BODY_INSTS: usize = 32;

/// Search `roots` in kernel checking order for the site whose enclosing binders match `bound_info` and whose
/// term matches `target` up to binders. Rebuilds `bound` locals in `m.lctx` and copies binder metadata onto `target`.
/// If no exact site is found within `budget`, the kernel's locals and target stay untouched (no guessing).
fn recover_site_expr(
    m: &mut impl Core,
    roots: &[Expr],
    lctx_after_free: crate::meta::Ctx,
    bound: &[Expr],
    bound_info: &[(Expr, Option<Expr>)],
    target: &mut Expr,
    extras: &mut [&mut Expr],
    budget: &mut usize,
) {
    if roots.is_empty() || *budget == 0 {
        return;
    }
    let mut path = Vec::with_capacity(bound.len());
    let mut seen: FxHashSet<(Expr, usize)> = FxHashSet::default();
    let mut let_insts = MAX_LET_BODY_INSTS;
    let found = roots.iter().find_map(|&root| {
        path.clear();
        find_expr_site(m.st(), root, bound, bound_info, *target, &mut path, &mut seen, budget, &mut let_insts)
    });
    let Some(matched_cur) = found else { return };
    let matched_cur = rebuild_bound_locals(m, lctx_after_free, bound, bound_info, &path, matched_cur, Some(target), extras, budget);
    *target = adopt_if_same(m.st(), *target, matched_cur, budget);
}

fn same_head_tag_under(st: &Store, mut cur: Expr, bvars: &[Expr], mut target: Expr) -> bool {
    while let E::MData(_, inner) = st.get(cur) { cur = inner; }
    while let E::MData(_, inner) = st.get(target) { target = inner; }
    if let E::BVar(idx) = st.get(cur) && (idx as usize) < bvars.len() {
        return bvars[bvars.len() - 1 - idx as usize] == target;
    }
    std::mem::discriminant(&st.get(cur)) == std::mem::discriminant(&st.get(target))
}

enum SiteStep {
    Visit(Expr),
    EnterBinder(MatchedBinder, Expr),
    PopBinder,
}

#[allow(clippy::too_many_arguments)]
fn find_expr_site(
    st: &mut Store,
    root: Expr,
    bound: &[Expr],
    bound_info: &[(Expr, Option<Expr>)],
    target: Expr,
    path: &mut Vec<MatchedBinder>,
    seen: &mut FxHashSet<(Expr, usize)>,
    budget: &mut usize,
    let_insts: &mut usize,
) -> Option<Expr> {
    let mut stack = vec![SiteStep::Visit(root)];
    while let Some(step) = stack.pop() {
        match step {
            SiteStep::PopBinder => {
                path.pop();
            }
            SiteStep::EnterBinder(mb, body) => {
                let depth = path.len();
                let bvars = &bound[..depth];
                let ok = match (mb.value, bound_info[depth].1) {
                    (None, None) => binder_ty_matches_under(st, mb.ty, bvars, bound_info[depth].0, budget),
                    (Some(v), Some(k_val)) => {
                        binder_ty_matches_under(st, mb.ty, bvars, bound_info[depth].0, budget)
                            && binder_ty_matches_under(st, v, bvars, k_val, budget)
                    }
                    _ => false,
                };
                if ok {
                    path.push(mb);
                    stack.push(SiteStep::PopBinder);
                    stack.push(SiteStep::Visit(body));
                }
            }
            SiteStep::Visit(mut cur) => {
                if *budget == 0 {
                    return None;
                }
                *budget -= 1;
                while let E::MData(_, inner) = st.get(cur) {
                    cur = inner;
                }
                let depth = path.len();
                if !seen.insert((cur, depth)) {
                    continue;
                }
                let bvars = &bound[..depth];
                if depth == bound.len()
                    && same_head_tag_under(st, cur, bvars, target)
                    && same_up_to_binders_under(st, cur, bvars, target, budget)
                {
                    return Some(cur);
                }
                match st.get(cur) {
                    E::App(f, a) => {
                        stack.push(SiteStep::Visit(a));
                        stack.push(SiteStep::Visit(f));
                    }
                    E::Proj(_, _, x) => stack.push(SiteStep::Visit(x)),
                    E::Lam(n, bi, d, b) | E::Pi(n, bi, d, b) => {
                        if depth < bound.len() && bound_info[depth].1.is_none() {
                            stack.push(SiteStep::EnterBinder(MatchedBinder { name: n, bi, ty: d, value: None }, b));
                        }
                        stack.push(SiteStep::Visit(d));
                    }
                    E::Let(n, t, v, b, _) => {
                        if depth < bound.len() && bound_info[depth].1.is_some() {
                            stack.push(SiteStep::EnterBinder(MatchedBinder { name: n, bi: BI::Default, ty: t, value: Some(v) }, b));
                        } else if st.ex.lbr(b) == 0 {
                            stack.push(SiteStep::Visit(b));
                        } else if *let_insts > 0 {
                            *let_insts -= 1;
                            let b_sub = st.instantiate1(b, v);
                            stack.push(SiteStep::Visit(b_sub));
                        }
                        stack.push(SiteStep::Visit(v));
                        stack.push(SiteStep::Visit(t));
                    }
                    _ => {}
                }
            }
        }
    }
    None
}

/// Search `roots` for the `let` expression that triggered `LetTypeMismatch`, recovering the bound locals,
/// the `let` binder's name, `expected_type`, and `given_type`. Leaves them untouched if no exact site is found.
fn recover_site_let(
    m: &mut impl Core,
    roots: &[Expr],
    lctx_after_free: crate::meta::Ctx,
    bound: &[Expr],
    bound_info: &[(Expr, Option<Expr>)],
    let_name: &mut Name,
    given_type: &mut Expr,
    expected_type: &mut Expr,
    budget: &mut usize,
) {
    if roots.is_empty() || *budget == 0 {
        return;
    }
    let mut path = Vec::with_capacity(bound.len());
    let mut seen: FxHashSet<(Expr, usize)> = FxHashSet::default();
    let mut infer_left = MAX_LET_INFER_CANDIDATES;
    let mut let_insts = MAX_LET_BODY_INSTS;
    let found = roots.iter().find_map(|&root| {
        path.clear();
        find_let_site(m, root, bound, bound_info, *given_type, *expected_type, &mut path, &mut seen, budget, &mut infer_left, &mut let_insts)
    });
    let Some(matched_let) = found else { return };
    let matched_let = rebuild_bound_locals(
        m, lctx_after_free, bound, bound_info, &path, matched_let, None, &mut [given_type, expected_type], budget,
    );
    if let E::Let(ln, lt, lv, _, _) = m.st_ref().get(matched_let) {
        *let_name = ln;
        let st = m.st();
        *expected_type = if same_up_to_binders(st, lt, *expected_type, budget) {
            adopt_binders(st, *expected_type, lt, budget)
        } else {
            st.strip_mdata(lt)
        };
        *given_type = named_kernel_type(m, lv, *given_type, false, budget);
    }
}

#[allow(clippy::too_many_arguments)]
fn find_let_site(
    m: &mut impl Core,
    root: Expr,
    bound: &[Expr],
    bound_info: &[(Expr, Option<Expr>)],
    given_type: Expr,
    expected_type: Expr,
    path: &mut Vec<MatchedBinder>,
    seen: &mut FxHashSet<(Expr, usize)>,
    budget: &mut usize,
    infer_left: &mut usize,
    let_insts: &mut usize,
) -> Option<Expr> {
    let mut stack = vec![SiteStep::Visit(root)];
    while let Some(step) = stack.pop() {
        match step {
            SiteStep::PopBinder => {
                path.pop();
            }
            SiteStep::EnterBinder(mb, body) => {
                let depth = path.len();
                let bvars = &bound[..depth];
                let ok = match (mb.value, bound_info[depth].1) {
                    (None, None) => binder_ty_matches_under(m.st(), mb.ty, bvars, bound_info[depth].0, budget),
                    (Some(v), Some(k_val)) => {
                        binder_ty_matches_under(m.st(), mb.ty, bvars, bound_info[depth].0, budget)
                            && binder_ty_matches_under(m.st(), v, bvars, k_val, budget)
                    }
                    _ => false,
                };
                if ok {
                    path.push(mb);
                    stack.push(SiteStep::PopBinder);
                    stack.push(SiteStep::Visit(body));
                }
            }
            SiteStep::Visit(mut cur) => {
                if *budget == 0 {
                    return None;
                }
                *budget -= 1;
                while let E::MData(_, inner) = m.st_ref().get(cur) {
                    cur = inner;
                }
                let depth = path.len();
                if !seen.insert((cur, depth)) {
                    continue;
                }
                let bvars = &bound[..depth];
                match m.st_ref().get(cur) {
                    E::Let(n, t, v, b, _) => {
                        if depth == bound.len()
                            && *infer_left > 0
                            && binder_ty_matches_under(m.st(), t, bvars, expected_type, budget)
                        {
                            *infer_left -= 1;
                            *budget = budget.saturating_sub(LET_INFER_COST);
                            // Instantiate only for the bounded set of matching `let` candidates so traversal never allocates.
                            let v_inst = m.st().instantiate_rev(v, bvars);
                            let inferred = m.with_transparency(Transparency::All, |m| {
                                m.with_smart_unfolding(false, |m| m.infer(v_inst).ok().map(|x| m.instantiate_mvars(x)))
                            });
                            if let Some(inf) = inferred && binder_ty_matches_under(m.st(), inf, &[], given_type, budget) {
                                return Some(cur);
                            }
                        }
                        if depth < bound.len() && bound_info[depth].1.is_some() {
                            stack.push(SiteStep::EnterBinder(MatchedBinder { name: n, bi: BI::Default, ty: t, value: Some(v) }, b));
                        } else if m.st_ref().ex.lbr(b) == 0 {
                            stack.push(SiteStep::Visit(b));
                        } else if *let_insts > 0 {
                            *let_insts -= 1;
                            let b_sub = m.st().instantiate1(b, v);
                            stack.push(SiteStep::Visit(b_sub));
                        }
                        stack.push(SiteStep::Visit(v));
                        stack.push(SiteStep::Visit(t));
                    }
                    E::App(f, a) => {
                        stack.push(SiteStep::Visit(a));
                        stack.push(SiteStep::Visit(f));
                    }
                    E::Proj(_, _, x) => stack.push(SiteStep::Visit(x)),
                    E::Lam(n, bi, d, b) | E::Pi(n, bi, d, b) => {
                        if depth < bound.len() && bound_info[depth].1.is_none() {
                            stack.push(SiteStep::EnterBinder(MatchedBinder { name: n, bi, ty: d, value: None }, b));
                        }
                        stack.push(SiteStep::Visit(d));
                    }
                    _ => {}
                }
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn rebuild_bound_locals(
    m: &mut impl Core,
    lctx_after_free: crate::meta::Ctx,
    bound: &[Expr],
    bound_info: &[(Expr, Option<Expr>)],
    path: &[MatchedBinder],
    matched_cur: Expr,
    target: Option<&mut Expr>,
    extras: &mut [&mut Expr],
    budget: &mut usize,
) -> Expr {
    if path.is_empty() {
        return matched_cur;
    }
    let old_ids: Vec<u32> = bound.iter().map(|&x| match m.st_ref().get(x) {
        E::FVar(id) => id,
        _ => unreachable!("bound local is an fvar"),
    }).collect();
    m.set_lctx(lctx_after_free);
    let mut new_bound: Vec<Expr> = Vec::with_capacity(path.len());
    for (k, mb) in path.iter().enumerate() {
        let orig_ty = m.st().instantiate_rev(mb.ty, &new_bound[..k]);
        let k_ty = replace_fvars(m.st(), bound_info[k].0, &old_ids[..k], &new_bound[..k]);
        let ty = adopt_if_same(m.st(), k_ty, orig_ty, budget);
        let value = match (bound_info[k].1, mb.value) {
            (Some(kv), Some(ov)) => {
                let kv = replace_fvars(m.st(), kv, &old_ids[..k], &new_bound[..k]);
                let ov = m.st().instantiate_rev(ov, &new_bound[..k]);
                Some(adopt_if_same(m.st(), kv, ov, budget))
            }
            (Some(kv), None) => Some(replace_fvars(m.st(), kv, &old_ids[..k], &new_bound[..k])),
            (None, _) => None,
        };
        new_bound.push(m.push_local(mb.name, ty, value, mb.bi, false));
    }
    if let Some(target) = target {
        *target = replace_fvars(m.st(), *target, &old_ids, &new_bound);
    }
    for extra in extras.iter_mut() {
        **extra = replace_fvars(m.st(), **extra, &old_ids, &new_bound);
    }
    m.st().instantiate_rev(matched_cur, &new_bound)
}

fn binder_ty_matches_under(st: &mut Store, mut source_ty: Expr, bvars: &[Expr], mut kernel_ty: Expr, budget: &mut usize) -> bool {
    while let E::MData(_, inner) = st.get(source_ty) { source_ty = inner; }
    while let E::MData(_, inner) = st.get(kernel_ty) { kernel_ty = inner; }
    if !matches!(st.get(source_ty), E::Let(..)) && !same_head_tag_under(st, source_ty, bvars, kernel_ty) {
        return false;
    }
    if same_up_to_binders_under(st, source_ty, bvars, kernel_ty, budget) {
        return true;
    }
    let z = zeta_reduce(st, source_ty, budget);
    z != source_ty && same_up_to_binders_under(st, z, bvars, kernel_ty, budget)
}

fn adopt_if_same(st: &mut Store, target: Expr, source: Expr, budget: &mut usize) -> Expr {
    if same_up_to_binders(st, target, source, budget) {
        adopt_binders(st, target, source, budget)
    } else {
        target
    }
}

fn levels_equiv(st: &mut Store, a: Level, b: Level) -> bool {
    a == b || st.lv.is_equiv(&st.names, a, b)
}

/// `a` and `b` equal apart from their binders' names, kinds, `MData` annotations, and equivalent universe levels.
fn same_up_to_binders(st: &mut Store, a: Expr, b: Expr, budget: &mut usize) -> bool {
    same_up_to_binders_under(st, a, &[], b, budget)
}

/// Like [`same_up_to_binders`], treating loose `BVar(i)` in `a` (for `i < bvars.len()`) as `bvars[bvars.len() - 1 - i]`
/// without instantiating `a`.
fn same_up_to_binders_under(st: &mut Store, a: Expr, bvars: &[Expr], b: Expr, budget: &mut usize) -> bool {
    let mut seen: FxHashSet<(Expr, Expr, u32)> = FxHashSet::default();
    let mut todo = vec![(a, b, 0u32)];
    while let Some((mut a, mut b, inner)) = todo.pop() {
        while let E::MData(_, x) = st.get(a) { a = x; }
        while let E::MData(_, y) = st.get(b) { b = y; }
        if !bvars.is_empty() && let E::BVar(idx) = st.get(a) && idx >= inner {
            let outer = (idx - inner) as usize;
            if outer < bvars.len() {
                a = bvars[bvars.len() - 1 - outer];
            }
        }
        if (a == b && (bvars.is_empty() || st.ex.lbr(a) <= inner)) || !seen.insert((a, b, inner)) {
            continue;
        }
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        match (st.get(a), st.get(b)) {
            (E::Sort(l1), E::Sort(l2)) => {
                if !levels_equiv(st, l1, l2) { return false; }
            }
            (E::Const(c1, us1), E::Const(c2, us2)) if c1 == c2 => {
                let l1: Vec<Level> = st.lv.list_get(us1).to_vec();
                let l2: Vec<Level> = st.lv.list_get(us2).to_vec();
                if l1.len() != l2.len() || !l1.into_iter().zip(l2).all(|(x, y)| levels_equiv(st, x, y)) {
                    return false;
                }
            }
            (E::App(f, x), E::App(g, y)) => todo.extend([(f, g, inner), (x, y, inner)]),
            (E::Lam(_, _, t, x), E::Lam(_, _, u, y)) | (E::Pi(_, _, t, x), E::Pi(_, _, u, y)) => {
                todo.extend([(t, u, inner), (x, y, inner + 1)]);
            }
            (E::Let(_, t, v, x, _), E::Let(_, u, w, y, _)) => {
                todo.extend([(t, u, inner), (v, w, inner), (x, y, inner + 1)]);
            }
            (E::Proj(s, i, x), E::Proj(t, j, y)) if s == t && i == j => todo.push((x, y, inner)),
            _ => return false,
        }
    }
    true
}

/// Copy binder names, `BinderInfo`, and `Let` `non_dep` flags from `source` onto `target`, preserving `target`'s
/// own structure and universe levels. Assumes `same_up_to_binders(st, target, source)`.
fn adopt_binders(st: &mut Store, target: Expr, source: Expr, budget: &mut usize) -> Expr {
    fn go(st: &mut Store, mut target: Expr, mut source: Expr, memo: &mut FxHashMap<(Expr, Expr), Expr>, budget: &mut usize) -> Expr {
        while let E::MData(_, y) = st.get(source) { source = y; }
        while let E::MData(_, x) = st.get(target) { target = x; }
        if target == source || *budget == 0 {
            return target;
        }
        if let Some(&cached) = memo.get(&(target, source)) {
            return cached;
        }
        *budget -= 1;
        let out = match (st.get(target), st.get(source)) {
            (E::App(kf, ka), E::App(sf, sa)) => {
                let f = go(st, kf, sf, memo, budget);
                let a = go(st, ka, sa, memo, budget);
                if f == kf && a == ka { target } else { st.app(f, a) }
            }
            (E::Lam(_, _, kt, kb), E::Lam(n, bi, st_ty, sb)) => {
                let t = go(st, kt, st_ty, memo, budget);
                let b = go(st, kb, sb, memo, budget);
                st.lam(n, bi, t, b)
            }
            (E::Pi(_, _, kt, kb), E::Pi(n, bi, st_ty, sb)) => {
                let t = go(st, kt, st_ty, memo, budget);
                let b = go(st, kb, sb, memo, budget);
                st.pi(n, bi, t, b)
            }
            (E::Let(_, kt, kv, kb, _), E::Let(n, st_ty, sv, sb, nd)) => {
                let t = go(st, kt, st_ty, memo, budget);
                let v = go(st, kv, sv, memo, budget);
                let b = go(st, kb, sb, memo, budget);
                st.mk(E::Let(n, t, v, b, nd))
            }
            (E::Proj(s, i, kx), E::Proj(_, _, sx)) => {
                let x = go(st, kx, sx, memo, budget);
                if x == kx { target } else { st.mk(E::Proj(s, i, x)) }
            }
            _ => target,
        };
        memo.insert((target, source), out);
        out
    }
    let mut memo = FxHashMap::default();
    go(st, target, source, &mut memo, budget)
}

/// Zeta-reduce `let` expressions and strip `MData` annotations, charging the shared recovery `budget`.
fn zeta_reduce(st: &mut Store, e: Expr, budget: &mut usize) -> Expr {
    fn go(st: &mut Store, e: Expr, memo: &mut FxHashMap<Expr, Expr>, budget: &mut usize) -> Expr {
        if *budget == 0 {
            return e;
        }
        if let Some(&cached) = memo.get(&e) {
            return cached;
        }
        *budget -= 1;
        let out = match st.get(e) {
            E::MData(_, x) => go(st, x, memo, budget),
            E::Let(_, _, v, b, _) => {
                let v = go(st, v, memo, budget);
                let inst = st.instantiate1(b, v);
                go(st, inst, memo, budget)
            }
            E::App(f, a) => {
                let f2 = go(st, f, memo, budget);
                let a2 = go(st, a, memo, budget);
                if f2 == f && a2 == a { e } else { st.app(f2, a2) }
            }
            E::Lam(n, bi, t, b) => {
                let t2 = go(st, t, memo, budget);
                let b2 = go(st, b, memo, budget);
                if t2 == t && b2 == b { e } else { st.lam(n, bi, t2, b2) }
            }
            E::Pi(n, bi, t, b) => {
                let t2 = go(st, t, memo, budget);
                let b2 = go(st, b, memo, budget);
                if t2 == t && b2 == b { e } else { st.pi(n, bi, t2, b2) }
            }
            E::Proj(s, i, x) => {
                let x2 = go(st, x, memo, budget);
                if x2 == x { e } else { st.mk(E::Proj(s, i, x2)) }
            }
            _ => e,
        };
        memo.insert(e, out);
        out
    }
    let mut memo = FxHashMap::default();
    go(st, e, &mut memo, budget)
}

/// Drop what `read` added and restore the local context.
fn release<C: Core>(rt: &mut Rt<H<C>>, r: Read) {
    rt.elab().m.set_lctx(r.saved);
    rt.elab().m.truncate_aux(r.aux);
    for c in r.provisional {
        rt.host.exts.consts.remove(&c.name.0);
    }
}

/// Log the kernel exception `rep` at the command `stx` with the command context `cctx` and state reference `csref`:
/// Lean's message of it, its terms in the local context of its locals.
pub(super) fn log<C: Core>(rt: &mut Rt<H<C>>, stx: Ref<'_, lean_rt::views::Syntax>, cctx: Ref<'_, lean_rt::views::CommandContext>,
    csref: Ref<'_, lean_rt::view::StRef<lean_rt::views::CommandState>>, rep: &KernelReport,
) -> R<Obj<lean_rt::view::IoResult<Any>>> {
    let r = read(rt, &rep.report, &rep.source);
    if cctx.suppress_elab_errors() {
        rt.elab().messages.push_suppressed_kernel_refusal(format!("(kernel) {}", r.msg));
    }
    let lctx_native = rt.elab().m.lctx();
    let out = (|| {
        let lctx = state::lean_lctx(rt, lctx_native)?;
        let exprs: Vec<_> = r.exprs.iter().map(|&x| handles::term(&mut rt.host, x)).collect();
        let names: Vec<_> = r.name.iter().map(|&n| syntax::lean_name_owned(&mut rt.host, n)).collect();
        // The kernel's view of the environment, as stock's exception carries `Environment.checked`.
        let env_root = env::checked_environment(rt, &r.provisional)?;
        let (exprs, names) = (Obj::array_of(exprs.into_iter()), Obj::array_of(names.into_iter()));
        let kind = Obj::<lean_rt::view::Nat>::small(r.kind);
        rt.elab().m.set_lctx(r.saved);
        lean_rt::calls::log_kernel_exception(rt, stx, env_root.into_obj().borrow(), lctx, kind.borrow(), names.borrow(), exprs.borrow(),
            Obj::string_of(&r.msg), cctx, csref, lean_rt::typed::Erased)
    })();
    release(rt, r);
    out
}

/// `Leap.kernelException`: the kernel's exception of `kind` with its names, terms and message, in the Lean local
/// context `lctx` and the kernel's view of the environment `env_root` (as stock's exception carries
/// `Environment.checked`), owned.
fn lean_exception<C: Core>(
    rt: &mut Rt<H<C>>, env_root: env::State, lctx: Obj<lean_rt::views::LocalContext>, kind: usize,
    names: Vec<Obj<lean_rt::views::Name>>, exprs: Vec<Obj<lean_rt::views::Expr>>, msg: &str,
) -> R<Obj> {
    let (names, exprs) = (Obj::array_of(names.into_iter()), Obj::array_of(exprs.into_iter()));
    let kind = Obj::<lean_rt::view::Nat>::small(kind);
    lean_rt::calls::kernel_exception(rt, env_root.into_obj().borrow(), lctx, kind.borrow(), names.borrow(), exprs.borrow(), Obj::string_of(msg))
}

/// `Leap.kernelError` of the kernel exception `ex` (owned) under the options `opts` (borrowed).
fn lean_error<C: Core>(rt: &mut Rt<H<C>>, ex: Obj, opts: Ref<'_, lean_rt::views::Options>) -> R<Obj> {
    lean_rt::calls::kernel_error(rt, ex, opts.to_owned())
}

/// The Lean `Kernel.Exception` of `rep` (`Leap.kernelException`), or of the kernel's message `text` when it has no
/// structured exception (`Kernel.Exception.other`).
pub(super) fn exception_object<C: Core>(rt: &mut Rt<H<C>>, rep: Option<&KernelReport>, text: &str) -> R<Obj> {
    // An internal failure cannot be caught as a declaration or query refusal.
    if let Some(reason) = rt.elab().m.kernel_internal_failure() { return lean_rt::interp::trap(reason); }
    let Some(rep) = rep else {
        let env_root = env::checked_environment(rt, &[])?;
        let lctx = state::lean_lctx(rt, crate::meta::Ctx::default())?;
        return lean_exception(rt, env_root, lctx, 12, Vec::new(), Vec::new(), text);
    };
    let r = read(rt, &rep.report, &rep.source);
    let out = (|| {
        // The kernel's view of the environment, including provisional constants the kernel installed before refusing.
        let env_root = env::checked_environment(rt, &r.provisional)?;
        let lctx_native = rt.elab().m.lctx();
        let lctx = state::lean_lctx(rt, lctx_native)?;
        let exprs = r.exprs.iter().map(|&x| handles::term(&mut rt.host, x)).collect();
        let names = r.name.into_iter().map(|n| syntax::lean_name_owned(&mut rt.host, n)).collect();
        lean_exception(rt, env_root, lctx, r.kind, names, exprs, &r.msg)
    })();
    release(rt, r);
    out
}

/// The kernel's `invalidProj` exception for the Lean projection `proj` in the Lean local context `lctx` (both borrowed):
/// `Leap.kernelException`, owned.
pub(super) fn invalid_projection<C: Core>(rt: &mut Rt<H<C>>, lctx: Ref<'_, lean_rt::views::LocalContext>, proj: Obj<lean_rt::views::Expr>) -> R<Obj> {
    // The kernel's view of the environment, as stock's exception carries `Environment.checked`.
    let env_root = env::checked_environment(rt, &[])?;
    lean_exception(rt, env_root, lctx.to_owned(), 10, Vec::new(), vec![proj], "")
}

/// The kernel's exception for a declaration `name` whose term `e` has metavariables (`declHasMVars`, `kind` 3) or free
/// variables (`declHasFVars`, 4): `Leap.kernelException`, owned.
pub(super) fn decl_term_exception<C: Core>(rt: &mut Rt<H<C>>, kind: usize, name: Name, e: Expr) -> R<Obj> {
    // The kernel's view of the environment, as stock's exception carries `Environment.checked`.
    let env_root = env::checked_environment(rt, &[])?;
    let lctx_native = rt.elab().m.lctx();
    let lctx = state::lean_lctx(rt, lctx_native)?;
    let (term, name) = (handles::term(&mut rt.host, e), syntax::lean_name_owned(&mut rt.host, name));
    lean_exception(rt, env_root, lctx, kind, vec![name], vec![term], "")
}

/// The text of the kernel's refusal of `name` for its term `e` (`decl_term_exception`), as `addDecl`'s error prints it
/// under the options `opts` (borrowed), without its `(kernel) ` lead, which the refusal's report adds.
pub(super) fn decl_term_text<C: Core>(rt: &mut Rt<H<C>>, kind: usize, name: Name, e: Expr, opts: Ref<'_, lean_rt::views::Options>) -> R<String> {
    let ex = decl_term_exception(rt, kind, name, e)?;
    let err = lean_error(rt, ex, opts)?;
    let Ok(text) = lean_rt::calls::exception_to_string(rt, err.borrow(), lean_rt::typed::Erased)?.into_result() else {
        return lean_rt::interp::trap("formatting a kernel exception failed");
    };
    let text = text.borrow().as_str();
    Ok(text.strip_prefix("(kernel) ").unwrap_or(text).to_owned())
}

/// Record a synchronous `addDecl` kernel error's `MessageData` so `Lean.logAt` / `Lean.Elab.logException`
/// can detect if `Lean.MessageData.hasSyntheticSorry` suppresses the diagnostic.
fn record_sync_kernel_refusal<C: Core>(rt: &mut Rt<H<C>>, err: Ref<'_>, reason: String) {
    if matches!(err.object_kind(), ObjKind::Ctor(0)) && err.num_objs() >= 2 {
        rt.host.sync_kernel_refusals.push((err.field(1).to_owned(), reason));
    }
}

/// The error result of Lean's `addDecl` for a declaration `name` whose term `e` the kernel refuses for its
/// metavariables (`declHasMVars`, `kind` 3) or its free variables (`declHasFVars`, 4), under the options `opts`
/// (borrowed): `throwKernelException`'s error, `Leap.kernelError`.
pub(super) fn decl_term_error<C: Core>(rt: &mut Rt<H<C>>, kind: usize, name: Name, e: Expr, opts: Ref<'_, lean_rt::views::Options>) -> R<Obj<lean_rt::view::IoResult<Any>>> {
    let ex = decl_term_exception(rt, kind, name, e)?;
    let err = lean_error(rt, ex, opts)?;
    let desc = if kind == 3 { "declaration has metavariables" } else { "declaration has free variables" };
    let reason = format!("(kernel) {}: {desc}", rt.elab().m.st_ref().names.display(name));
    record_sync_kernel_refusal(rt, err.borrow(), reason);
    Ok(Obj::<lean_rt::view::IoResult<Any>>::error(err))
}

/// The error result of Lean's `addDecl` for the kernel's refusal `rep` (or its message `text`) under the options
/// `opts` (borrowed): `throwKernelException`'s error, `Leap.kernelError`.
pub(super) fn kernel_error<C: Core>(rt: &mut Rt<H<C>>, rep: Option<&KernelReport>, text: &str, opts: Ref<'_, lean_rt::views::Options>) -> R<Obj<lean_rt::view::IoResult<Any>>> {
    kernel_result::<C, Any>(rt, rep, text, opts)
}

/// [`kernel_error`] at the result type `T`.
pub(super) fn kernel_result<C: Core, T>(rt: &mut Rt<H<C>>, rep: Option<&KernelReport>, text: &str, opts: Ref<'_, lean_rt::views::Options>) -> R<Obj<lean_rt::view::IoResult<T>>> {
    let ex = exception_object(rt, rep, text)?;
    let err = lean_error(rt, ex, opts)?;
    let reason = if !text.is_empty() {
        if text.starts_with("(kernel)") { text.to_owned() } else { format!("(kernel) {text}") }
    } else if let Some(rep) = rep {
        match &rep.report.exception {
            Exception::Other(m) if !m.is_empty() => format!("(kernel) {m}"),
            _ => "(kernel) declaration refused".to_owned(),
        }
    } else {
        "(kernel) declaration refused".to_owned()
    };
    record_sync_kernel_refusal(rt, err.borrow(), reason);
    Ok(Obj::<lean_rt::view::IoResult<T>>::error(err))
}

/// Log the kernel's refusal `rep` of a declaration checked after its command, at `reference` (Lean's message of the
/// exception, `Leap.nativeKernelMessage`).
pub(in crate::elab) fn log_refusal<C: Core>(
    e: &mut crate::elab::Elab<C>, reference: &crate::syntax::Syntax, rep: &Report, source: &RefusalSource,
) -> crate::meta::R<()> {
    let Some(mut meta) = super::Meta::enter(e) else {
        return Err(crate::meta::Ex::trap(lean_rt::interp::Trap(
            "kernel refusal formatting requires the meta layer".into(),
        )));
    };
    let rt = &mut meta.rt;
    let result = (|| -> crate::meta::R<()> {
        let r = read(rt, rep, source);
        let lctx_native = rt.elab().m.lctx();
        let out = (|| -> crate::meta::R<()> {
            let env_root = env::checked_environment(rt, &r.provisional).map_err(crate::meta::Ex::trap)?;
            let lctx = state::lean_lctx(rt, lctx_native).map_err(crate::meta::Ex::trap)?;
            let exprs: Vec<_> = r.exprs.iter().map(|&x| handles::term(&mut rt.host, x)).collect();
            let names: Vec<_> = r.name.into_iter().map(|n| syntax::lean_name_owned(&mut rt.host, n)).collect();
            let (exprs, names) = (Obj::array_of(exprs.into_iter()), Obj::array_of(names.into_iter()));
            let (msg, kind) = (Obj::string_of(&r.msg), Obj::<lean_rt::view::Nat>::small(r.kind));
            super::with_diagnostic_run(rt, |rt| {
                super::messages::run_frame(rt, reference, lctx_native, &r.exprs, |rt, spec| {
                    lean_rt::calls::native_kernel_message(rt, spec, env_root.into_obj(), lctx, kind, names, exprs, msg, lean_rt::typed::Erased)
                })
            }).map(drop)
        })();
        release(rt, r);
        out
    })();
    drop(meta);
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::typed::Value;
    use lean_rt::view::StRef;

    #[test]
    fn let_site_distinguishes_same_type_different_values() {
        let mut st = Store::empty();
        let nat_n = st.names.of("Nat");
        let mk_choose_n = st.names.of("mkChoose");
        let pair_n = st.names.of("pair");
        let nat = st.cnst(nat_n, &[]);
        let mk_choose = st.cnst(mk_choose_n, &[]);
        let pair = st.cnst(pair_n, &[]);
        let z0 = st.nat_lit(0);
        let z1 = st.nat_lit(1);
        let first_n = st.names.of("firstLet");
        let second_n = st.names.of("secondLet");
        let bv0 = st.bvar(0);
        let body = {
            let c = st.app(mk_choose, bv0);
            st.app(c, z0)
        };
        let let1 = st.mk(E::Let(first_n, nat, z0, body, false));
        let let2 = st.mk(E::Let(second_n, nat, z1, body, false));
        let root = {
            let p = st.app(pair, let1);
            st.app(p, let2)
        };
        let k_fv = st.fvar(42);
        let target = {
            let c = st.app(mk_choose, k_fv);
            st.app(c, z0)
        };
        let mut path = Vec::new();
        let mut seen = FxHashSet::default();
        let mut budget = MAX_RECOVERY_WORK;
        let mut let_insts = MAX_LET_BODY_INSTS;
        let hit = find_expr_site(&mut st, root, &[k_fv], &[(nat, Some(z1))], target, &mut path, &mut seen, &mut budget, &mut let_insts);
        assert!(hit.is_some(), "must match second let with value 1");
        assert_eq!(path.len(), 1);
        assert_eq!(path[0].name, second_n, "must not match first let whose value is 0");
    }

    #[test]
    fn site_recovery_does_not_guess_when_target_is_absent() {
        let mut st = Store::empty();
        let nat_n = st.names.of("Nat");
        let helper_n = st.names.of("helper");
        let other_n = st.names.of("other");
        let nat = st.cnst(nat_n, &[]);
        let helper = st.cnst(helper_n, &[]);
        let other = st.cnst(other_n, &[]);
        let outer_n = st.names.of("outerParam");
        let inner_n = st.names.of("innerParam");
        let bv0 = st.bvar(0);
        let inner_lam = st.lam(inner_n, BI::Default, nat, bv0);
        let call = st.app(helper, inner_lam);
        let root = st.lam(outer_n, BI::Default, nat, call);

        let mut m = crate::meta::Meta::new(st, crate::env::Env::new(Vec::new()), crate::info::Info::default());
        let lctx0 = m.lctx();
        let synth_n = m.st().names.of("_x_0");
        let k_fv = m.push_local(synth_n, nat, None, BI::Default, false);
        let mut target = m.st().app(other, k_fv);
        let mut budget = MAX_RECOVERY_WORK;
        recover_site_expr(&mut m, &[root], lctx0, &[k_fv], &[(nat, None)], &mut target, &mut [], &mut budget);

        let E::FVar(id) = m.st_ref().get(k_fv) else { unreachable!() };
        assert_eq!(m.local_name(m.lctx(), id), synth_n, "must keep _x_0 instead of guessing outerParam");
    }

    #[test]
    fn site_recovery_bounds_total_work_on_exponential_dag_and_deep_binders() {
        let mut st = Store::empty();
        let nat_n = st.names.of("Nat");
        let combine_n = st.names.of("combine");
        let f_n = st.names.of("f");
        let miss_n = st.names.of("neverAppears");
        let nat = st.cnst(nat_n, &[]);
        let combine = st.cnst(combine_n, &[]);
        let f = st.cnst(f_n, &[]);
        let miss = st.cnst(miss_n, &[]);
        let x_name = st.names.of("x");

        // 1. 30-level binary DAG (2^30 tree paths) under 8 matching binders.
        let mut dag = st.bvar(7);
        for _ in 0..30 {
            let p = st.app(combine, dag);
            dag = st.app(p, dag);
        }
        let mut dag_root = dag;
        for _ in 0..8 {
            dag_root = st.lam(x_name, BI::Default, nat, dag_root);
        }
        let dag_bound: Vec<Expr> = (0..8).map(|i| st.fvar(100 + i)).collect();
        let dag_info: Vec<(Expr, Option<Expr>)> = (0..8).map(|_| (nat, None)).collect();
        let dag_target = st.app(miss, dag_bound[7]);

        let t0 = std::time::Instant::now();
        let mut path = Vec::new();
        let mut seen = FxHashSet::default();
        let mut budget = MAX_RECOVERY_WORK;
        let mut let_insts = MAX_LET_BODY_INSTS;
        let hit = find_expr_site(&mut st, dag_root, &dag_bound, &dag_info, dag_target, &mut path, &mut seen, &mut budget, &mut let_insts);
        let dag_ms = t0.elapsed().as_secs_f64() * 1e3;
        assert!(hit.is_none());
        assert!(budget > 0, "DAG deduplication should visit only O(nodes), remaining budget={budget}");

        // 2. 500 nested matching binders wrapping a 20,000-node deep App chain (10M pairs if naively instantiated).
        let mut chain = st.bvar(499);
        for _ in 0..20_000 {
            chain = st.app(f, chain);
        }
        let mut deep_root = chain;
        for _ in 0..500 {
            deep_root = st.lam(x_name, BI::Default, nat, deep_root);
        }
        let deep_bound: Vec<Expr> = (0..500).map(|i| st.fvar(200 + i)).collect();
        let deep_info: Vec<(Expr, Option<Expr>)> = (0..500).map(|_| (nat, None)).collect();
        let deep_target = st.app(f, miss);

        let t1 = std::time::Instant::now();
        path.clear();
        seen.clear();
        let mut deep_budget = MAX_RECOVERY_WORK;
        let mut deep_insts = MAX_LET_BODY_INSTS;
        let hit2 = find_expr_site(&mut st, deep_root, &deep_bound, &deep_info, deep_target, &mut path, &mut seen, &mut deep_budget, &mut deep_insts);
        let deep_ms = t1.elapsed().as_secs_f64() * 1e3;
        assert!(hit2.is_none());

        // 3. Adversarial tree exceeding the budget: 60,000 distinct App nodes under matching head tag.
        let mut wide = st.nat_lit(0);
        for i in 1..60_000u64 {
            let lit = st.nat_lit(i);
            wide = st.app(wide, lit);
        }
        let t2 = std::time::Instant::now();
        path.clear();
        seen.clear();
        let mut wide_budget = MAX_RECOVERY_WORK;
        let mut wide_insts = MAX_LET_BODY_INSTS;
        let hit3 = find_expr_site(&mut st, wide, &[], &[], deep_target, &mut path, &mut seen, &mut wide_budget, &mut wide_insts);
        let wide_ms = t2.elapsed().as_secs_f64() * 1e3;
        assert!(hit3.is_none());
        assert_eq!(wide_budget, 0, "work budget must cap traversal on oversized terms");
        eprintln!("kernel_exception worst-case recovery: dag30={dag_ms:.2}ms (rem={budget}), deep500x20k={deep_ms:.2}ms (rem={deep_budget}), wide60k={wide_ms:.2}ms (rem={wide_budget})");
        assert!(dag_ms < 200.0 && deep_ms < 200.0 && wide_ms < 200.0,
            "worst-case recovery took too long: dag={dag_ms:.2}ms deep={deep_ms:.2}ms wide={wide_ms:.2}ms");
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn boundary_helpers_release_the_callers_context_and_command_reference() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let spec = super::super::frame::spec(rt, super::super::frame::FrameIn {
                    lctx: crate::meta::Ctx(0), roots: &[], ref_stx: Obj::<lean_rt::views::Syntax>::missing(), command: false,
                }).unwrap().erase();
                let f = super::super::fun(rt, "Leap.FrameSpec.coreContext");
                let out = rt.call_values(f, vec![Value::Obj(spec.clone()), Value::Obj(Obj::scalar(0))]).unwrap();
                let core_ctx = env::est_value_obj(rt, out, "core context").unwrap().downcast::<lean_rt::views::CoreContext>().unwrap();
                let f = super::super::fun(rt, "Leap.FrameSpec.coreState");
                let state = rt.call_values(f, vec![Value::Obj(spec.clone()), Value::Obj(Obj::scalar(0))]).unwrap();
                let core_ref = Obj::<StRef<lean_rt::views::CoreState>>::unattached(state.downcast().unwrap());
                let references = core_ctx.borrow().ref_count();
                for _ in 0..3 {
                    super::super::options::with_core(rt, core_ctx.borrow(), core_ref.borrow(), |_| Ok(())).unwrap().unwrap();
                    assert_eq!(core_ctx.borrow().ref_count(), references, "an option query must borrow its context");
                }
                let f = super::super::fun(rt, "Leap.FrameSpec.command");
                let out = rt.call_values(f, vec![Value::Obj(spec.clone()), Value::Obj(Obj::scalar(0))]).unwrap();
                let pair = env::est_value_obj(rt, out, "command state").unwrap();
                let (ctx, state) = (pair.borrow().field(0), pair.borrow().field(1));
                let reference = Obj::<StRef<lean_rt::views::CommandState>>::unattached(state.to_owned().downcast().unwrap());
                let references = ctx.ref_count();
                for _ in 0..3 {
                    let f = super::super::fun(rt, "Leap.parserEntriesCommand._boxed");
                    let closure = super::super::closure(rt, f).unwrap();
                    let empty = Obj::array(std::iter::empty());
                    let out: Obj = rt.apply_obj(closure, [empty, Obj::scalar(0), ctx.to_owned(), reference.clone().erase(), Obj::scalar(0)]).unwrap();
                    assert_eq!(out.borrow().tag(), 0);
                    assert_eq!(reference.borrow().ref_count(), 1, "a command closure must consume its arguments");
                    assert_eq!(ctx.ref_count(), references);
                }
                for name in ["Leap.parserEntriesCommand", "Leap.recordUsedSyntaxKinds"] {
                    let f = super::super::fun(rt, name);
                    let empty = Obj::array(std::iter::empty());
                    let closure = super::super::partial(rt, f, vec![empty]).unwrap();
                    let out: Obj = rt.apply_obj(closure, [Obj::scalar(0), ctx.to_owned(), reference.clone().erase(), Obj::scalar(0)]).unwrap();
                    assert_eq!(out.borrow().tag(), 0);
                    assert_eq!(reference.borrow().ref_count(), 1, "partial({name}) must box and consume its arguments");
                    assert_eq!(ctx.ref_count(), references);
                }
                let environment = env::environment(rt, crate::name::Name::ANON).unwrap();
                for name in ["Leap.commandOptions", "Lean.Name.isAnonymous"] {
                    let name_obj = Obj::<lean_rt::views::Name>::of_str(name);
                    let result = env::eval_const_at(rt, environment.ref_handle(), name_obj.borrow()).unwrap();
                    assert_eq!(result.borrow().tag(), 1);
                    let closure = result.borrow().field(0).to_owned();
                    let input = if name == "Leap.commandOptions" { state } else { name_obj.borrow().erase() };
                    let references = input.ref_count();
                    let value: Obj = rt.apply_obj(closure, [input.to_owned()]).unwrap();
                    assert_eq!(input.ref_count(), references, "evalConst closures consume their arguments");
                    if input.same(name_obj.borrow().erase()) { assert!(value.borrow().same(Ref::scalar(0))); }
                }
                drop(environment);
                let report = KernelReport::without_source(Report { names: Vec::new(), levels: Vec::new(), terms: Vec::new(),
                    locals: Vec::new(), bound: 0, provisional: Vec::new(), exception: Exception::Other("a kernel error".into()) });
                let cctx = pair.borrow().field(0).downcast::<lean_rt::views::CommandContext>().unwrap();
                let csref = reference.borrow();
                for _ in 0..3 {
                    let out = log(rt, Obj::<lean_rt::views::Syntax>::missing().borrow(), cctx, csref, &report).unwrap();
                    assert_eq!(out.borrow().tag(), 0);
                    assert_eq!(reference.borrow().ref_count(), 1, "logging must borrow the command reference");
                }
                drop(reference);
                drop(pair);
                drop(core_ref);
                drop(core_ctx);
                drop(spec);
                rt.host.reducibility.clear();
                env::enter_module(rt, &[], &[], |_| true);
                assert_eq!(rt.host.exts.memory_counts()["realizationContexts"], 0,
                    "a finished command must not keep its imported environment alive");
            });
        }).unwrap().join().unwrap();
    }
}
