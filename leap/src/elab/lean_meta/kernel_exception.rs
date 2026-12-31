//! A kernel refusal as Lean reports it: the kernel's structured exception ([`Report`]) read back into the engine's
//! terms, in the local context of the exception's locals, and logged through Lean's
//! `Kernel.Exception.toMessageData` (`LeapMeta.logKernelException`), whose text `#guard_msgs` compares.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::{MetaHost, env, handles, state, syntax};
use crate::core::{Core, KernelReport, RefusalSource};
use crate::env::{Const, Kind, Store};
use crate::expr::{BI, E, Expr};
use crate::kernel::report::{Binder, Exception, Level as RLevel, Part, Report, Term};
use crate::level::Level;
use crate::meta::Transparency;
use crate::name::Name;
use lean_rt::interp::{R, Rt, Trap};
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
            Term::Let(b, t, v, body, nd) => {
                let (n, _) = self.binder(m, b, i as usize);
                let (t, v, body) = (self.term(m, t), self.term(m, v), self.term(m, body));
                m.st().mk(E::Let(n, t, v, body, nd))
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

fn read<C: Core>(rt: &mut Rt<H<C>>, rep: &Report, source: &RefusalSource) -> Result<Read, crate::meta::Ex> {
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
    let mut budget = RecoveryBudget::new();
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
            let ty = adopt_if_same(e.m.st(), k_ty, orig_ty, &mut budget.work);
            let value = match (k_val, orig_val) {
                (Some(kv), Some(ov)) => Some(adopt_if_same(e.m.st(), kv, ov, &mut budget.work)),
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
    // Run all recovery reductions on an isolated counter with a small cap so error formatting never
    // spends the command's own budget and never stalls on expensive arguments (e.g. `Nat.fib 35`).
    let (hb_mark, saved_max_hb, saved_synth_hb) = {
        let eng = rt.elab().m.engine();
        let mark = eng.enter_realization_heartbeats();
        let max_hb = std::mem::replace(&mut eng.opts.max_heartbeats, RECOVERY_REDUCTION_LIMIT);
        let synth_hb = std::mem::replace(&mut eng.opts.synth_max_heartbeats, RECOVERY_REDUCTION_LIMIT);
        (mark, max_hb, synth_hb)
    };
    // The kernel's environment at the refusal: the constants it installed provisionally, kept temporarily in the
    // engine while formatting / type-inferring mismatch terms and attached to the exception's checked environment
    // overlay so callers catching the exception still see them after `release`.
    let aux = rt.elab().m.aux_len();
    let mut provisional = Vec::with_capacity(rep.provisional.len());
    let mut kinds = match rep.provisional.first() {
        Some(&(first, ..)) => {
            let installed: Vec<Name> = rep.provisional.iter().map(|&(n, ..)| r.names[n as usize]).collect();
            provisional_kinds(&mut rt.elab().m, source, r.names[first as usize], &installed)
        }
        None => FxHashMap::default(),
    };
    for (n, ps, ty) in &rep.provisional {
        let e = rt.elab();
        let cname = r.names[*n as usize];
        let mut ty = r.term(&mut e.m, *ty);
        if let Some(orig) = find_decl(&e.m, source, cname).cloned() {
            ty = adopt_with_whnf(&mut e.m, ty, orig.ty, &mut budget);
        }
        let c = crate::env::Const {
            name: cname,
            lparams: ps.iter().map(|&p| r.names[p as usize]).collect(),
            ty,
            kind: crate::env::Kind::Axiom,
            unsafe_: false,
        };
        e.m.add_aux(c.clone(), crate::modules::Exported::Absent);
        // The exception's environment has it as the kernel had. A recursor's rules are not in the report.
        provisional.push(match kinds.remove(&cname) {
            Some((kind, unsafe_)) => crate::env::Const { kind, unsafe_, ..c },
            None => c,
        });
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
                expected = adopt_with_whnf(&mut e.m, expected, decl.ty, &mut budget);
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
                expr = recover_decl_expr(e.m.st(), expr, &decl, &mut budget.work);
            }
            (3, Some(decl_name), vec![expr], "")
        }
        Exception::DeclHasFVars { name, expr } => {
            let mut expr = term(*expr);
            let decl_name = r.names[*name as usize];
            if let Some(decl) = find_decl(&e.m, source, decl_name).cloned() {
                expr = recover_decl_expr(e.m.st(), expr, &decl, &mut budget.work);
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
        Exception::LetTypeMismatch { name, given_type, expected_type, let_type, let_value } => {
            let mut given = term(*given_type);
            let mut expected = term(*expected_type);
            let mut let_name = r.names[*name as usize];
            let raw_let_type = let_type.map(|i| r.term(&mut e.m, i));
            let raw_let_value = let_value.map(|i| r.term(&mut e.m, i));
            recover_site_let(
                &mut e.m,
                &roots,
                lctx_after_free,
                &bound,
                &bound_info,
                &mut let_name,
                &mut given,
                &mut expected,
                raw_let_type,
                raw_let_value,
                &mut budget,
            );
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
                ty = adopt_with_whnf(&mut e.m, ty, decl.ty, &mut budget);
            }
            (11, Some(decl_name), vec![ty], "")
        }
        Exception::Other(m) => (12, None, vec![], m.as_str()),
        Exception::DeterministicTimeout => (13, None, vec![], ""),
        Exception::ExcessiveMemory => (14, None, vec![], ""),
        Exception::DeepRecursion => (15, None, vec![], ""),
        Exception::Interrupted => (16, None, vec![], ""),
    };
    {
        let eng = rt.elab().m.engine();
        eng.opts.max_heartbeats = saved_max_hb;
        eng.opts.synth_max_heartbeats = saved_synth_hb;
        eng.leave_realization_heartbeats(hb_mark);
    }
    let out = Read { kind, name, exprs, msg: msg.to_string(), saved, aux, provisional };
    if let Some(ex) = budget.interrupted {
        release(rt, out);
        return Err(ex);
    }
    Ok(out)
}

/// A type of an inductive declaration as the kernel checks it.
struct BlockType {
    name: Name,
    nindices: u32,
    ctors: Vec<(Name, Expr)>,
    flags: crate::env::InductFlags,
}

/// The kinds of the types and constructors that the kernel installs for the inductive declaration with the type `first`,
/// auxiliary ones of nested occurrences among them, and whether they are unsafe: what Lean's `add_inductive_fn` gives
/// them (`declare_inductive_types`, `declare_constructors`, `src/kernel/inductive.cpp`). `installed` has the names of all
/// constants the kernel had installed. Without auxiliary types, it had come to installing the declaration itself with its
/// nested occurrences restored, whose types name only each other (`environment::add_inductive`). None when `source` does
/// not have the declaration.
fn provisional_kinds(m: &mut impl Core, source: &RefusalSource, first: Name, installed: &[Name]) -> FxHashMap<Name, (Kind, bool)> {
    let block = (|| {
        let decl = |name: Name| source.decls.iter().find(|c| c.name == name);
        let first = decl(first)?;
        let Kind::Induct { nparams, all, .. } = &first.kind else { return None };
        let types = all.iter().map(|&name| {
            let Kind::Induct { nindices, ctors, flags, .. } = &decl(name)?.kind else { return None };
            let ctors = ctors.iter().map(|&c| Some((c, decl(c)?.ty))).collect::<Option<_>>()?;
            Some(BlockType { name, nindices: *nindices, ctors, flags: *flags })
        }).collect::<Option<Vec<_>>>()?;
        Some((*nparams, first.lparams.clone(), first.unsafe_, types))
    })();
    let Some((nparams, lparams, unsafe_, mut types)) = block else { return FxHashMap::default() };
    let own = types.len();
    if eliminate_nested(m, nparams, &lparams, &mut types).is_none() { return FxHashMap::default() }
    let mut all: Vec<Name> = types.iter().map(|t| t.name).collect();
    let st = m.st_ref();
    let mentions = |e: Expr| st.find_const(e, &mut |n| all.contains(&n)).is_some();
    let domains = |mut ty: Expr| std::iter::from_fn(move || {
        let E::Pi(_, _, domain, body) = st.get(ty) else { return None };
        ty = body;
        Some(domain)
    });
    let mut fields = types.iter().flat_map(|t| &t.ctors).flat_map(|&(_, ty)| domains(ty));
    let is_rec = fields.any(mentions);
    let restored_nested = types.len() > own && !all[own..].iter().any(|t| installed.contains(t));
    if restored_nested { all.truncate(own); }
    let has_ctor = types.iter().flat_map(|t| &t.ctors).any(|&(c, _)| installed.contains(&c));
    let mut kinds = FxHashMap::default();
    for t in &types {
        for (cidx, &(name, ty)) in t.ctors.iter().enumerate() {
            let nfields = (domains(ty).count() as u32).saturating_sub(nparams);
            kinds.insert(name, (Kind::Ctor { induct: t.name, cidx: cidx as u32, nparams, nfields }, unsafe_));
        }
        let ctors = t.ctors.iter().map(|&(name, _)| name).collect();
        // Inductive formers are declared as temporary axioms while checking constructors, and become
        // `Induct` declarations only after constructor checks pass or nested types are restored.
        let kind = if restored_nested || has_ctor {
            Kind::Induct { nparams, nindices: t.nindices, all: all.clone(), ctors, is_rec, flags: t.flags,
                nnested: (types.len() - own) as u32 }
        } else {
            Kind::Axiom
        };
        kinds.insert(t.name, (kind, unsafe_));
    }
    kinds
}

/// A declaration whose types a nested occurrence can be of: its number of parameters, and of each type the constant and the
/// constructors.
struct Container {
    nparams: usize,
    types: Vec<(Const, Vec<Const>)>,
}

impl Container {
    /// The declaration of the inductive type `name` of the environment.
    fn of(m: &impl Core, name: Name) -> Option<Self> {
        let Kind::Induct { nparams, all, .. } = &m.env_get(name)?.kind else { return None };
        let types = all.iter().map(|&t| {
            let ty = m.env_get(t)?;
            let Kind::Induct { ctors, .. } = &ty.kind else { return None };
            Some((ty.clone(), ctors.iter().map(|&c| m.env_get(c).cloned()).collect::<Option<_>>()?))
        }).collect::<Option<_>>()?;
        Some(Self { nparams: *nparams as usize, types })
    }
}

/// Lean's `elim_nested_inductive_fn` (`src/kernel/inductive.cpp`): replace each nested occurrence `I As` in the
/// constructors of `types`, a declaration with `nparams` parameters, by an auxiliary type with the same parameters. There
/// is one for each type of `I`'s declaration, added to `types`, whose constructors are then treated alike. None for a
/// declaration that Lean refuses here.
fn eliminate_nested(m: &mut impl Core, nparams: u32, lparams: &[Name], types: &mut Vec<BlockType>) -> Option<()> {
    let nested = m.st().names.str(Name::ANON, "_nested");
    let levels: Vec<Level> = lparams.iter().map(|&p| m.st().lv.param(p)).collect();
    // Each `I As`, with the declaration's parameters loose, and its auxiliary type. As in Lean, `I As` is the same with
    // other binder names.
    let mut known: Vec<(Expr, Name)> = Vec::new();
    let mut containers: FxHashMap<Name, Option<Container>> = FxHashMap::default();
    let mut at = 0;
    while at < types.len() {
        for c in 0..types[at].ctors.len() {
            let mut ty = types[at].ctors[c].1;
            m.st_ref().find_const(ty, &mut |n| { containers.entry(n).or_insert_with(|| Container::of(m, n)); false });
            let mut params = Vec::with_capacity(nparams as usize);
            for _ in 0..nparams {
                let E::Pi(x, bi, domain, body) = m.st_ref().get(ty) else { return None };
                params.push((x, bi, domain));
                ty = body;
            }
            let over_params = |st: &mut Store, ty: Expr| params.iter().rev().fold(ty, |ty, &(x, bi, domain)| st.pi(x, bi, domain, ty));
            let mut refused = false;
            let replaced = m.st().replace(ty, &mut |st, e, depth| {
                let (f, args) = st.app_args(e);
                let E::Const(name, us) = st.get(f) else { return None };
                let container = containers.get(&name)?.as_ref()?;
                let (of, indices) = args.split_at_checked(container.nparams)?;
                if !of.iter().any(|&a| st.find_const(a, &mut |n| types.iter().any(|t| t.name == n)).is_some()) { return None; }
                if of.iter().any(|&a| st.has_loose_bvar_below(a, depth)) {
                    refused = true;
                    return Some(e);
                }
                let of: Vec<Expr> = of.iter().map(|&a| st.lower_loose(a, 0, depth)).collect();
                let occurrence = st.apps(f, &of);
                if !known.iter().any(|&(k, _)| st.expr_eqv(k, occurrence)) {
                    let us = st.lv.list_get(us).to_vec();
                    // Its type or a constructor's over the occurrence's parameters.
                    let instantiate = |st: &mut Store, c: &Const| {
                        let mut ty = st.instantiate_lparams(c.ty, &c.lparams, &us);
                        for _ in &of {
                            let E::Pi(_, _, _, body) = st.get(ty) else { return None };
                            ty = body;
                        }
                        Some(st.instantiate_rev(ty, &of))
                    };
                    for (t, ctors) in &container.types {
                        let aux = st.names.append(nested, t.name);
                        let aux = st.names.append_after(aux, &format!("_{}", known.len() + 1));
                        let same = st.cnst(t.name, &us);
                        known.push((st.apps(same, &of), aux));
                        let own = instantiate(st, t);
                        let own_ctors: Option<Vec<_>> = ctors.iter().map(|c| {
                            let ty = instantiate(st, c)?;
                            Some((replace_prefix(st, c.name, t.name, aux), over_params(st, ty)))
                        }).collect();
                        let (Some(own), Some(ctors)) = (own, own_ctors) else {
                            refused = true;
                            return Some(e);
                        };
                        let nindices = std::iter::successors(Some(own), |&ty| match st.get(ty) { E::Pi(_, _, _, b) => Some(b), _ => None }).count() - 1;
                        let flags = match t.kind { Kind::Induct { flags, .. } => flags, _ => Default::default() };
                        types.push(BlockType { name: aux, nindices: nindices as u32, ctors, flags });
                    }
                }
                let &(_, aux) = known.iter().find(|&&(k, _)| st.expr_eqv(k, occurrence)).expect("a type of its own declaration");
                let mut replaced = st.cnst(aux, &levels);
                for p in (0..nparams).rev() {
                    let p = st.bvar(depth + p);
                    replaced = st.app(replaced, p);
                }
                Some(st.apps(replaced, indices))
            });
            if refused { return None; }
            types[at].ctors[c].1 = over_params(m.st(), replaced);
        }
        at += 1;
    }
    Some(())
}

/// `Name.replacePrefix`: `n` with its prefix `from` replaced by `to`.
fn replace_prefix(st: &mut Store, n: Name, from: Name, to: Name) -> Name {
    if n == from { return to; }
    if n.is_anon() { return n; }
    let prefix = st.names.prefix(n);
    let prefix = replace_prefix(st, prefix, from, to);
    match st.names.part(n) {
        crate::name::Part::Str(s) => { let s = st.names.sym_str(s).to_owned(); st.names.str(prefix, &s) }
        crate::name::Part::Num(k) => st.names.num(prefix, k),
    }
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
fn app_mismatch_types(m: &mut impl Core, app: Expr, fn_type: Expr, arg_type: Expr, budget: &mut RecoveryBudget) -> (Expr, Expr) {
    let E::App(f, a) = m.st_ref().get(app) else { return (fn_type, arg_type) };
    (named_kernel_type(m, f, fn_type, true, budget), named_kernel_type(m, a, arg_type, false, budget))
}

fn handle_recovery_err(ex: crate::meta::Ex, budget: &mut RecoveryBudget) {
    match ex.into_caught() {
        Ok(_) => {}
        Err(runtime) => match runtime.catch_runtime() {
            Ok(_disarmed) => budget.whnf_exhausted = true,
            Err(interrupt) => budget.interrupted = Some(interrupt.raise()),
        },
    }
}

fn try_whnf(m: &mut impl Core, e: Expr, budget: &mut RecoveryBudget) -> Option<Expr> {
    if budget.interrupted.is_some() || budget.whnf_exhausted || budget.work < WHNF_COST || crate::lsp::is_cancelled() {
        return None;
    }
    budget.work -= WHNF_COST;
    match m.whnf(e) {
        Ok(w) => {
            if crate::lsp::is_cancelled() {
                return None;
            }
            if m.take_rec_depth_exceeded() || crate::stack::exceeded() {
                budget.whnf_exhausted = true;
                return None;
            }
            Some(w)
        }
        Err(ex) => {
            handle_recovery_err(ex, budget);
            None
        }
    }
}

fn try_infer(m: &mut impl Core, e: Expr, budget: &mut RecoveryBudget) -> Option<Expr> {
    if budget.interrupted.is_some() || budget.whnf_exhausted || budget.work == 0 || crate::lsp::is_cancelled() {
        return None;
    }
    match m.infer(e) {
        Ok(ty) => {
            if crate::lsp::is_cancelled() {
                return None;
            }
            if m.take_rec_depth_exceeded() || crate::stack::exceeded() {
                budget.whnf_exhausted = true;
                return None;
            }
            Some(ty)
        }
        Err(ex) => {
            handle_recovery_err(ex, budget);
            None
        }
    }
}

/// `x`'s inferred type under kernel transparency (`ensurePi`'d for a function) where it matches `kernel` up to
/// binder names/kinds (or zeta/whnf reduction of `t`, or `ensurePi` unfolding of `kernel`), else `kernel`.
fn named_kernel_type(m: &mut impl Core, x: Expr, kernel: Expr, ensure_pi: bool, budget: &mut RecoveryBudget) -> Expr {
    if budget.interrupted.is_some() || budget.work == 0 {
        return kernel;
    }
    m.with_transparency(Transparency::All, |m| {
        m.with_smart_unfolding(false, |m| {
            let Some(t) = try_infer(m, x, budget) else { return kernel };
            let t = m.instantiate_mvars(t);
            if m.st_ref().ex.has_any_mvar(t) {
                return kernel;
            }
            let t = if ensure_pi && !matches!(m.st_ref().get(t), E::Pi(..)) {
                let Some(w) = try_whnf(m, t, budget) else { return kernel };
                w
            } else {
                t
            };
            let st = m.st();
            if same_up_to_binders(st, t, kernel, &mut budget.work) {
                return adopt_binders(st, kernel, t, &mut budget.work);
            }
            let z = zeta_reduce(st, t, &mut budget.work);
            if z != t && same_up_to_binders(st, z, kernel, &mut budget.work) {
                return st.strip_mdata(t);
            }
            if let Some(adopted) = adopt_with_whnf_in_ctx(m, kernel, t, 0, budget) {
                return adopted;
            }
            if ensure_pi
                && !matches!(m.st_ref().get(kernel), E::Pi(..))
                && let Some(kw) = try_whnf(m, kernel, budget)
            {
                let st = m.st();
                if same_up_to_binders(st, t, kw, &mut budget.work) {
                    return adopt_binders(st, kw, t, &mut budget.work);
                }
                if z != t && same_up_to_binders(st, z, kw, &mut budget.work) {
                    return st.strip_mdata(t);
                }
                if let Some(adopted) = adopt_with_whnf_in_ctx(m, kw, t, 0, budget) {
                    return adopted;
                }
            }
            kernel
        })
    })
}

/// Copy binder names and `BinderInfo` from `source` onto `target` when `source` matches `target` directly or
/// after bounded kernel-transparency reduction (`whnf` / zeta / structural descent); returns `target` unchanged
/// otherwise (no guessing).
fn adopt_with_whnf(m: &mut impl Core, target: Expr, source: Expr, budget: &mut RecoveryBudget) -> Expr {
    if budget.interrupted.is_some() || budget.work == 0 {
        return target;
    }
    let st = m.st();
    if same_up_to_binders(st, target, source, &mut budget.work) {
        return adopt_binders(st, target, source, &mut budget.work);
    }
    let z = zeta_reduce(st, source, &mut budget.work);
    if z != source && same_up_to_binders(st, target, z, &mut budget.work) {
        return adopt_binders(st, target, z, &mut budget.work);
    }
    if budget.whnf_exhausted {
        return target;
    }
    m.with_transparency(Transparency::All, |m| {
        m.with_smart_unfolding(false, |m| adopt_with_whnf_in_ctx(m, target, source, 0, budget))
    }).unwrap_or(target)
}

fn adopt_with_whnf_in_ctx(
    m: &mut impl Core,
    mut target: Expr,
    mut source: Expr,
    depth: usize,
    budget: &mut RecoveryBudget,
) -> Option<Expr> {
    if budget.interrupted.is_some() || budget.work == 0 || depth > MAX_WHNF_DEPTH {
        return None;
    }
    while let E::MData(_, x) = m.st_ref().get(target) { target = x; }
    while let E::MData(_, y) = m.st_ref().get(source) { source = y; }
    {
        let st = m.st();
        if same_up_to_binders(st, target, source, &mut budget.work) {
            return Some(adopt_binders(st, target, source, &mut budget.work));
        }
        let z = zeta_reduce(st, source, &mut budget.work);
        if z != source && same_up_to_binders(st, target, z, &mut budget.work) {
            return Some(adopt_binders(st, target, z, &mut budget.work));
        }
    }
    let sw = try_whnf(m, source, budget)?;
    let sw = {
        let mut s = sw;
        while let E::MData(_, y) = m.st_ref().get(s) { s = y; }
        s
    };
    if sw != source {
        let st = m.st();
        if same_up_to_binders(st, target, sw, &mut budget.work) {
            return Some(adopt_binders(st, target, sw, &mut budget.work));
        }
    }
    match (m.st_ref().get(target), m.st_ref().get(sw)) {
        (E::App(kf, ka), E::App(sf, sa)) => {
            let f = adopt_with_whnf_in_ctx(m, kf, sf, depth + 1, budget)?;
            let a = adopt_with_whnf_in_ctx(m, ka, sa, depth + 1, budget)?;
            Some(if f == kf && a == ka { target } else { m.st().app(f, a) })
        }
        (E::Proj(ks, ki, kx), E::Proj(ss, si, sx)) if ks == ss && ki == si => {
            let x = adopt_with_whnf_in_ctx(m, kx, sx, depth + 1, budget)?;
            Some(if x == kx { target } else { m.st().mk(E::Proj(ks, ki, x)) })
        }
        (E::Pi(_, _, kt, kb), E::Pi(n, bi, st_ty, sb)) => {
            let t = adopt_with_whnf_in_ctx(m, kt, st_ty, depth + 1, budget)?;
            let saved = m.lctx();
            let fv = m.push_local(n, st_ty, None, bi, false);
            let kb_i = m.st().instantiate1(kb, fv);
            let sb_i = m.st().instantiate1(sb, fv);
            let b = adopt_with_whnf_in_ctx(m, kb_i, sb_i, depth + 1, budget);
            m.set_lctx(saved);
            let b = b?;
            let E::FVar(fid) = m.st_ref().get(fv) else { unreachable!() };
            let b_abs = m.st().abstract_fvars(b, &[fid]);
            Some(m.st().pi(n, bi, t, b_abs))
        }
        (E::Lam(_, _, kt, kb), E::Lam(n, bi, st_ty, sb)) => {
            let t = adopt_with_whnf_in_ctx(m, kt, st_ty, depth + 1, budget)?;
            let saved = m.lctx();
            let fv = m.push_local(n, st_ty, None, bi, false);
            let kb_i = m.st().instantiate1(kb, fv);
            let sb_i = m.st().instantiate1(sb, fv);
            let b = adopt_with_whnf_in_ctx(m, kb_i, sb_i, depth + 1, budget);
            m.set_lctx(saved);
            let b = b?;
            let E::FVar(fid) = m.st_ref().get(fv) else { unreachable!() };
            let b_abs = m.st().abstract_fvars(b, &[fid]);
            Some(m.st().lam(n, bi, t, b_abs))
        }
        (E::Let(_, kt, kv, kb, _), E::Let(n, st_ty, sv, sb, nd)) => {
            let t = adopt_with_whnf_in_ctx(m, kt, st_ty, depth + 1, budget)?;
            let v = adopt_with_whnf_in_ctx(m, kv, sv, depth + 1, budget)?;
            let saved = m.lctx();
            let fv = m.push_local(n, st_ty, Some(sv), BI::Default, false);
            let kb_i = m.st().instantiate1(kb, fv);
            let sb_i = m.st().instantiate1(sb, fv);
            let b = adopt_with_whnf_in_ctx(m, kb_i, sb_i, depth + 1, budget);
            m.set_lctx(saved);
            let b = b?;
            let E::FVar(fid) = m.st_ref().get(fv) else { unreachable!() };
            let b_abs = m.st().abstract_fvars(b, &[fid]);
            Some(m.st().mk(E::Let(n, t, v, b_abs, nd)))
        }
        _ => None,
    }
}

#[derive(Clone)]
struct MatchedBinder {
    name: Name,
    bi: BI,
    ty: Expr,
    value: Option<Expr>,
    env_len: usize,
}

#[derive(Clone, Copy)]
enum EnvEntry {
    /// Bound local `bound[k]` pushed by an enclosing `Lam`, `Pi`, or context `Let`.
    Bound(usize),
    /// Inlined `let` value `v` that the NbE kernel evaluated in its environment rather than pushing
    /// into `bound`, closed under `env[..v_env_len]`.
    LetVal(Expr, usize),
}

struct RecoveryBudget {
    work: usize,
    /// Set once the isolated reduction cap trips so remaining sites skip `whnf`/`infer` in O(1).
    whnf_exhausted: bool,
    /// Set if an interrupt or LSP cancellation fired during reduction.
    interrupted: Option<crate::meta::Ex>,
}

impl RecoveryBudget {
    fn new() -> Self {
        Self { work: MAX_RECOVERY_WORK, whnf_exhausted: false, interrupted: None }
    }
}

/// Total work budget (node visits, structural comparisons, zeta reductions, whnf steps, and binder adoptions
/// combined) for recovering binder metadata on a single kernel exception.
const MAX_RECOVERY_WORK: usize = 50_000;
/// Budget charged per `m.whnf` call in `adopt_with_whnf_in_ctx`.
const WHNF_COST: usize = 64;
/// Maximum structural recursion depth in `adopt_with_whnf_in_ctx`.
const MAX_WHNF_DEPTH: usize = 32;
/// Isolated reduction limit (in Lean's 1000-unit `maxHeartbeats` scale: 8 = 8,000 units) shared
/// across all `whnf`/`infer` calls in a single kernel exception recovery pass.
const RECOVERY_REDUCTION_LIMIT: u64 = 8;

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
    budget: &mut RecoveryBudget,
) {
    if roots.is_empty() || budget.interrupted.is_some() || budget.work == 0 {
        return;
    }
    let mut path = Vec::with_capacity(bound.len());
    let mut env = Vec::with_capacity(bound.len());
    let mut seen: FxHashSet<(Expr, usize, u32)> = FxHashSet::default();
    let mut let_scope_next = 0u32;
    let found = roots.iter().find_map(|&root| {
        path.clear();
        env.clear();
        find_expr_site(
            m.st(), root, bound, bound_info, *target, &mut path, &mut env, &mut seen, &mut let_scope_next, &mut budget.work,
        )
    });
    let Some(matched_cur) = found else { return };
    let matched_cur = rebuild_bound_locals(
        m, lctx_after_free, bound, bound_info, &path, &env, matched_cur, Some(target), extras, budget,
    );
    *target = adopt_if_same(m.st(), *target, matched_cur, &mut budget.work);
}

fn resolve_bvar_head(
    st: &Store,
    mut cur: Expr,
    env: &[EnvEntry],
    mut env_len: usize,
    bound: &[Expr],
    budget: &mut usize,
) -> Option<Expr> {
    loop {
        while let E::MData(_, inner) = st.get(cur) { cur = inner; }
        let E::BVar(idx) = st.get(cur) else { return Some(cur); };
        if (idx as usize) >= env_len {
            return Some(cur);
        }
        match env[env_len - 1 - idx as usize] {
            EnvEntry::Bound(k) => return Some(bound[k]),
            EnvEntry::LetVal(v, v_len) => {
                if *budget == 0 {
                    return None;
                }
                *budget -= 1;
                cur = v;
                env_len = v_len;
            }
        }
    }
}

fn same_head_tag_under(
    st: &Store,
    cur: Expr,
    env: &[EnvEntry],
    bound: &[Expr],
    mut target: Expr,
    budget: &mut usize,
) -> bool {
    let Some(cur) = resolve_bvar_head(st, cur, env, env.len(), bound, budget) else { return false; };
    while let E::MData(_, inner) = st.get(target) { target = inner; }
    if matches!(st.get(cur), E::FVar(_)) {
        return cur == target;
    }
    std::mem::discriminant(&st.get(cur)) == std::mem::discriminant(&st.get(target))
}

enum SiteStep {
    Visit(Expr),
    EnterBinder(MatchedBinder, Expr),
    PopBinder,
    EnterLetVal(Expr, Expr),
    PopLetVal(u32),
}

#[allow(clippy::too_many_arguments)]
fn find_expr_site(
    st: &mut Store,
    root: Expr,
    bound: &[Expr],
    bound_info: &[(Expr, Option<Expr>)],
    target: Expr,
    path: &mut Vec<MatchedBinder>,
    env: &mut Vec<EnvEntry>,
    seen: &mut FxHashSet<(Expr, usize, u32)>,
    let_scope_next: &mut u32,
    budget: &mut usize,
) -> Option<Expr> {
    let mut stack = vec![SiteStep::Visit(root)];
    let mut let_scope = 0u32;
    while let Some(step) = stack.pop() {
        match step {
            SiteStep::PopBinder => {
                path.pop();
                env.pop();
            }
            SiteStep::PopLetVal(prev_scope) => {
                env.pop();
                let_scope = prev_scope;
            }
            SiteStep::EnterLetVal(v, body) => {
                let prev_scope = let_scope;
                *let_scope_next = let_scope_next.wrapping_add(1);
                let_scope = *let_scope_next;
                let v_len = env.len();
                env.push(EnvEntry::LetVal(v, v_len));
                stack.push(SiteStep::PopLetVal(prev_scope));
                stack.push(SiteStep::Visit(body));
            }
            SiteStep::EnterBinder(mut mb, body) => {
                let depth = path.len();
                let ok = match (mb.value, bound_info[depth].1) {
                    (None, None) => binder_ty_matches_under(st, mb.ty, env, bound, bound_info[depth].0, budget),
                    (Some(v), Some(k_val)) => {
                        binder_ty_matches_under(st, mb.ty, env, bound, bound_info[depth].0, budget)
                            && binder_ty_matches_under(st, v, env, bound, k_val, budget)
                    }
                    _ => false,
                };
                if ok {
                    mb.env_len = env.len();
                    path.push(mb);
                    env.push(EnvEntry::Bound(depth));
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
                let scope_key = if st.ex.lbr(cur) == 0 { 0 } else { let_scope };
                if !seen.insert((cur, depth, scope_key)) {
                    continue;
                }
                if depth == bound.len()
                    && same_head_tag_under(st, cur, env, bound, target, budget)
                    && same_up_to_binders_under(st, cur, env, env.len(), bound, target, budget)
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
                            stack.push(SiteStep::EnterBinder(
                                MatchedBinder { name: n, bi, ty: d, value: None, env_len: 0 },
                                b,
                            ));
                        }
                        stack.push(SiteStep::Visit(d));
                    }
                    E::Let(n, t, v, b, _) => {
                        if depth < bound.len() && bound_info[depth].1.is_some() {
                            stack.push(SiteStep::EnterBinder(
                                MatchedBinder { name: n, bi: BI::Default, ty: t, value: Some(v), env_len: 0 },
                                b,
                            ));
                        } else if st.ex.lbr(b) == 0 {
                            stack.push(SiteStep::Visit(b));
                        } else {
                            stack.push(SiteStep::EnterLetVal(v, b));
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
/// the `let` binder's name, `expected_type`, and `given_type`. Uses the kernel's failing `let` `(let_type, let_value)`
/// to locate the exact site without inferring candidate `let` values, and falls back to closed `(let_type, let_value)`
/// directly when `bound` is empty and site search did not reach the `let`.
#[allow(clippy::too_many_arguments)]
fn recover_site_let(
    m: &mut impl Core,
    roots: &[Expr],
    lctx_after_free: crate::meta::Ctx,
    bound: &[Expr],
    bound_info: &[(Expr, Option<Expr>)],
    let_name: &mut Name,
    given_type: &mut Expr,
    expected_type: &mut Expr,
    raw_let_type: Option<Expr>,
    raw_let_value: Option<Expr>,
    budget: &mut RecoveryBudget,
) {
    if budget.interrupted.is_some() || budget.work == 0 {
        return;
    }
    let (Some(rlt), Some(rlv)) = (raw_let_type, raw_let_value) else {
        return;
    };
    let mut path = Vec::with_capacity(bound.len());
    let mut env = Vec::with_capacity(bound.len());
    let mut seen: FxHashSet<(Expr, usize, u32)> = FxHashSet::default();
    let mut let_scope_next = 0u32;
    let found = roots.iter().find_map(|&root| {
        path.clear();
        env.clear();
        find_let_site(
            m, root, bound, bound_info, *given_type, *expected_type, rlt, rlv, &mut path, &mut env, &mut seen, &mut let_scope_next, budget,
        )
    });
    if let Some(matched_let) = found {
        let matched_let = rebuild_bound_locals(
            m, lctx_after_free, bound, bound_info, &path, &env, matched_let, None, &mut [given_type, expected_type], budget,
        );
        if let E::Let(ln, lt, lv, _, _) = m.st_ref().get(matched_let) {
            *let_name = ln;
            *expected_type = adopt_with_whnf(m, *expected_type, lt, budget);
            *given_type = named_kernel_type(m, lv, *given_type, false, budget);
            return;
        }
    }
    // If the site was outside the search budget or from an unfolded constant, a closed failing `let`
    // from the kernel's `binder` node still gives exact `(let_type, let_value)` without guessing.
    if bound.is_empty() && m.st_ref().ex.lbr(rlt) == 0 && m.st_ref().ex.lbr(rlv) == 0 {
        *expected_type = adopt_with_whnf(m, *expected_type, rlt, budget);
        *given_type = named_kernel_type(m, rlv, *given_type, false, budget);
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
    raw_let_type: Expr,
    raw_let_value: Expr,
    path: &mut Vec<MatchedBinder>,
    env: &mut Vec<EnvEntry>,
    seen: &mut FxHashSet<(Expr, usize, u32)>,
    let_scope_next: &mut u32,
    budget: &mut RecoveryBudget,
) -> Option<Expr> {
    let mut stack = vec![SiteStep::Visit(root)];
    let mut let_scope = 0u32;
    while let Some(step) = stack.pop() {
        match step {
            SiteStep::PopBinder => {
                path.pop();
                env.pop();
            }
            SiteStep::PopLetVal(prev_scope) => {
                env.pop();
                let_scope = prev_scope;
            }
            SiteStep::EnterLetVal(v, body) => {
                let prev_scope = let_scope;
                *let_scope_next = let_scope_next.wrapping_add(1);
                let_scope = *let_scope_next;
                let v_len = env.len();
                env.push(EnvEntry::LetVal(v, v_len));
                stack.push(SiteStep::PopLetVal(prev_scope));
                stack.push(SiteStep::Visit(body));
            }
            SiteStep::EnterBinder(mut mb, body) => {
                let depth = path.len();
                let ok = match (mb.value, bound_info[depth].1) {
                    (None, None) => binder_ty_matches_under(m.st(), mb.ty, env, bound, bound_info[depth].0, &mut budget.work),
                    (Some(v), Some(k_val)) => {
                        binder_ty_matches_under(m.st(), mb.ty, env, bound, bound_info[depth].0, &mut budget.work)
                            && binder_ty_matches_under(m.st(), v, env, bound, k_val, &mut budget.work)
                    }
                    _ => false,
                };
                if ok {
                    mb.env_len = env.len();
                    path.push(mb);
                    env.push(EnvEntry::Bound(depth));
                    stack.push(SiteStep::PopBinder);
                    stack.push(SiteStep::Visit(body));
                }
            }
            SiteStep::Visit(mut cur) => {
                if budget.interrupted.is_some() || budget.work == 0 {
                    return None;
                }
                budget.work -= 1;
                while let E::MData(_, inner) = m.st_ref().get(cur) {
                    cur = inner;
                }
                let depth = path.len();
                let scope_key = if m.st_ref().ex.lbr(cur) == 0 { 0 } else { let_scope };
                if !seen.insert((cur, depth, scope_key)) {
                    continue;
                }
                match m.st_ref().get(cur) {
                    E::Let(n, t, v, b, _) => {
                        if depth == bound.len()
                            && same_up_to_binders(m.st(), t, raw_let_type, &mut budget.work)
                            && same_up_to_binders(m.st(), v, raw_let_value, &mut budget.work)
                        {
                            let open = m.st_ref().ex.lbr(t) > 0 || m.st_ref().ex.lbr(v) > 0;
                            if !open || let_site_matches_in_env(m, t, v, env, bound, given_type, expected_type, budget) {
                                return Some(cur);
                            }
                        }
                        if depth < bound.len() && bound_info[depth].1.is_some() {
                            stack.push(SiteStep::EnterBinder(
                                MatchedBinder { name: n, bi: BI::Default, ty: t, value: Some(v), env_len: 0 },
                                b,
                            ));
                        } else if m.st_ref().ex.lbr(b) == 0 {
                            stack.push(SiteStep::Visit(b));
                        } else {
                            stack.push(SiteStep::EnterLetVal(v, b));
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
                            stack.push(SiteStep::EnterBinder(
                                MatchedBinder { name: n, bi, ty: d, value: None, env_len: 0 },
                                b,
                            ));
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

/// Verify an open `let` candidate whose raw `(t, v)` already matched the kernel's failing `let`: instantiate
/// `(t, v)` under `env` and confirm its type and inferred value type agree with `(expected_type, given_type)`.
fn let_site_matches_in_env(
    m: &mut impl Core,
    t: Expr,
    v: Expr,
    env: &[EnvEntry],
    bound: &[Expr],
    given_type: Expr,
    expected_type: Expr,
    budget: &mut RecoveryBudget,
) -> bool {
    if budget.interrupted.is_some() || budget.whnf_exhausted || budget.work < WHNF_COST {
        return false;
    }
    let mut vals = Vec::with_capacity(env.len());
    for entry in env {
        match *entry {
            EnvEntry::Bound(k) => vals.push(bound[k]),
            EnvEntry::LetVal(lv, v_len) => {
                let mat = m.st().instantiate_rev(lv, &vals[..v_len]);
                vals.push(mat);
            }
        }
    }
    let t_inst = m.st().instantiate_rev(t, &vals);
    let v_inst = m.st().instantiate_rev(v, &vals);
    m.with_transparency(Transparency::All, |m| {
        m.with_smart_unfolding(false, |m| {
            if adopt_with_whnf_in_ctx(m, expected_type, t_inst, 0, budget).is_none() {
                return false;
            }
            let Some(inf) = try_infer(m, v_inst, budget) else { return false };
            let inf = m.instantiate_mvars(inf);
            if m.st_ref().ex.has_any_mvar(inf) {
                return false;
            }
            adopt_with_whnf_in_ctx(m, given_type, inf, 0, budget).is_some()
        })
    })
}

#[allow(clippy::too_many_arguments)]
fn rebuild_bound_locals(
    m: &mut impl Core,
    lctx_after_free: crate::meta::Ctx,
    bound: &[Expr],
    bound_info: &[(Expr, Option<Expr>)],
    path: &[MatchedBinder],
    env: &[EnvEntry],
    matched_cur: Expr,
    target: Option<&mut Expr>,
    extras: &mut [&mut Expr],
    budget: &mut RecoveryBudget,
) -> Expr {
    if env.is_empty() {
        return matched_cur;
    }
    let old_ids: Vec<u32> = bound.iter().map(|&x| match m.st_ref().get(x) {
        E::FVar(id) => id,
        _ => unreachable!("bound local is an fvar"),
    }).collect();
    if !path.is_empty() {
        m.set_lctx(lctx_after_free);
    }
    let mut new_bound: Vec<Expr> = Vec::with_capacity(path.len());
    let mut vals: Vec<Expr> = Vec::with_capacity(env.len());
    for entry in env {
        match *entry {
            EnvEntry::LetVal(v, v_len) => {
                let v_mat = m.st().instantiate_rev(v, &vals[..v_len]);
                vals.push(v_mat);
            }
            EnvEntry::Bound(k) => {
                let mb = &path[k];
                let orig_ty = m.st().instantiate_rev(mb.ty, &vals[..mb.env_len]);
                let k_ty = replace_fvars(m.st(), bound_info[k].0, &old_ids[..k], &new_bound[..k]);
                let ty = adopt_with_whnf(m, k_ty, orig_ty, budget);
                let value = match (bound_info[k].1, mb.value) {
                    (Some(kv), Some(ov)) => {
                        let kv = replace_fvars(m.st(), kv, &old_ids[..k], &new_bound[..k]);
                        let ov = m.st().instantiate_rev(ov, &vals[..mb.env_len]);
                        Some(adopt_with_whnf(m, kv, ov, budget))
                    }
                    (Some(kv), None) => Some(replace_fvars(m.st(), kv, &old_ids[..k], &new_bound[..k])),
                    (None, _) => None,
                };
                let fv = m.push_local(mb.name, ty, value, mb.bi, false);
                new_bound.push(fv);
                vals.push(fv);
            }
        }
    }
    if !path.is_empty() {
        if let Some(target) = target {
            *target = replace_fvars(m.st(), *target, &old_ids, &new_bound);
        }
        for extra in extras.iter_mut() {
            **extra = replace_fvars(m.st(), **extra, &old_ids, &new_bound);
        }
    }
    m.st().instantiate_rev(matched_cur, &vals)
}

fn binder_ty_matches_under(
    st: &mut Store,
    mut source_ty: Expr,
    env: &[EnvEntry],
    bound: &[Expr],
    mut kernel_ty: Expr,
    budget: &mut usize,
) -> bool {
    while let E::MData(_, inner) = st.get(source_ty) { source_ty = inner; }
    while let E::MData(_, inner) = st.get(kernel_ty) { kernel_ty = inner; }
    if !matches!(st.get(source_ty), E::Let(..)) && !same_head_tag_under(st, source_ty, env, bound, kernel_ty, budget) {
        return false;
    }
    if same_up_to_binders_under(st, source_ty, env, env.len(), bound, kernel_ty, budget) {
        return true;
    }
    let z = zeta_reduce(st, source_ty, budget);
    z != source_ty && same_up_to_binders_under(st, z, env, env.len(), bound, kernel_ty, budget)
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
    same_up_to_binders_under(st, a, &[], 0, &[], b, budget)
}

/// Like [`same_up_to_binders`], lazily resolving loose `BVar(i)` in `a` through `env[..env_len]` (both bound locals
/// in `bound` and inlined `let` values) without instantiating `a`.
fn same_up_to_binders_under(
    st: &mut Store,
    a: Expr,
    env: &[EnvEntry],
    env_len: usize,
    bound: &[Expr],
    b: Expr,
    budget: &mut usize,
) -> bool {
    let mut seen: FxHashSet<(Expr, usize, u32, Expr, u32)> = FxHashSet::default();
    let mut todo = vec![(a, env_len, 0u32, b, 0u32)];
    while let Some((mut a, mut a_env_len, mut a_inner, mut b, b_inner)) = todo.pop() {
        loop {
            while let E::MData(_, x) = st.get(a) { a = x; }
            if a_env_len > 0 && let E::BVar(idx) = st.get(a) && idx >= a_inner {
                let outer = (idx - a_inner) as usize;
                if outer < a_env_len {
                    match env[a_env_len - 1 - outer] {
                        EnvEntry::Bound(k) => {
                            a = bound[k];
                            a_env_len = 0;
                            a_inner = 0;
                            continue;
                        }
                        EnvEntry::LetVal(v, v_len) => {
                            if *budget == 0 {
                                return false;
                            }
                            *budget -= 1;
                            a = v;
                            a_env_len = v_len;
                            a_inner = 0;
                            continue;
                        }
                    }
                }
            }
            break;
        }
        while let E::MData(_, y) = st.get(b) { b = y; }
        if (a == b && (st.ex.lbr(a) == 0 || (a_inner == b_inner && (a_env_len == 0 || st.ex.lbr(a) <= a_inner))))
            || !seen.insert((a, a_env_len, a_inner, b, b_inner))
        {
            continue;
        }
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        match (st.get(a), st.get(b)) {
            (E::BVar(i), E::BVar(j)) => {
                if !(i < a_inner && j < b_inner && i == j) && !(i >= a_inner && j >= b_inner && i - a_inner == j - b_inner) {
                    return false;
                }
            }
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
            (E::App(f, x), E::App(g, y)) => {
                todo.extend([(f, a_env_len, a_inner, g, b_inner), (x, a_env_len, a_inner, y, b_inner)]);
            }
            (E::Lam(_, _, t, x), E::Lam(_, _, u, y)) | (E::Pi(_, _, t, x), E::Pi(_, _, u, y)) => {
                todo.extend([(t, a_env_len, a_inner, u, b_inner), (x, a_env_len, a_inner + 1, y, b_inner + 1)]);
            }
            (E::Let(_, t, v, x, _), E::Let(_, u, w, y, _)) => {
                todo.extend([
                    (t, a_env_len, a_inner, u, b_inner),
                    (v, a_env_len, a_inner, w, b_inner),
                    (x, a_env_len, a_inner + 1, y, b_inner + 1),
                ]);
            }
            (E::Proj(s, i, x), E::Proj(t, j, y)) if s == t && i == j => {
                todo.push((x, a_env_len, a_inner, y, b_inner));
            }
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
        rt.host.exts.lookups.consts.remove(&c.name.0);
    }
}

/// Log the kernel exception `rep` at the command `stx` with the command context `cctx` and state reference `csref`:
/// Lean's message of it, its terms in the local context of its locals.
pub(super) fn log<C: Core>(rt: &mut Rt<H<C>>, stx: Ref<'_, lean_rt::views::Syntax>, cctx: Ref<'_, lean_rt::views::CommandContext>,
    csref: Ref<'_, lean_rt::view::StRef<lean_rt::views::CommandState>>, rep: &KernelReport,
) -> R<Obj<lean_rt::view::IoResult<Any>>> {
    let r = match read(rt, &rep.report, &rep.source) {
        Ok(r) => r,
        Err(ex) => return Ok(Obj::<lean_rt::view::IoResult<Any>>::error(super::boundary::exception(rt, ex)?)),
    };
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

fn exception_object_or_interrupt<C: Core>(
    rt: &mut Rt<H<C>>,
    rep: Option<&KernelReport>,
    text: &str,
) -> R<Result<Obj, crate::meta::Ex>> {
    // An internal failure cannot be caught as a declaration or query refusal.
    if let Some(reason) = rt.elab().m.kernel_internal_failure() { return lean_rt::interp::trap(reason); }
    let Some(rep) = rep else {
        let env_root = env::checked_environment(rt, &[])?;
        let lctx = state::lean_lctx(rt, crate::meta::Ctx::default())?;
        return Ok(Ok(lean_exception(rt, env_root, lctx, 12, Vec::new(), Vec::new(), text)?));
    };
    let r = match read(rt, &rep.report, &rep.source) {
        Ok(r) => r,
        Err(ex) => return Ok(Err(ex)),
    };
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
    Ok(Ok(out?))
}

/// The Lean `Kernel.Exception` of `rep` (`Leap.kernelException`), or of the kernel's message `text` when it has no
/// structured exception (`Kernel.Exception.other`).
pub(super) fn exception_object<C: Core>(rt: &mut Rt<H<C>>, rep: Option<&KernelReport>, text: &str) -> R<Obj> {
    match exception_object_or_interrupt(rt, rep, text)? {
        Ok(ex) => Ok(ex),
        Err(interrupt) => {
            // Convert the interrupt into `Kernel.Exception.interrupted` (tag 16), disarming the
            // native `Runtime` handle cleanly since the Lean caller receives it as the kernel exception.
            let _ = interrupt.into_caught().map_err(crate::meta::Runtime::into_parts);
            let env_root = env::checked_environment(rt, &[])?;
            let lctx = state::lean_lctx(rt, crate::meta::Ctx::default())?;
            lean_exception(rt, env_root, lctx, 16, Vec::new(), Vec::new(), "")
        }
    }
}

/// The kernel's `invalidProj` exception for the Lean projection `proj` in the Lean local context `lctx` (both borrowed):
/// `Leap.kernelException`, owned.
pub(super) fn invalid_projection<C: Core>(rt: &mut Rt<H<C>>, lctx: Ref<'_, lean_rt::views::LocalContext>, proj: Obj<lean_rt::views::Expr>) -> R<Obj> {
    // The kernel's view of the environment, as stock's exception carries `Environment.checked`.
    let env_root = env::checked_environment(rt, &[])?;
    lean_exception(rt, env_root, lctx.to_owned(), 10, Vec::new(), vec![proj], "")
}

/// The kernel's exception for a declaration `name` whose term `term` has metavariables (`declHasMVars`, `kind` 3) or free
/// variables (`declHasFVars`, 4): `Leap.kernelException`, owned.
pub(super) fn decl_term_exception<C: Core>(rt: &mut Rt<H<C>>, kind: usize, name: Name, term: Obj<lean_rt::views::Expr>) -> R<Obj> {
    // The kernel's view of the environment, as stock's exception carries `Environment.checked`.
    let env_root = env::checked_environment(rt, &[])?;
    let lctx_native = rt.elab().m.lctx();
    let lctx = state::lean_lctx(rt, lctx_native)?;
    let name = syntax::lean_name_owned(&mut rt.host, name);
    lean_exception(rt, env_root, lctx, kind, vec![name], vec![term], "")
}

/// The text of the kernel's refusal of `name` for its term `term` (`decl_term_exception`), as `addDecl`'s error prints it
/// under the options `opts` (borrowed) and in the command's naming context, without its `(kernel) ` lead, which the
/// refusal's report adds.
pub(super) fn decl_term_text<C: Core>(
    rt: &mut Rt<H<C>>, kind: usize, name: Name, term: Obj<lean_rt::views::Expr>, opts: Ref<'_, lean_rt::views::Options>,
) -> R<String> {
    let ex = decl_term_exception(rt, kind, name, term)?;
    let err = lean_error(rt, ex, opts)?;
    let ns = rt.elab().command.scope.ns;
    let naming = Obj::ctor(0, [syntax::lean_name_owned(&mut rt.host, ns).erase(), super::open_decls(&mut rt.host).erase()], 0);
    let message = err.borrow().field(1).to_owned().downcast().map_err(Trap)?;
    let message = Obj::<lean_rt::views::MessageData>::with_naming_context(naming, message);
    let err = Obj::ctor(0, [err.borrow().field(0).to_owned(), message.erase()], 0);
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
    let term = handles::term(&mut rt.host, e);
    let ex = decl_term_exception(rt, kind, name, term)?;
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
    let ex = match exception_object_or_interrupt(rt, rep, text)? {
        Ok(ex) => ex,
        Err(interrupt) => return Ok(Obj::<lean_rt::view::IoResult<T>>::error(super::boundary::exception(rt, interrupt)?)),
    };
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
        let r = read(rt, rep, source)?;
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
        let mut env = Vec::new();
        let mut seen = FxHashSet::default();
        let mut let_scope_next = 0u32;
        let mut budget = MAX_RECOVERY_WORK;
        let hit = find_expr_site(
            &mut st, root, &[k_fv], &[(nat, Some(z1))], target, &mut path, &mut env, &mut seen, &mut let_scope_next, &mut budget,
        );
        assert!(hit.is_some(), "must match second let with value 1");
        assert_eq!(path.len(), 1);
        assert_eq!(path[0].name, second_n, "must not match first let whose value is 0");
    }

    #[test]
    fn deep_let_chain_recovers_site_without_instantiation_cap() {
        let mut st = Store::empty();
        let nat_n = st.names.of("Nat");
        let f_n = st.names.of("f");
        let nat = st.cnst(nat_n, &[]);
        let f = st.cnst(f_n, &[]);
        let x_n = st.names.of("userX");
        let outer_n = st.names.of("outerBinder");
        let z0 = st.nat_lit(0);
        // 80 nested `let`s (past the former 32-step cap), each referencing the previous `let` and
        // wrapping an outer `fun {outerBinder : Nat} => ...`, ending in `f (fun {userX : Nat} => outerBinder)`.
        let bv0 = st.bvar(0);
        let bv1 = st.bvar(1);
        let inner_lam = st.lam(x_n, BI::Implicit, nat, bv1);
        let mut body = st.app(f, inner_lam);
        for i in 0..80u64 {
            let ln = st.names.of(&format!("step_{i}"));
            body = st.mk(E::Let(ln, nat, bv0, body, false));
        }
        let root = st.lam(outer_n, BI::Implicit, nat, body);

        let mut m = crate::meta::Meta::new(st, crate::env::Env::new(Vec::new()), crate::info::Info::default());
        let lctx0 = m.lctx();
        let synth_outer = m.st().names.of("_x_0");
        let synth_inner = m.st().names.of("_x_1");
        let k_fv = m.push_local(synth_outer, nat, None, BI::Default, false);
        let k_lam = m.st().lam(synth_inner, BI::Default, nat, k_fv);
        let mut target = m.st().app(f, k_lam);
        let mut budget = RecoveryBudget::new();
        recover_site_expr(&mut m, &[root], lctx0, &[k_fv], &[(nat, None)], &mut target, &mut [], &mut budget);

        let E::App(_, got_lam) = m.st_ref().get(target) else { panic!("expected App") };
        let E::Lam(got_n, got_bi, _, got_body) = m.st_ref().get(got_lam) else { panic!("expected Lam") };
        assert_eq!(got_n, x_n);
        assert_eq!(got_bi, BI::Implicit);
        let E::FVar(fid) = m.st_ref().get(got_body) else { panic!("expected FVar") };
        assert_eq!(m.local_name(m.lctx(), fid), outer_n);
        let _ = z0;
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
        let mut budget = RecoveryBudget::new();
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
        let mut env = Vec::new();
        let mut seen = FxHashSet::default();
        let mut let_scope_next = 0u32;
        let mut budget = MAX_RECOVERY_WORK;
        let hit = find_expr_site(
            &mut st, dag_root, &dag_bound, &dag_info, dag_target, &mut path, &mut env, &mut seen, &mut let_scope_next, &mut budget,
        );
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
        env.clear();
        seen.clear();
        let mut deep_budget = MAX_RECOVERY_WORK;
        let hit2 = find_expr_site(
            &mut st, deep_root, &deep_bound, &deep_info, deep_target, &mut path, &mut env, &mut seen, &mut let_scope_next, &mut deep_budget,
        );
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
        env.clear();
        seen.clear();
        let mut wide_budget = MAX_RECOVERY_WORK;
        let hit3 = find_expr_site(
            &mut st, wide, &[], &[], deep_target, &mut path, &mut env, &mut seen, &mut let_scope_next, &mut wide_budget,
        );
        let wide_ms = t2.elapsed().as_secs_f64() * 1e3;
        assert!(hit3.is_none());
        assert_eq!(wide_budget, 0, "work budget must cap traversal on oversized terms");
        eprintln!("kernel_exception worst-case recovery: dag30={dag_ms:.2}ms (rem={budget}), deep500x20k={deep_ms:.2}ms (rem={deep_budget}), wide60k={wide_ms:.2}ms (rem={wide_budget})");
    }

    #[test]
    fn adopt_with_whnf_does_not_guess_when_reduced_form_differs() {
        let mut st = Store::empty();
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let type0 = st.sort(one);
        let nat_n = st.names.of("Nat");
        let bool_n = st.names.of("Bool");
        let my_ty_n = st.names.of("MyTy");
        let user_a_n = st.names.of("userA");
        let synth_n = st.names.of("_x_0");
        let nat = st.cnst(nat_n, &[]);
        let bool_e = st.cnst(bool_n, &[]);
        let my_ty = st.cnst(my_ty_n, &[]);
        let source_reduced = st.pi(user_a_n, BI::Implicit, nat, bool_e);
        let kernel_target = st.pi(synth_n, BI::Default, nat, nat);

        let env = crate::env::Env::new(vec![
            crate::env::Const { name: nat_n, lparams: vec![], ty: type0, kind: crate::env::Kind::Axiom, unsafe_: false },
            crate::env::Const { name: bool_n, lparams: vec![], ty: type0, kind: crate::env::Kind::Axiom, unsafe_: false },
            crate::env::Const {
                name: my_ty_n,
                lparams: vec![],
                ty: type0,
                kind: crate::env::Kind::Def { value: source_reduced, hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false },
                unsafe_: false,
            },
        ]);
        let mut m = crate::meta::Meta::new(st, env, crate::info::Info::default());
        let mut budget = RecoveryBudget::new();
        let got = adopt_with_whnf(&mut m, kernel_target, my_ty, &mut budget);
        assert_eq!(got, kernel_target, "reduced form differs structurally (Bool vs Nat), must keep _x_0");
        let E::Pi(got_n, got_bi, _, _) = m.st_ref().get(got) else { panic!("expected Pi") };
        assert_eq!(got_n, synth_n);
        assert_eq!(got_bi, BI::Default);
    }

    #[test]
    fn adopt_with_whnf_bounds_expensive_reduction_and_preserves_heartbeats() {
        let mut st = Store::empty();
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let type0 = st.sort(one);
        let nat_n = st.names.of("Nat");
        let nat_add_n = st.names.of("Nat.add");
        let nat_mul_n = st.names.of("Nat.mul");
        let f_n = st.names.of("F");
        let x_n = st.names.of("x");
        let user_n = st.names.of("userArg");
        let synth_n = st.names.of("_x_0");
        let nat = st.cnst(nat_n, &[]);
        let nat_add = st.cnst(nat_add_n, &[]);
        let nat_mul = st.cnst(nat_mul_n, &[]);
        let nat_to_nat = st.pi(x_n, BI::Default, nat, nat);
        let nat_bin_ty = st.pi(x_n, BI::Default, nat, nat_to_nat);
        let f_ty = st.pi(x_n, BI::Default, nat, type0);
        let f = st.cnst(f_n, &[]);
        let z0 = st.nat_lit(0);
        let z1 = st.nat_lit(1);
        let z2 = st.nat_lit(2);
        let bv0 = st.bvar(0);

        // Build a shallow 16-level binary tree with heap indexing (`step_0 n := n`,
        // `step_{i+1} n := Nat.add (step_i (Nat.mul n 2)) (step_i (Nat.add (Nat.mul n 2) 1))`).
        // Recursion depth stays ~32 (well below `max_rec_depth`), while every node gets a unique
        // index so `whnf` caching cannot collapse the 2^16-leaf tree and `m.whnf` deterministically
        // hits `RECOVERY_REDUCTION_LIMIT` (8,000 heartbeats).
        let mut consts = vec![
            crate::env::Const { name: nat_n, lparams: vec![], ty: type0, kind: crate::env::Kind::Axiom, unsafe_: false },
            crate::env::Const { name: nat_add_n, lparams: vec![], ty: nat_bin_ty, kind: crate::env::Kind::Axiom, unsafe_: false },
            crate::env::Const { name: nat_mul_n, lparams: vec![], ty: nat_bin_ty, kind: crate::env::Kind::Axiom, unsafe_: false },
            crate::env::Const { name: f_n, lparams: vec![], ty: f_ty, kind: crate::env::Kind::Axiom, unsafe_: false },
        ];
        let mut prev_fn = st.lam(x_n, BI::Default, nat, bv0);
        for i in 0..16u32 {
            let dn = st.names.of(&format!("step_{i}"));
            let body = if i == 0 {
                prev_fn
            } else {
                let mul_n = st.app(nat_mul, bv0);
                let two_n = st.app(mul_n, z2);
                let left = st.app(prev_fn, two_n);
                let add_2n = st.app(nat_add, two_n);
                let two_n_plus_1 = st.app(add_2n, z1);
                let right = st.app(prev_fn, two_n_plus_1);
                let add_l = st.app(nat_add, left);
                let sum = st.app(add_l, right);
                st.lam(x_n, BI::Default, nat, sum)
            };
            consts.push(crate::env::Const {
                name: dn,
                lparams: vec![],
                ty: nat_to_nat,
                kind: crate::env::Kind::Def { value: body, hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false },
                unsafe_: false,
            });
            prev_fn = st.cnst(dn, &[]);
        }
        let expensive = st.app(prev_fn, z0);
        // `source` = `{userArg : Nat} → F (step_15 0)`, `target` = `{_x_0 : Nat} → F 1`.
        let f_exp = st.app(f, expensive);
        let f_z1 = st.app(f, z1);
        let source = st.pi(user_n, BI::Implicit, nat, f_exp);
        let target = st.pi(synth_n, BI::Default, nat, f_z1);

        let mut m = crate::meta::Meta::new(st, crate::env::Env::new(consts), crate::info::Info::default());
        let hb_before = m.heartbeats();
        let mut budget = RecoveryBudget::new();
        let (got, spent_inside) = {
            let mark = m.enter_realization_heartbeats();
            let saved_max = std::mem::replace(&mut m.opts.max_heartbeats, RECOVERY_REDUCTION_LIMIT);
            let saved_synth = std::mem::replace(&mut m.opts.synth_max_heartbeats, RECOVERY_REDUCTION_LIMIT);
            let res = adopt_with_whnf(&mut m, target, source, &mut budget);
            let spent = m.heartbeats().saturating_sub(hb_before);
            m.opts.max_heartbeats = saved_max;
            m.opts.synth_max_heartbeats = saved_synth;
            m.leave_realization_heartbeats(mark);
            (res, spent)
        };
        assert_eq!(got, target, "exhausted reduction must fall back to target without guessing");
        assert!(budget.whnf_exhausted, "expensive reduction must trip the isolated reduction cap");
        assert!(
            spent_inside > RECOVERY_REDUCTION_LIMIT * 1000 && spent_inside < 30_000,
            "reduction should stop promptly at the isolated cap, spent {spent_inside} heartbeats",
        );
        assert_eq!(m.heartbeats(), hb_before, "recovery reduction must not spend the caller's heartbeats");
        assert!(!crate::meta::has_pending(), "caught recovery limit must not leave a pending runtime exception");
        assert!(m.whnf(z1).is_ok(), "caller's Meta timeout state must be restored after recovery");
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
