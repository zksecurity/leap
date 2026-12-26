//! Stock's refusal of an inductive declaration with a taken name (`environment::add_inductive` in
//! `src/kernel/inductive.cpp`). leap's kernel refuses taken names before it checks anything. Stock comes to a name where it
//! checks or adds the constant: another fault of the declaration can come first, and the exception's environment has the
//! constants added by then. Both come from the kernel here, asked about the declaration under names nobody has, with a term
//! that has no type where stock would meet the name.
#![forbid(unsafe_code)]
use crate::core::{Core, KernelReport, RefusalSource};
use crate::elab::Elab;
use crate::env::{Const, Kind, Store};
use crate::expr::{BI, E, Expr};
use crate::kernel::report::{Exception, Level as RLevel, Part, Report, Term};
use crate::meta::{Ex, R};
use crate::name::{Name, Part as NamePart};
use rustc_hash::{FxHashMap, FxHashSet};

/// The types of an inductive declaration with their constructors, each a name and a type.
pub(super) type Types = [(Name, Expr, Vec<(Name, Expr)>)];

/// An inductive declaration as Lean gives it to the kernel.
pub(super) struct Declaration<'a> {
    pub(super) lparams: &'a [Name],
    pub(super) nparams: u32,
    pub(super) types: &'a Types,
    pub(super) unsafe_: bool,
}

/// Where stock comes to a taken name. Constructors count over all types.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum At {
    /// Before the check of a type, whose name or recursor's name is taken.
    Type(usize),
    /// At a type of an earlier type's name, once all types are checked.
    AddType(usize),
    /// Before the check of a constructor.
    Constructor(usize),
    /// Before the check of a constructor whose type has another one of the name.
    Repeated(usize),
    /// At a constructor of the name of an earlier type's constructor, once all constructors are checked.
    AddConstructor(usize),
    /// At a type's recursor, once all is checked but the recursors.
    AddRecursor(usize),
}

/// The first name of `types` that stock finds taken, by a constant (`taken`) or by one of the declaration's own. `recs` are the
/// types' recursors. Those of nested types come later ([`Elab::taken_name_refusal`]).
fn first_taken(types: &Types, recs: &[Name], taken: impl Fn(Name) -> bool) -> Option<(At, Name)> {
    for (i, (t, &rec)) in types.iter().zip(recs).enumerate() {
        if let Some(n) = [t.0, rec].into_iter().find(|&n| taken(n)) { return Some((At::Type(i), n)); }
    }
    let mut names = FxHashSet::default();
    for (i, t) in types.iter().enumerate() {
        if !names.insert(t.0) { return Some((At::AddType(i), t.0)); }
    }
    let mut k = 0;
    for t in types {
        let mut own = FxHashSet::default();
        for &(c, _) in &t.2 {
            if !own.insert(c) { return Some((At::Repeated(k), c)); }
            if taken(c) || names.contains(&c) { return Some((At::Constructor(k), c)); }
            k += 1;
        }
    }
    for (k, &(c, _)) in types.iter().flat_map(|t| &t.2).enumerate() {
        if !names.insert(c) { return Some((At::AddConstructor(k), c)); }
    }
    recs.iter().position(|r| names.contains(r)).map(|i| (At::AddRecursor(i), recs[i]))
}

/// The root of the names that a declaration gets here. Where the name would clash with another of the declaration's, it
/// has a number after it.
const FRESH: &str = "_leap_taken";

fn is_fresh(part: &str) -> bool { part.starts_with(FRESH) }

/// `n` without what [`Fresh`] put in it.
fn original(st: &mut Store, n: Name) -> Name {
    let parts = st.names.parts(n);
    parts.into_iter().fold(Name::ANON, |p, part| match part {
        NamePart::Str(s) if is_fresh(st.names.sym_str(s)) => p,
        part => st.names.mk(p, part),
    })
}

/// A message without what [`Fresh`] put in the names it has.
fn original_text(text: &str) -> String {
    let mut parts = text.split(FRESH);
    let mut out = parts.next().unwrap_or_default().to_owned();
    for part in parts { out.push_str(part.trim_start_matches(|c: char| c == '_' || c.is_ascii_digit()).strip_prefix('.').unwrap_or(part)); }
    out
}

fn original_report(rep: &mut Report) {
    for name in &mut rep.names { name.retain(|p| !matches!(p, Part::Str(s) if is_fresh(s))); }
    if let Exception::Other(text) = &mut rep.exception { *text = original_text(text); }
}

/// `e` with the constants' names, and those of projections' structures, changed by `f`.
fn rename(st: &mut Store, e: Expr, f: &mut impl FnMut(&mut Store, Name) -> Name, done: &mut FxHashMap<Expr, Expr>) -> Expr {
    if let Some(&out) = done.get(&e) { return out; }
    let out = match st.get(e) {
        E::Const(n, levels) => {
            let n = f(st, n);
            st.mk(E::Const(n, levels))
        }
        E::Proj(s, i, x) => {
            let (s, x) = (f(st, s), rename(st, x, f, done));
            st.mk(E::Proj(s, i, x))
        }
        E::App(g, a) => {
            let (g, a) = (rename(st, g, f, done), rename(st, a, f, done));
            st.app(g, a)
        }
        E::Lam(n, bi, t, b) => {
            let (t, b) = (rename(st, t, f, done), rename(st, b, f, done));
            st.lam(n, bi, t, b)
        }
        E::Pi(n, bi, t, b) => {
            let (t, b) = (rename(st, t, f, done), rename(st, b, f, done));
            st.pi(n, bi, t, b)
        }
        E::Let(n, t, v, b, nondep) => {
            let (t, v, b) = (rename(st, t, f, done), rename(st, v, f, done), rename(st, b, f, done));
            st.mk(E::Let(n, t, v, b, nondep))
        }
        E::MData(d, x) => {
            let x = rename(st, x, f, done);
            st.mk(E::MData(d, x))
        }
        _ => e,
    };
    done.insert(e, out);
    out
}

/// The levels of [`untyped`]'s sort.
const LEVELS: usize = 23;

/// A term without a type, which no declaration has: the kernel refuses it as `Sort 0` applied to an argument.
fn untyped(st: &mut Store) -> Expr {
    let mut level = crate::level::LevelStore::ZERO;
    let f = st.sort(level);
    for _ in 0..LEVELS { level = st.lv.succ(level); }
    let a = st.sort(level);
    st.app(f, a)
}

fn refuses_untyped(rep: &Report) -> bool {
    let Exception::FunExpected { expr } = rep.exception else { return false };
    let Term::App(f, a) = rep.terms[expr as usize] else { return false };
    let height = |t: u32| {
        let Term::Sort(mut l) = rep.terms[t as usize] else { return None };
        let mut n = 0;
        while let RLevel::Succ(below) = rep.levels[l as usize] { (l, n) = (below, n + 1); }
        matches!(rep.levels[l as usize], RLevel::Zero).then_some(n)
    };
    height(f) == Some(0) && height(a) == Some(LEVELS)
}

/// `ty` with the domains of its first parameters those of `from` as far as both have some, its body `body` of what comes
/// after them; None if it has fewer than `nparams`.
fn with_params(st: &mut Store, ty: Expr, from: Expr, nparams: u32, body: impl FnOnce(&mut Store, Expr) -> Expr) -> Option<Expr> {
    let (mut rest, mut from, mut params) = (ty, Some(from), Vec::new());
    for _ in 0..nparams {
        let E::Pi(n, bi, domain, b) = st.get(rest) else { return None };
        let domain = match from.map(|f| st.get(f)) {
            Some(E::Pi(_, _, d, b)) => { from = Some(b); d }
            _ => { from = None; domain }
        };
        params.push((n, bi, domain));
        rest = b;
    }
    let body = body(st, rest);
    Some(params.into_iter().rev().fold(body, |b, (n, bi, d)| st.pi(n, bi, d, b)))
}

/// What the kernel says of a declaration: its constants, or why it refuses it.
type Answer = Result<Vec<Const>, (Option<KernelReport>, Ex)>;

impl<C: Core> Elab<C> {
    /// Stock's refusal of `decl`, which leap's kernel refused, if it is of a taken name or its exception's environment lacks
    /// constants; else none.
    pub(super) fn stock_inductive_refusal(&mut self, decl: &Declaration<'_>, refusal: Option<&KernelReport>) -> R<Option<KernelReport>> {
        let recs: Vec<Name> = decl.types.iter().map(|t| self.m.st().names.str(t.0, "rec")).collect();
        let taken = first_taken(decl.types, &recs, |n| self.m.find(n).is_some());
        match (taken, refusal.map(|r| &r.report)) {
            (Some((at, name)), _) => self.taken_name_refusal(decl, at, name).map(Some),
            (None, Some(Report { exception: Exception::AlreadyDeclared { .. }, .. })) => self.taken_nested_recursor_refusal(decl),
            // leap's kernel checks the parameters of the constructors before it adds the types.
            (None, Some(rep)) if rep.provisional.is_empty() && !rep.exhausted()
                && !matches!(rep.exception, Exception::Other(_) | Exception::AlreadyDeclared { .. }) =>
            {
                let Err((Some(types), _)) = self.ask_with_untyped(decl, Place::FirstConstructor)? else { return Ok(None) };
                if !refuses_untyped(&types.report) { return Ok(None); }
                let mut with_types = refusal.expect("a report").clone();
                with_types.report.add_provisional(&types.report);
                Ok(Some(with_types))
            }
            _ => Ok(None),
        }
    }

    fn taken_name_refusal(&mut self, decl: &Declaration<'_>, at: At, name: Name) -> R<KernelReport> {
        let place = match at {
            At::Type(i) => Place::Type(i),
            At::Constructor(k) | At::Repeated(k) => Place::Constructor(k),
            At::AddType(_) => Place::FirstConstructor,
            At::AddConstructor(_) | At::AddRecursor(_) => Place::LastConstructor,
        };
        let mut found = match self.ask_with_untyped(decl, place)? {
            Err((Some(report), _)) => report,
            Err((None, e)) => return Err(e),
            Ok(_) => return Err(Ex::error("the kernel accepted a term without a type")),
        };
        // Stock comes to another fault first.
        if !refuses_untyped(&found.report) { return Ok(found); }
        let constructors: Vec<Const> = self.lean_inductive_block(decl).into_iter().filter(|c| matches!(c.kind, Kind::Ctor { .. })).collect();
        match at {
            At::Type(_) | At::Constructor(_) | At::Repeated(_) => {}
            At::AddType(i) => found.report.provisional.truncate(i),
            At::AddConstructor(k) => found.installed.extend(constructors.into_iter().take(k)),
            At::AddRecursor(i) => {
                let checked = match self.ask(decl, |_, _| {})? {
                    Ok(checked) => checked,
                    Err((Some(report), _)) => return Ok(report),
                    Err((None, e)) => return Err(e),
                };
                found.installed.extend(constructors);
                found.installed.extend(checked.into_iter().filter(|c| matches!(c.kind, Kind::Rec { .. })).take(i));
            }
        }
        let names = &self.m.st_ref().names;
        found.report.exception = match at {
            At::Repeated(_) => Exception::Other(format!("duplicate constructor name '{}'", names.display(name))),
            _ => Exception::AlreadyDeclared { name: found.report.add_name(names, name) },
        };
        Ok(found)
    }

    /// Stock adds a declaration with nested types again after its checks, each type with its constructors and its recursor and
    /// then the recursors of the nested types. The refusal at the first of these whose name is taken.
    fn taken_nested_recursor_refusal(&mut self, decl: &Declaration<'_>) -> R<Option<KernelReport>> {
        let checked = match self.ask(decl, |_, _| {})? {
            Ok(checked) => checked,
            Err((report, e)) => return report.map_or(Err(e), |r| Ok(Some(r))),
        };
        let (recs, own): (Vec<Const>, Vec<Const>) = checked.into_iter().partition(|c| matches!(c.kind, Kind::Rec { .. }));
        let mut recs = recs.into_iter();
        let mut installed = Vec::new();
        for (t, ..) in decl.types {
            installed.extend(own.iter().filter(|c| c.name == *t).cloned());
            installed.extend(own.iter().filter(|c| matches!(c.kind, Kind::Ctor { induct, .. } if induct == *t)).cloned());
            installed.extend(recs.next());
        }
        for rec in recs {
            if self.m.find(rec.name).is_some() || installed.iter().any(|c| c.name == rec.name) {
                let mut refusal = KernelReport::without_source(Report::already_declared(&self.m.st_ref().names, rec.name));
                refusal.installed = installed;
                return Ok(Some(refusal));
            }
            installed.push(rec);
        }
        Ok(None)
    }

    /// Ask the kernel about `decl` with a term that has no type at `place`.
    fn ask_with_untyped(&mut self, decl: &Declaration<'_>, place: Place) -> R<Answer> {
        let nparams = decl.nparams;
        self.ask(decl, |st, types| {
            let bad = untyped(st);
            let Some(first) = types.first().map(|t| t.1) else { return };
            // leap's kernel checks the parameters of all constructors first.
            let good_params = |st: &mut Store, c: &mut (Name, Expr)| if let Some(ty) = with_params(st, c.1, first, nparams, |_, rest| rest) { c.1 = ty; };
            let new = |st: &mut Store| {
                let name = st.names.of(&format!("{FRESH}.untyped"));
                // A first type without all parameters is refused before.
                with_params(st, first, first, nparams, |_, _| bad).map(|ty| (name, ty))
            };
            match place {
                // The parameters are the first type's, which has to have them.
                Place::Type(0) if nparams > 0 => if let E::Pi(n, bi, _, b) = st.get(first) { types[0].1 = st.pi(n, bi, bad, b); },
                Place::Type(i) => types[i].1 = bad,
                Place::Constructor(at) => {
                    let mut from = types.iter_mut().flat_map(|t| &mut t.2).skip(at);
                    let c = from.next().expect("a constructor");
                    let ty = with_params(st, c.1, first, nparams, |st, rest| {
                        let rest = st.lift_loose(rest, 0, 1);
                        st.pi(Name::ANON, BI::Default, bad, rest)
                    });
                    if let Some(ty) = ty { c.1 = ty; }
                    from.for_each(|c| good_params(st, c));
                }
                Place::FirstConstructor => {
                    types.iter_mut().flat_map(|t| &mut t.2).for_each(|c| good_params(st, c));
                    types[0].2.splice(0..0, new(st));
                }
                Place::LastConstructor => types.last_mut().expect("a type").2.extend(new(st)),
            }
        })
    }

    /// Ask the kernel about `decl` under names nobody has, changed by `change`, and take back what it adds. The answer has the
    /// declaration's names again.
    fn ask(&mut self, decl: &Declaration<'_>, change: impl FnOnce(&mut Store, &mut Vec<(Name, Expr, Vec<(Name, Expr)>)>)) -> R<Answer> {
        let taken: FxHashSet<Name> = decl.types.iter().flat_map(|t| std::iter::once(t.0).chain(t.2.iter().map(|c| c.0)))
            .filter(|&n| self.m.find(n).is_some()).collect();
        let st = self.m.st();
        let fresh = |st: &mut Store, root: &str, n: Name| {
            let parts = st.names.parts(n);
            let root = st.names.str(Name::ANON, root);
            parts.into_iter().fold(root, |p, part| st.names.mk(p, part))
        };
        // A recursor's name is a type's with `rec` after it, or `rec_` and a number for a nested type.
        let families: FxHashSet<Name> = decl.types.iter().map(|t| t.0).collect();
        let recursor_like = |st: &Store, n: Name| families.contains(&st.names.prefix(n))
            && st.names.last_str(n).is_some_and(|s| s == "rec" || s.starts_with("rec_"));
        let mut used = FxHashSet::default();
        let mut types = decl.types.to_vec();
        // A name means the first of the declaration's constants that has it.
        let (mut type_names, mut constructor_names): (FxHashMap<Name, Name>, FxHashMap<Name, Name>) = Default::default();
        for (i, t) in types.iter_mut().enumerate() {
            let old = t.0;
            let root = if used.insert(old) && !recursor_like(st, old) { FRESH.to_owned() } else { format!("{FRESH}_{i}") };
            t.0 = fresh(st, &root, old);
            type_names.entry(old).or_insert(t.0);
        }
        for (k, c) in types.iter_mut().flat_map(|t| &mut t.2).enumerate() {
            let old = c.0;
            let root = if used.insert(old) && !recursor_like(st, old) { FRESH.to_owned() } else { format!("{FRESH}_{k}_") };
            c.0 = fresh(st, &root, old);
            constructor_names.entry(old).or_insert(c.0);
        }
        // Where stock checks a term, a taken name still means the constant that has it. The constructors' terms are the
        // exception: the kernel first looks at how they apply the declaration's types.
        let mut in_type = |_: &mut Store, n: Name| match type_names.get(&n).or_else(|| constructor_names.get(&n)) {
            Some(&new) if !taken.contains(&n) => new,
            _ => n,
        };
        let mut in_constructor = |_: &mut Store, n: Name| match (type_names.get(&n), constructor_names.get(&n)) {
            (Some(&new), _) => new,
            (None, Some(&new)) if !taken.contains(&n) => new,
            _ => n,
        };
        let (mut types_done, mut constructors_done) = (FxHashMap::default(), FxHashMap::default());
        for t in &mut types {
            t.1 = rename(st, t.1, &mut in_type, &mut types_done);
            for c in &mut t.2 { c.1 = rename(st, c.1, &mut in_constructor, &mut constructors_done); }
        }
        change(st, &mut types);
        let block = self.lean_inductive_block(&Declaration { types: &types, ..*decl });
        let source = RefusalSource::decls(self.lean_inductive_block(decl));
        let answer = self.checked_prefix()?.probe_inductive(&block);
        if let Some(reason) = self.m.kernel_internal_failure() { return Err(Ex::error(reason)); }
        Ok(match answer {
            Ok(checked) => {
                let st = self.m.st();
                let mut done = FxHashMap::default();
                Ok(checked.into_iter().map(|c| {
                    let ty = rename(st, c.ty, &mut original, &mut done);
                    let mut all = |names: Vec<Name>| names.into_iter().map(|n| original(st, n)).collect::<Vec<_>>();
                    let kind = match c.kind {
                        Kind::Induct { nparams, nindices, all: types, ctors, is_rec, reflexive, nnested } =>
                            Kind::Induct { nparams, nindices, all: all(types), ctors: all(ctors), is_rec, reflexive, nnested },
                        Kind::Ctor { induct, cidx, nparams, nfields } => Kind::Ctor { induct: original(st, induct), cidx, nparams, nfields },
                        Kind::Rec { all: types, nparams, nindices, nmotives, nminors, rules, k } => {
                            let types = all(types);
                            let rules = rules.into_iter().map(|r| crate::env::RecRule {
                                ctor: original(st, r.ctor), rhs: rename(st, r.rhs, &mut original, &mut done), ..r
                            }).collect();
                            Kind::Rec { all: types, nparams, nindices, nmotives, nminors, rules, k }
                        }
                        kind => kind,
                    };
                    Const { name: original(st, c.name), ty, kind, ..c }
                }).collect())
            }
            Err(text) => Err((self.m.take_kernel_report().map(|mut report| {
                original_report(&mut report.report);
                // A refusal of an earlier declaration keeps its own.
                if report.source.decls.first().is_some_and(|c| block.iter().any(|b| b.name == c.name)) { report.source = source; }
                report
            }), Ex::error(original_text(&text)))),
        })
    }
}

/// Where a declaration gets a term without a type ([`Elab::ask_with_untyped`]).
#[derive(Clone, Copy)]
enum Place {
    Type(usize),
    /// Counting over all types.
    Constructor(usize),
    /// A constructor of its own, before all others.
    FirstConstructor,
    /// A constructor of its own, after all others.
    LastConstructor,
}
