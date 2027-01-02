//! `rcases`, `obtain`, and `rintro` (Lean's `Elab/Tactic/RCases.lean`), on Lean's `MVarId.cases`
//! (`Meta/Tactic/Cases.lean` and the `casesOn` instance of `MVarId.induction`).
use crate::meta::kabstract::Occurrences;
use super::Elab;
use super::goal::FVarSubst;
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{MKind, R, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// Lean's `RCasesPatt`, carrying each pattern node's source syntax for InfoTree binder/hover info.
#[derive(Clone, Debug)]
pub(super) enum Pat {
    One(Syntax, Name),
    Clear(Syntax),
    Explicit(Syntax, Box<Pat>),
    /// A pattern with its syntax, type syntax and, once `rcases` elaborated it for its target, the type.
    Typed(Syntax, Box<Pat>, Syntax, Option<Expr>),
    Tuple(Syntax, Vec<Pat>),
    Alts(Syntax, Vec<Pat>),
    Paren(Syntax, Box<Pat>),
}

impl Pat {
    fn blank(e: &mut impl FnMut(&str) -> Name) -> Pat {
        Pat::One(Syntax::missing(), e("_"))
    }
    fn ref_stx(&self) -> &Syntax {
        match self {
            Pat::One(s, _)
            | Pat::Clear(s)
            | Pat::Explicit(s, _)
            | Pat::Typed(s, _, _, _)
            | Pat::Tuple(s, _)
            | Pat::Alts(s, _)
            | Pat::Paren(s, _) => s,
        }
    }
    /// Lean's `RCasesPatt.name?`.
    fn name(&self, underscore: Name, rfl: Name) -> Option<Name> {
        match self {
            Pat::One(_, n) if *n != underscore && *n != rfl => Some(*n),
            Pat::Paren(_, p) | Pat::Typed(_, p, _, _) => p.name(underscore, rfl),
            Pat::Alts(_, ps) if ps.len() == 1 => ps[0].name(underscore, rfl),
            _ => None,
        }
    }
    fn as_tuple(&self) -> (bool, Vec<Pat>) {
        match self {
            Pat::Paren(_, p) => p.as_tuple(),
            Pat::Explicit(_, p) => (true, p.as_tuple().1),
            Pat::Tuple(_, ps) => (false, ps.clone()),
            p => (false, vec![p.clone()]),
        }
    }
    fn as_alts(&self) -> Vec<Pat> {
        match self {
            Pat::Paren(_, p) => p.as_alts(),
            Pat::Alts(_, ps) => ps.clone(),
            p => vec![p.clone()],
        }
    }
}

impl<C: Core> Elab<C> {
    pub(super) fn last_kind(&self, s: &Syntax) -> String {
        let n = s.kind();
        self.m.st_ref().names.last_str(n).unwrap_or("").to_string()
    }

    /// Lean's `RCasesPatt.parse`. An identifier a macro spliced into a pattern (`⟨a, $h⟩` with `h : Ident`) is the
    /// `rcasesPat.one` that Lean's `Coe Ident (TSyntax `rcasesPat)` makes of it when the quotation is elaborated.
    fn parse_pat(&mut self, s: &Syntax) -> R<Pat> {
        if let Some(n) = s.ident_name() {
            return Ok(Pat::One(s.clone(), n));
        }
        match self.last_kind(s).as_str() {
            "rcasesPatLo" => {
                let p = self.parse_pat(&s.arg(0))?;
                Ok(if s.arg(1).nargs() > 0 { Pat::Typed(s.clone(), Box::new(p), s.arg(1).arg(1), None) } else { p })
            }
            "rcasesPatMed" => {
                let ps: Vec<Pat> = s.arg(0).args().iter().filter(|a| a.atom_val().is_none()).map(|a| self.parse_pat(a)).collect::<R<_>>()?;
                Ok(if ps.len() == 1 { ps.into_iter().next().unwrap() } else { Pat::Alts(s.clone(), ps) })
            }
            "one" => {
                let id = s.arg(0);
                let n = id.ident_name().unwrap_or_else(|| self.m.n("_"));
                Ok(Pat::One(id, n))
            }
            "ignore" => Ok(Pat::One(s.clone(), self.m.n("_"))),
            "clear" => Ok(Pat::Clear(s.clone())),
            "explicit" => Ok(Pat::Explicit(s.clone(), Box::new(self.parse_pat(&s.arg(1))?))),
            "tuple" => {
                let ps = s.arg(1).args().iter().filter(|a| a.atom_val().is_none()).map(|a| self.parse_pat(a)).collect::<R<_>>()?;
                Ok(Pat::Tuple(s.clone(), ps))
            }
            "paren" => Ok(Pat::Paren(s.clone(), Box::new(self.parse_pat(&s.arg(1))?))),
            k => err(format!("rcases: unsupported pattern {k}")),
        }
    }

    /// Lean's `processConstructor`: the names `cases` gives the fields and the patterns they are
    /// matched against.
    fn process_constructor(&mut self, ref_stx: &Syntax, infos: &[BI], explicit: bool, idx: usize, ps: &[Pat]) -> (Vec<Name>, Vec<Pat>) {
        let us = self.m.n("_");
        let rfl = self.m.n("rfl");
        if idx >= infos.len() {
            return (Vec::new(), Vec::new());
        }
        if !explicit && infos[idx] != BI::Default {
            let (mut ns, mut tl) = self.process_constructor(ref_stx, infos, explicit, idx + 1, ps);
            ns.insert(0, us);
            tl.insert(0, Pat::One(Syntax::missing(), us));
            return (ns, tl);
        }
        if idx + 1 < infos.len() {
            let p = ps.first().cloned().unwrap_or_else(|| Pat::One(Syntax::missing(), us));
            let rest = if ps.is_empty() { &[][..] } else { &ps[1..] };
            let (mut ns, mut tl) = self.process_constructor(ref_stx, infos, explicit, idx + 1, rest);
            ns.insert(0, p.name(us, rfl).unwrap_or(us));
            tl.insert(0, p);
            return (ns, tl);
        }
        match ps {
            [] => (vec![us], vec![Pat::One(Syntax::missing(), us)]),
            [p] => (vec![p.name(us, rfl).unwrap_or(us)], vec![p.clone()]),
            ps => {
                let t = Pat::Tuple(ref_stx.clone(), ps.to_vec());
                (vec![us], vec![if explicit { Pat::Explicit(ref_stx.clone(), Box::new(t)) } else { t }])
            }
        }
    }

    /// The binder infos of a constructor's parameters and fields.
    fn ctor_infos(&mut self, c: Name) -> Vec<BI> {
        let Some(ci) = self.m.find(c) else { return Vec::new() };
        let mut t = ci.ty;
        let mut out = Vec::new();
        while let E::Pi(_, bi, _, b) = self.m.st_ref().get(t) {
            out.push(bi);
            t = b;
        }
        out
    }

    /// Lean's `processConstructors`.
    fn process_constructors(&mut self, ref_stx: &Syntax, params: usize, ctors: &[Name], ps: &[Pat]) -> (Vec<(bool, Vec<Name>)>, Vec<(Name, Vec<Pat>)>) {
        let mut names = Vec::new();
        let mut r = Vec::new();
        let us = self.m.n("_");
        let mut ps = ps.to_vec();
        for (i, &c) in ctors.iter().enumerate() {
            let infos = self.ctor_infos(c);
            let last = i + 1 == ctors.len();
            let (explicit, h) = if last && ps.len() > 1 {
                let all = std::mem::take(&mut ps);
                (false, vec![Pat::Alts(ref_stx.clone(), all)])
            } else {
                let p = if ps.is_empty() { Pat::One(Syntax::missing(), us) } else { ps.remove(0) };
                p.as_tuple()
            };
            let (ns, pats) = self.process_constructor(ref_stx, &infos, explicit, params, &h);
            names.push((true, ns));
            r.push((c, pats));
        }
        (names, r)
    }

    /// Whether `cases` on `x` closes `g`, leaving no alternatives.
    pub(super) fn cases_closes(&mut self, g: u32, x: u32) -> bool {
        self.meta_cases(g, x, &[], false, None).is_ok_and(|subs| subs.is_empty())
    }


    fn apply_subst(&mut self, fs: &FVarSubst, e: Expr) -> Expr {
        let mut e = e;
        while let E::FVar(x) = self.m.st_ref().get(e) {
            match fs.get(&x) {
                Some(&v) if v != e => e = v,
                _ => break,
            }
        }
        e
    }

    fn add_rcases_mdata_info(&mut self, reference: &Syntax, e: Expr) {
        if self.info.enabled && !reference.is_missing() {
            let empty = self.m.st().kv(&[]);
            let wrapped = self.m.st().mdata(empty, e);
            self.add_term_info(reference, wrapped, None, None, super::info_tree::Elaborator::Anonymous, false);
        }
    }

    /// Lean's `rcasesContinue` with `finish` as the final continuation.
    fn rc_continue(
        &mut self,
        g: u32,
        fs: FVarSubst,
        clears: Vec<u32>,
        to_tag: &[(Syntax, u32)],
        mut pats: Vec<(Pat, Expr)>,
    ) -> R<Goals> {
        if pats.is_empty() {
            return self.rc_finish(g, &fs, &clears, to_tag);
        }
        let (p, e) = pats.remove(0);
        self.rc_core(g, fs, clears, to_tag, e, p, pats)
    }

    /// Lean's `RCases.finish`: clear the `-` hypotheses (and what depends on them), then record
    /// binder info for any `h : e` target names (`to_tag`).
    fn rc_finish(&mut self, g: u32, fs: &FVarSubst, clears: &[u32], to_tag: &[(Syntax, u32)]) -> R<Goals> {
        let mut g = g;
        let mut xs: Vec<u32> = Vec::new();
        for &c in clears {
            let ce = self.m.st().fvar(c);
            let ce = self.apply_subst(fs, ce);
            if let E::FVar(y) = self.m.st_ref().get(ce) {
                xs.push(y);
            }
        }
        if !xs.is_empty() {
            self.goal_type(g);
            let lctx = self.m.lctx();
            for x in &mut xs { *x = self.m.local_fvar(lctx, *x).unwrap_or(*x); }
            let all = self.m.ctx_fvars(self.m.lctx());
            for y in all {
                let d = self.m.fdecl(y);
                let (t, v) = (d.ty, d.val);
                let mut f = self.fvars_of(t);
                if let Some(v) = v {
                    f.extend(self.fvars_of(v));
                }
                if !xs.contains(&y) && f.iter().any(|z| xs.contains(z)) {
                    xs.push(y);
                }
            }
            for &x in xs.iter().rev() {
                g = self.try_clear(g, x);
            }
        }
        if self.info.enabled && !to_tag.is_empty() {
            let saved = self.m.lctx();
            self.enter_goal(g);
            for (stx, fvar) in to_tag {
                let fv = self.m.st().fvar(*fvar);
                let e = self.apply_subst(fs, fv);
                self.add_local_var_info(stx, e);
            }
            self.m.set_lctx(saved);
        }
        Ok(vec![g])
    }

    /// Lean's `rcasesCore`, whose errors are at the pattern.
    #[allow(clippy::too_many_arguments)]
    fn rc_core(&mut self, g: u32, fs: FVarSubst, clears: Vec<u32>, to_tag: &[(Syntax, u32)], e: Expr, pat: Pat, rest: Vec<(Pat, Expr)>) -> R<Goals> {
        let at = pat.ref_stx().clone();
        self.with_ref(&at, |me| me.rc_core_at(g, fs, clears, to_tag, e, pat, rest))
    }

    /// `rcasesCore`'s `asFVar`.
    fn rcases_fvar(&mut self, e: Expr) -> R<u32> {
        match self.m.st_ref().get(e) {
            E::FVar(x) => Ok(x),
            _ => self.throw_msg(crate::md!["Tactic `rcases` failed: `", e, "` is not a free variable"]),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn rc_core_at(
        &mut self,
        g: u32,
        fs: FVarSubst,
        mut clears: Vec<u32>,
        to_tag: &[(Syntax, u32)],
        e: Expr,
        pat: Pat,
        rest: Vec<(Pat, Expr)>,
    ) -> R<Goals> {
        let e = self.apply_subst(&fs, e);
        self.goal_type(g);
        let rfl = self.m.n("rfl");
        match pat {
            Pat::One(ref_stx, n) if n == rfl => {
                self.synthesize(super::Postpone::No)?;
                self.add_rcases_mdata_info(&ref_stx, e);
                let x = self.rcases_fvar(e)?;
                let (fs, g) = self.subst_eq(g, x, fs)?;
                self.rc_continue(g, fs, clears, to_tag, rest)
            }
            Pat::One(ref_stx, _) => {
                if self.info.enabled && !ref_stx.is_missing() && matches!(self.m.st_ref().get(e), E::FVar(_)) {
                    self.add_local_var_info(&ref_stx, e);
                }
                self.rc_continue(g, fs, clears, to_tag, rest)
            }
            Pat::Clear(ref_stx) => {
                self.add_rcases_mdata_info(&ref_stx, e);
                if let E::FVar(x) = self.m.st_ref().get(e) {
                    clears.push(x);
                }
                self.rc_continue(g, fs, clears, to_tag, rest)
            }
            Pat::Typed(ref_stx, p, ty, elaborated) => {
                self.add_rcases_mdata_info(&ref_stx, e);
                let expected = match elaborated {
                    Some(t) => {
                        // `elabType` of the type's syntax.
                        self.take_macro_scopes(1);
                        t
                    }
                    None => self.elab_type(&ty)?,
                };
                let et = self.m.infer(e)?;
                if !self.m.is_def_eq(et, expected)? {
                    return self.throw_type_mismatch("Tactic `rcases` failed: scrutinee", expected, et, e);
                }
                if let E::FVar(x) = self.m.st_ref().get(e) {
                    let expected = self.m.instantiate_mvars(expected);
                    if self.m.fdecl(x).ty != expected {
                        let (subst, g) = self.replace_local_defeq(g, x, expected)?;
                        let mut fs = fs;
                        fs.extend(subst);
                        return self.rc_core(g, fs, clears, to_tag, e, *p, rest);
                    }
                }
                self.rc_core(g, fs, clears, to_tag, e, *p, rest)
            }
            Pat::Paren(ref_stx, p) => {
                self.add_rcases_mdata_info(&ref_stx, e);
                self.rc_core(g, fs, clears, to_tag, e, *p, rest)
            }
            Pat::Alts(ref_stx, ps) if ps.len() == 1 => {
                self.add_rcases_mdata_info(&ref_stx, e);
                let p = ps.into_iter().next().unwrap();
                self.rc_core(g, fs, clears, to_tag, e, p, rest)
            }
            pat => {
                let ref_stx = pat.ref_stx().clone();
                self.add_rcases_mdata_info(&ref_stx, e);
                let x = self.rcases_fvar(e)?;
                self.synthesize(super::Postpone::No)?;
                let t = self.m.infer(e)?;
                let t = self.whnf_d(t)?;
                let f = self.m.st_ref().app_fn(t);
                let kind = self.m.st_ref().const_name(f).and_then(|c| self.m.const_kind(c).cloned());
                let (mut r, subs) = match kind {
                    Some(crate::env::Kind::Induct { nparams, ctors, .. }) => {
                        let (names, r) = self.process_constructors(&ref_stx, nparams as usize, &ctors, &pat.as_alts());
                        // Lean 4.38 `RCases`: `g.cases e.fvarId! altVarNames (useNatCasesAuxOn := true) (invertBijections := true)`.
                        (r, self.meta_cases_with(g, x, &names, true, None, true)?)
                    }
                    Some(crate::env::Kind::Quot(0)) => {
                        let pat = pat.as_alts().into_iter().next().unwrap_or_else(|| Pat::One(Syntax::missing(), self.m.n("_")));
                        let (explicit, tuple) = pat.as_tuple();
                        let (names, pats) = self.process_constructor(&ref_stx, &[BI::Default], explicit, 0, &tuple);
                        let sub = self.quot_induction(g, x, names[0])?;
                        (vec![(sub.ctor.unwrap(), pats)], vec![sub])
                    }
                    _ => return self.throw_msg(crate::md!["Tactic `rcases` failed: `", e, " : ", t, "` is not an inductive datatype"]),
                };
                let mut out = Vec::new();
                for s in subs {
                    // `align`: the first remaining pattern for this constructor.
                    let Some(i) = r.iter().position(|(c, _)| Some(*c) == s.ctor) else { continue };
                    let (_, ps) = r.remove(i);
                    let mut fs2 = fs.clone();
                    fs2.extend(s.subst);
                    let mut pats: Vec<(Pat, Expr)> = ps.into_iter().zip(s.fields).collect();
                    pats.extend(rest.iter().cloned());
                    out.extend(self.rc_continue(s.g, fs2, clears.clone(), to_tag, pats)?);
                }
                Ok(out)
            }
        }
    }

    /// Lean's `RCases.rcases`: the targets elaborated, those that are not variables or are named
    /// `h : e` generalized (`generalizeExceptFVar`, the variable named by its pattern), then the
    /// patterns matched.
    fn rcases_targets(&mut self, g: u32, tgts: &[(Option<(Option<Syntax>, Name)>, Syntax)], pat: Pat) -> R<Goals> {
        // Lean's `rcases` runs in one `withSynthesize`: the targets are elaborated, generalized and matched before
        // their pending problems are synthesized (a postponed term in a target is not abstracted from the goal).
        self.with_synthesize(|me| me.rcases_targets_core(g, tgts, pat))
    }

    fn rcases_targets_core(&mut self, g: u32, tgts: &[(Option<(Option<Syntax>, Name)>, Syntax)], pat: Pat) -> R<Goals> {
        let us = self.m.n("_");
        let rfl = self.m.n("rfl");
        let ref_stx = pat.ref_stx().clone();
        let pats: Vec<Pat> = match tgts.len() {
            0 => return Ok(vec![g]),
            1 => vec![pat],
            n => {
                let infos = vec![BI::Default; n];
                self.process_constructor(&ref_stx, &infos, false, 0, &pat.as_tuple().1).1
            }
        };
        // Each target elaborated in the goal's context (`Term.elabTerm tgt ty`), before any is generalized.
        self.goal_type(g);
        let mut elaborated = Vec::new();
        for ((h, t), p) in tgts.iter().zip(pats) {
            // A typed pattern keeps the type elaborated here (`exprToSyntax`).
            let (p, ty_ref, ty_stx) = match p {
                Pat::Typed(r, p2, ty_stx, _) => (*p2, Some(r), Some(ty_stx)),
                p => (p, None, None),
            };
            let ty = match &ty_stx {
                Some(s) => {
                    let ty = self.elab_type(s)?;
                    // `exprToSyntax`.
                    self.take_macro_scopes(2);
                    Some(ty)
                }
                None => None,
            };
            let e = self.elab_ensuring(t, ty)?;
            let p = match (ty_ref, ty_stx, ty) {
                (Some(r), Some(s), Some(ty)) => Pat::Typed(r, Box::new(p), s, Some(self.m.instantiate_mvars(ty))),
                _ => p,
            };
            elaborated.push((p, e, h.clone()));
        }
        // `generalizeExceptFVar`: the targets that are not variables, or are named `h : e`, generalized together,
        // each new variable named by its pattern.
        let mut args = Vec::new();
        let mut h_idents: Vec<Option<Syntax>> = Vec::new();
        for (p, e, h) in &elaborated {
            let e = self.m.instantiate_mvars(*e);
            if !(matches!(self.m.st_ref().get(e), E::FVar(_)) && h.is_none()) {
                let h_name = h.as_ref().map(|(stx, n)| {
                    h_idents.push(stx.clone());
                    *n
                });
                args.push((e, p.name(us, rfl), h_name));
            }
        }
        let (vars, g) = if args.is_empty() { (Vec::new(), g) } else { self.generalize(g, &args)? };
        let gen_count = args.len();
        let to_tag: Vec<(Syntax, u32)> = h_idents
            .into_iter()
            .zip(vars[gen_count..].iter().copied())
            .filter_map(|(stx, fvar)| stx.map(|s| (s, fvar)))
            .collect();
        let mut new_vars = vars[..gen_count].iter().copied();
        let mut pairs = Vec::new();
        for (p, e, h) in elaborated {
            let e = self.m.instantiate_mvars(e);
            let x = match self.m.st_ref().get(e) {
                E::FVar(x) if h.is_none() => x,
                _ => new_vars.next().expect("a generalized target's variable"),
            };
            let xe = self.m.st().fvar(x);
            pairs.push((p, xe));
        }
        self.rc_continue(g, FVarSubst::default(), Vec::new(), &to_tag, pairs)
    }

    /// `rcases e,* (with pat)?`.
    pub(super) fn tac_rcases(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let tk = stx.arg(0);
        let pat = if stx.arg(2).nargs() > 0 { self.parse_pat(&stx.arg(2).arg(1))? } else { Pat::Tuple(tk, Vec::new()) };
        let mut tgts = Vec::new();
        for t in stx.arg(1).args().iter().filter(|a| a.atom_val().is_none()) {
            // `h : e`, the name a `binderIdent`.
            let h = (t.arg(0).nargs() > 0).then(|| {
                let hs = t.arg(0).arg(0).arg(0);
                match hs.ident_name() {
                    Some(n) => (Some(hs), n),
                    None => {
                        let h = self.m.n("h");
                        let name = self.inaccessible(h);
                        let ident = Syntax::with_info(
                            crate::syntax::Node::Ident(name, crate::syntax::IdentMeta::EMPTY),
                            hs.synth_info_canonical(),
                        );
                        (Some(ident), name)
                    }
                }
            });
            tgts.push((h, t.arg(1)));
        }
        let gs = self.rcases_targets(g, &tgts, pat)?;
        goals.splice(0..1, gs);
        Ok(())
    }

    /// `obtain pat (: ty)? (:= vals)?`.
    pub(super) fn tac_obtain(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let tk = stx.arg(0);
        let pat = if stx.arg(1).nargs() > 0 { Some(self.parse_pat(&stx.arg(1).arg(0))?) } else { None };
        let ty = (stx.arg(2).nargs() > 0).then(|| stx.arg(2).arg(1));
        if stx.arg(3).nargs() > 0 {
            let mut p = pat.unwrap_or_else(|| Pat::One(tk.clone(), self.m.n("_")));
            if let Some(t) = ty {
                p = Pat::Typed(tk, Box::new(p), t, None);
            }
            let vals: Vec<(Option<(Option<Syntax>, Name)>, Syntax)> = stx.arg(3).arg(1).args().iter().filter(|a| a.atom_val().is_none()).map(|a| (None, a.clone())).collect();
            let gs = self.rcases_targets(g, &vals, p)?;
            goals.splice(0..1, gs);
            return Ok(());
        }
        let Some(t) = ty else { return err("obtain requires either an expected type or a value") };
        // `obtainNone`: a goal for the type first, then the match on the new hypothesis.
        self.goal_type(g);
        let tye = self.with_synthesize(|el| el.elab_type(&t))?;
        let this = self.m.n("this");
        let us = self.m.n("_");
        let rfl = self.m.n("rfl");
        let p = pat.unwrap_or_else(|| Pat::One(tk, this));
        let g1 = self.m.new_mvar(tye, MKind::SyntheticOpaque);
        let name = p.name(us, rfl).unwrap_or(Name::ANON);
        let g2 = self.assert_hyp(g, name, tye, g1)?;
        let (v, g3) = self.intro_n(g2, 1, &[], false, false)?;
        let ve = self.m.st().fvar(v[0]);
        let gs = self.rc_core(g3, FVarSubst::default(), Vec::new(), &[], ve, p, Vec::new())?;
        let mut all = vec![self.mvar_id(g1)];
        all.extend(gs);
        goals.splice(0..1, all);
        Ok(())
    }

    /// `rintro pats* (: ty)?`.
    pub(super) fn tac_rintro(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let ty = (stx.arg(2).nargs() > 0).then(|| stx.arg(2).arg(1));
        let pats = self.expand_rintro_patterns(&Syntax::missing(), stx.arg(1).args(), ty.as_ref())?;
        let g = self.main_goal_pub(goals)?;
        let gs = self.rintro(g, &pats)?;
        goals.splice(0..1, gs);
        Ok(())
    }

    /// Lean's `RCases.rintro`: the patterns introduced in turn on each goal, in one `withSynthesize`, whose final
    /// synthesis also settles the postponed universe constraints.
    pub(super) fn rintro(&mut self, g: u32, pats: &[Pat]) -> R<Goals> {
        self.with_synthesize(|me| {
            let mut cur = vec![g];
            for p in pats {
                let mut next = Vec::new();
                for g in cur {
                    next.extend(me.rintro_one(g, p.clone())?);
                }
                cur = next;
            }
            Ok(cur)
        })
    }

    /// Lean's `expandRIntroPats`: flatten grouped binders, applying the nearest enclosing type to each pattern.
    pub(super) fn expand_rintro_patterns(&mut self, ref_stx: &Syntax, pats: &[Syntax], ty: Option<&Syntax>) -> R<Vec<Pat>> {
        let mut out = Vec::new();
        for p in pats {
            match self.last_kind(p).as_str() {
                "one" => {
                    let pat = self.parse_pat(&p.arg(0))?;
                    out.push(match ty {
                        Some(ty) => Pat::Typed(ref_stx.clone(), Box::new(pat), ty.clone(), None),
                        None => pat,
                    });
                }
                "binder" => {
                    let inner = p.arg(1);
                    let inner_pats = inner.args();
                    let inner_ref = if inner_pats.len() == 1 { p.clone() } else { Syntax::missing() };
                    let inner_ty = (p.arg(2).nargs() > 0).then(|| p.arg(2).arg(1));
                    out.extend(self.expand_rintro_patterns(&inner_ref, inner_pats, inner_ty.as_ref().or(ty))?);
                }
                _ => return err("rintro: unsupported binder pattern"),
            }
        }
        Ok(out)
    }

    /// The syntax of `expandRIntroPats`'s patterns, in the order `expand_rintro_patterns` gives them: each pattern
    /// with the type of its nearest enclosing ascription.
    pub(super) fn rintro_pattern_stxs(&self, pats: &[Syntax], ty: Option<&Syntax>, out: &mut Vec<(Syntax, Option<Syntax>)>) {
        for p in pats {
            match self.last_kind(p).as_str() {
                "one" => out.push((p.arg(0), ty.cloned())),
                "binder" => {
                    let inner_ty = (p.arg(2).nargs() > 0).then(|| p.arg(2).arg(1));
                    self.rintro_pattern_stxs(p.arg(1).args(), inner_ty.as_ref().or(ty), out);
                }
                _ => {}
            }
        }
    }

    /// `rintro p` for one binder of the target of `g`.
    pub(super) fn rintro_one(&mut self, g: u32, p: Pat) -> R<Goals> {
        let us = self.m.n("_");
        let rfl = self.m.n("rfl");
        let name = p.name(us, rfl).unwrap_or(us);
        let (v, g2) = self.intro_n(g, 1, &[name], false, false)?;
        let ve = self.m.st().fvar(v[0]);
        self.rc_core(g2, FVarSubst::default(), Vec::new(), &[], ve, p, Vec::new())
    }

}
