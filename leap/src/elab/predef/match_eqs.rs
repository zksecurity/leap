//! Lean's `Meta/Match/MatchEqs`: the conditional equations `M.eq_i` of a matcher `M` and its splitter, realized
//! on demand with Lean's statements.
use super::super::{CompileErrors, Elab};
use crate::core::Core;
use crate::env::{Const, Block, Kind};
use crate::expr::{BI, E, Expr};
use crate::info::MatcherInfo;
use crate::meta::{R, Transparency, err};
use crate::name::Name;
use num_bigint::{BigUint, Sign};


/// A matcher's equations (Lean 4.39 `MatchEqns`).
#[derive(Clone, Debug)]
pub struct MatchEqns {
    pub eqn_names: Vec<Name>,
}

/// A matcher's splitter (Lean 4.39 `Match.Splitter`).
#[derive(Clone, Debug)]
pub struct Splitter {
    pub name: Name,
    pub levels: Vec<crate::level::Level>,
    pub uelim_pos: Option<usize>,
    pub alt_infos: Vec<crate::info::AltInfo>,
}

impl<C: Core> Elab<C> {
    /// Lean's `mkPrivateName`: `_private.<module>.0.n` for the user name of `n`.
    pub fn mk_private_name(&mut self, n: Name) -> Name {
        let n = self.private_to_user(n);
        let p = self.m.k().private_prefix;
        let main = self.main_module();
        let p = self.m.st().names.append(p, main);
        let p = self.m.st().names.num(p, 0);
        self.m.st().names.append(p, n)
    }

    /// Lean's `Match.unfoldNamedPattern`: `namedPattern x p h` replaced by `p` throughout.
    pub(in crate::elab) fn unfold_named_pattern(&mut self, e: Expr) -> Expr {
        let np = self.m.n("namedPattern");
        if !self.mentions_any(e, &[np]) {
            return e;
        }
        fn visit(st: &mut crate::env::Store, e: Expr, np: Name) -> Expr {
            st.replace(e, &mut |st, x, _| {
                let (h, args) = st.app_args(x);
                (st.const_name(h) == Some(np) && args.len() == 4).then(|| visit(st, args[2], np))
            })
        }
        visit(self.m.st(), e, np)
    }

    /// Lean's `forallAltVarsTelescope` and `forallAltTelescope`: the locals `ys` of an alternative's pattern
    /// variables (the equations of named patterns eliminated, a `Unit` thunk instantiated), its discriminant
    /// equations `eqs`, the arguments that apply the alternative, and the alternative's result type.
    pub(super) fn forall_alt_telescope(&mut self, alt_type: Expr, num_fields: usize, has_unit_thunk: bool, num_discr_eqs: usize) -> R<(Vec<Expr>, Vec<Expr>, Vec<Expr>, Expr)> {
        let mut ys: Vec<Expr> = Vec::new();
        let mut args: Vec<Expr> = Vec::new();
        let mut ty;
        if has_unit_thunk {
            let t = self.m.whnf_forall(alt_type)?;
            let t = self.unfold_named_pattern(t);
            let unit = self.m.n("Unit.unit");
            let unit = self.cnst(unit, &[]);
            ty = self.instantiate_forall(t, &[unit])?;
            args.push(unit);
        } else {
            ty = alt_type;
            let mut subst: Vec<(Expr, Expr)> = Vec::new();
            let mut batch: Vec<Expr> = Vec::new();
            for _ in 0..num_fields {
                let (n, d, b) = if let E::Pi(n, _, d, b) = self.m.st_ref().get(ty) {
                    (n, self.m.st().instantiate_rev(d, &batch), b)
                } else {
                    if !batch.is_empty() {
                        ty = self.m.st().instantiate_rev(ty, &batch);
                        batch.clear();
                    }
                    let t = self.m.whnf_forall(ty)?;
                    let E::Pi(n, _, d, b) = self.m.st_ref().get(t) else { return err("expecting more alternative parameters") };
                    (n, d, b)
                };
                let mut d = self.unfold_named_pattern(d);
                for &(x, v) in &subst {
                    let i = self.m.fvar_id(x);
                    d = self.replace_fvar(d, i, v);
                }
                let y = self.m.push_local(n, d, None, BI::Default, false);
                // A named pattern's equation `h : x = p` eliminates `x` (`x := p`, `h := rfl`).
                if let Some((_, lhs, rhs)) = self.match_eq(d)?
                    && matches!(self.m.st_ref().get(lhs), E::FVar(_))
                    && ys.contains(&lhs)
                    && args.contains(&lhs)
                {
                    batch.push(y);
                    let mut ty_new = self.m.st().instantiate_rev(b, &batch);
                    batch.clear();
                    if self.is_named_pattern_proof(ty_new, y) {
                        ys.retain(|&z| z != lhs);
                        for a in args.iter_mut() {
                            if *a == lhs {
                                *a = rhs;
                            }
                        }
                        let refl = self.mk_eq_refl(rhs)?;
                        let li = self.m.fvar_id(lhs);
                        ty_new = self.replace_fvar(ty_new, li, rhs);
                        let yi = self.m.fvar_id(y);
                        ty_new = self.replace_fvar(ty_new, yi, refl);
                        subst.push((lhs, rhs));
                        subst.push((y, refl));
                        args.push(refl);
                        ty = ty_new;
                        continue;
                    }
                    ys.push(y);
                    args.push(y);
                    ty = ty_new;
                    continue;
                }
                batch.push(y);
                ys.push(y);
                args.push(y);
                ty = b;
            }
            if !batch.is_empty() {
                ty = self.m.st().instantiate_rev(ty, &batch);
            }
            ty = self.unfold_named_pattern(ty);
        }
        let mut eqs = Vec::new();
        let mut eq_start = 0usize;
        for _ in 0..num_discr_eqs {
            let (n, d, b) = if let E::Pi(n, _, d, b) = self.m.st_ref().get(ty) {
                (n, self.m.st().instantiate_rev(d, &eqs[eq_start..]), b)
            } else {
                if eq_start < eqs.len() {
                    ty = self.m.st().instantiate_rev(ty, &eqs[eq_start..]);
                    eq_start = eqs.len();
                }
                let t = self.m.whnf_forall(ty)?;
                let E::Pi(n, _, d, b) = self.m.st_ref().get(t) else { return err("expecting discriminant equations") };
                (n, d, b)
            };
            let arg = if let Some((_, _, rhs)) = self.match_eq(d)? {
                self.mk_eq_refl(rhs)?
            } else {
                let (h, hargs) = self.m.st_ref().app_args(d);
                let heq = self.m.n("HEq");
                if self.m.st_ref().const_name(h) != Some(heq) || hargs.len() != 4 {
                    return err("unexpected match alternative type");
                }
                let u = self.m.get_level(hargs[2])?;
                let c = self.m.n("HEq.refl");
                let c = self.cnst(c, &[u]);
                self.m.st().apps(c, &[hargs[2], hargs[3]])
            };
            let eq = self.m.push_local(n, d, None, BI::Default, false);
            ty = b;
            eqs.push(eq);
            args.push(arg);
        }
        if eq_start < eqs.len() {
            ty = self.m.st().instantiate_rev(ty, &eqs[eq_start..]);
        }
        let ty = self.unfold_named_pattern(ty);
        Ok((ys, eqs, args, ty))
    }

    /// Whether `ty` mentions `namedPattern _ _ _ h`.
    fn is_named_pattern_proof(&mut self, ty: Expr, h: Expr) -> bool {
        let np = self.m.n("namedPattern");
        let st = self.m.st_ref();
        let mut stack = vec![ty];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            let (f, args) = st.app_args(e);
            if st.const_name(f) == Some(np) && args.len() == 4 && args[3] == h {
                return true;
            }
            match st.get(e) {
                E::App(a, b) => stack.extend([a, b]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        false
    }

    /// Lean 4.39 `getEquationForImpl`: realize the match equation `eq_{alt_idx+1}` of matcher `m` if missing.
    pub fn match_eqn_for(&mut self, m: Name, alt_idx: usize) -> R<Name> {
        let Some(mi) = self.m.info().matchers.get(&m).map(|m| m.to_owned()) else {
            return err(format!("`{}` is not a matcher function", self.m.st_ref().names.display(m)));
        };
        if alt_idx >= mi.alt_num_params.len() {
            return err(format!("`{}` does not have alternative {}", self.m.st_ref().names.display(m), alt_idx + 1));
        }
        let base = self.mk_private_name(m);
        let thm_name = self.m.st().names.str(base, &format!("eq_{}", alt_idx + 1));
        if self.m.find(thm_name).is_some() {
            if !self.contains_on_branch(thm_name) {
                self.replay_found_realization(thm_name);
            }
            return Ok(thm_name);
        }
        let old = self.m.transparency();
        self.m.set_transparency(Transparency::Default);
        let r = self.realize_const(m, thm_name, |me| {
            let eta = me.m.enter_eta_struct(false);
            let r = me.match_eqn_realize(m, &mi, alt_idx, thm_name);
            me.m.exit_eta_struct(eta);
            r
        });
        self.m.set_transparency(old);
        r?;
        Ok(thm_name)
    }

    /// Lean 4.39 `getEquationsForImpl`: the equations of the matcher `m`, each realized when missing.
    pub fn match_eqns(&mut self, m: Name) -> R<MatchEqns> {
        let Some(mi) = self.m.info().matchers.get(&m).map(|m| m.to_owned()) else {
            return err(format!("`{}` is not a matcher function", self.m.st_ref().names.display(m)));
        };
        let n_alts = mi.alt_num_params.len();
        let mut eqn_names = Vec::with_capacity(n_alts);
        for i in 0..n_alts {
            eqn_names.push(self.match_eqn_for(m, i)?);
        }
        Ok(MatchEqns { eqn_names })
    }

    fn match_eqn_realize(&mut self, m: Name, mi: &MatcherInfo, alt_idx: usize, thm_name: Name) -> R<()> {
        if self.m.find(thm_name).is_some() {
            return Ok(());
        }
        let Some(c) = self.m.find(m).cloned() else { return err("unknown matcher") };
        let (types, alt_infos) = self.match_eqns_types_and_infos(m, mi)?;
        self.add_match_eqn(
            m,
            alt_idx,
            mi.num_discrs as usize,
            alt_infos[alt_idx].num_overlaps as usize,
            thm_name,
            c.lparams,
            types[alt_idx],
        )
    }

    /// Lean 4.39 `getSplitterForImpl`: realize `splitter` (`prop = true`) or `psplitter` (`prop = false`) for `m`.
    pub fn match_splitter_for(&mut self, m: Name, prop: bool) -> R<(Name, Vec<crate::info::AltInfo>)> {
        let Some(mi) = self.m.info().matchers.get(&m).map(|m| m.to_owned()) else {
            return err(format!("`{}` is not a matcher function", self.m.st_ref().names.display(m)));
        };
        let base = self.mk_private_name(m);
        let splitter = self.m.st().names.str(base, if prop { "splitter" } else { "psplitter" });
        let old = self.m.transparency();
        self.m.set_transparency(Transparency::Default);
        let mut out_alt_infos = None;
        let r = self.realize_const(m, splitter, |me| {
            let eta = me.m.enter_eta_struct(false);
            let r = me.match_splitter_realize(m, &mi, splitter, prop);
            me.m.exit_eta_struct(eta);
            out_alt_infos = Some(r?);
            Ok(())
        });
        let alt_infos = match (r, out_alt_infos) {
            (Ok(()), Some(infos)) => Ok(infos),
            (Ok(()), None) => {
                let suppressed = std::mem::take(&mut self.suppress_tactic_hygiene);
                let real_exp = self.realization_exporting(m, splitter);
                let exporting = self.replace_exporting(real_exp);
                let view = (!real_exp).then(|| self.m.enter_view(false)).flatten();
                let info_enabled = std::mem::replace(&mut self.info.enabled, false);
                let hb = self.m.enter_realization_heartbeats();
                let eta = self.m.enter_eta_struct(false);
                let r = self.as_realization_of(m, |me| {
                    me.in_realization_scope(|me| {
                        let Some(c) = me.m.find(m).cloned() else { return err("unknown matcher") };
                        let np = me.m.n("namedPattern");
                        if !mi.overlaps.is_empty() || me.mentions_any(c.ty, &[np]) {
                            let (_, alt_infos) = me.match_eqns_types_and_infos(m, &mi)?;
                            Ok(alt_infos)
                        } else {
                            Ok(mi.alt_infos.clone())
                        }
                    })
                });
                self.m.exit_eta_struct(eta);
                self.m.leave_realization_heartbeats(hb);
                self.info.enabled = info_enabled;
                self.m.leave_view(view);
                self.set_exporting(exporting);
                self.suppress_tactic_hygiene = suppressed;
                r
            }
            (Err(e), _) => Err(e),
        };
        self.m.set_transparency(old);
        Ok((splitter, alt_infos?))
    }

    /// Lean 4.39 `Match.getSplitter`: the splitter theorem (`splitter`, eliminating into `Prop`)
    /// or definition (`psplitter`, eliminating into `Sort u`) of matcher `m` at levels `us`.
    pub fn match_splitter(&mut self, m: Name, us: &[crate::level::Level]) -> R<Splitter> {
        let Some(mi) = self.m.info().matchers.get(&m).map(|m| m.to_owned()) else {
            return err(format!("`{}` is not a matcher function", self.m.st_ref().names.display(m)));
        };
        let (prop, levels, uelim_pos) = match mi.uelim_pos {
            None => (true, us.to_vec(), None),
            Some(pos) => {
                let pos = pos as usize;
                let u = self.m.instantiate_level(us[pos]);
                let u = self.m.normalize_level(u);
                if self.m.st_ref().lv.is_zero(u) {
                    let mut ls = us.to_vec();
                    ls.remove(pos);
                    (true, ls, None)
                } else {
                    (false, us.to_vec(), Some(pos))
                }
            }
        };
        let (name, alt_infos) = self.match_splitter_for(m, prop)?;
        Ok(Splitter { name, levels, uelim_pos, alt_infos })
    }

    fn match_splitter_realize(&mut self, m: Name, mi: &MatcherInfo, splitter: Name, prop: bool) -> R<Vec<crate::info::AltInfo>> {
        let Some(c) = self.m.find(m).cloned() else { return err("unknown matcher") };
        let np = self.m.n("namedPattern");
        if !mi.overlaps.is_empty() || self.mentions_any(c.ty, &[np]) {
            if self.m.find(splitter).is_some() {
                let (_, alt_infos) = self.match_eqns_types_and_infos(m, mi)?;
                return Ok(alt_infos);
            }
            return self.mk_splitter(m, splitter, prop);
        }
        if self.m.find(splitter).is_some() {
            return Ok(mi.alt_infos.clone());
        }
        let mut us: Vec<crate::level::Level> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        if prop {
            let mut lparams = c.lparams.clone();
            if let Some(pos) = mi.uelim_pos {
                let pos = pos as usize;
                lparams.remove(pos);
                us[pos] = crate::level::LevelStore::ZERO;
            }
            let ty = self.m.st().instantiate_lparams(c.ty, &c.lparams, &us);
            let value = self.cnst(m, &us);
            self.add_realized_const(m, Const { name: splitter, lparams, ty, kind: Kind::Thm { value: crate::env::LazyExpr::Ready(value), all: Block::Alone }, unsafe_: false })?;
            self.fork_on_add(super::super::decl::AuxKind::Thm, false);
        } else {
            let value = self.cnst(m, &us);
            self.add_realized_const(m, Const { name: splitter, lparams: c.lparams.clone(), ty: c.ty, kind: Kind::Def { value, hints: crate::env::Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: false })?;
            self.fork_on_add(super::super::decl::AuxKind::Def(crate::env::Hints::Abbrev), false);
            self.set_inline(splitter, 0);
            self.queue_realization_compile(vec![splitter], CompileErrors::Ignore, m);
        }
        Ok(mi.alt_infos.clone())
    }

    fn match_eqns_types_and_infos(&mut self, m: Name, mi: &MatcherInfo) -> R<(Vec<Expr>, Vec<crate::info::AltInfo>)> {
        let mut types = Vec::new();
        let alt_infos = self.for_match_eqns(m, mi, &mut |_, _, t, _| {
            types.push(t);
            Ok(())
        })?;
        Ok((types, alt_infos))
    }

    /// Call `each` with the statement of the equation of every alternative of `m` and the alternative's part of the splitter's info, which are
    /// returned. As in Lean, an equation is proved before the next one is stated: both take macro scopes, which name its binders.
    fn for_match_eqns(&mut self, m: Name, mi: &MatcherInfo, each: &mut dyn FnMut(&mut Self, usize, Expr, &crate::info::AltInfo) -> R<()>) -> R<Vec<crate::info::AltInfo>> {
        let n_alts = mi.alt_num_params.len();
        let Some(c) = self.m.find(m).cloned() else { return err("unknown matcher") };
        let num_discr_eqs = mi.discr_hnames.iter().filter(|h| h.is_some()).count();
        let us: Vec<crate::level::Level> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.m.forall_telescope_reducing(c.ty)?;
            let np = mi.num_params as usize;
            let nd = mi.num_discrs as usize;
            let params = xs[..np].to_vec();
            let motive = xs[np];
            let discrs = xs[np + 1..np + 1 + nd].to_vec();
            let alts = xs[xs.len() - n_alts..].to_vec();
            let mut not_alts: Vec<Expr> = Vec::new();
            let mut alt_infos = Vec::new();
            for i in 0..n_alts {
                let ai = &mi.alt_infos[i];
                let alt_ty = self.m.fdecl(self.m.fvar_id(alts[i])).ty;
                let overlapping = crate::info::overlapping(&mi.overlaps, i);
                let saved2 = self.m.lctx();
                let r = (|| {
                    let (ys, _eqs, rhs_args, alt_result) = self.forall_alt_telescope(alt_ty, ai.num_fields as usize, ai.has_unit_thunk, num_discr_eqs)?;
                    let (_, patterns) = self.m.st_ref().app_args(alt_result);
                    let patterns = patterns.to_vec();
                    // The hypotheses that the overlapping earlier alternatives do not match.
                    let mut hs = Vec::new();
                    for j in overlapping {
                        let h = self.instantiate_forall(not_alts[j], &patterns)?;
                        if let Some(h) = self.simp_h(h, patterns.len())? {
                            hs.push(h);
                        }
                    }
                    // `notAlt`: the discriminants do not match this alternative's patterns.
                    let fls = self.m.n("False");
                    let mut not_alt = self.cnst(fls, &[]);
                    for (&d, &p) in discrs.iter().zip(&patterns).rev() {
                        let e = self.mk_eq_heq(d, p)?;
                        not_alt = self.mk_arrow(e, not_alt)?;
                    }
                    let mut bs = discrs.clone();
                    bs.extend(ys.iter().copied());
                    let not_alt = self.m.mk_forall(&bs, not_alt)?;
                    // `withNewAlts`: with discriminant equations, the alternatives' types at the patterns.
                    let alts2: Vec<Expr> = if num_discr_eqs == 0 {
                        alts.clone()
                    } else {
                        let mut v = Vec::new();
                        for &a in &alts {
                            let d = self.m.fdecl(self.m.fvar_id(a)).clone();
                            let mut t = d.ty;
                            for (&x, &p) in discrs.iter().zip(&patterns) {
                                let xi = self.m.fvar_id(x);
                                t = self.replace_fvar(t, xi, p);
                            }
                            v.push(self.m.push_local(d.name, t, None, d.bi, false));
                        }
                        v
                    };
                    let f = self.cnst(m, &us);
                    let mut lhs_args = params.clone();
                    lhs_args.push(motive);
                    lhs_args.extend(patterns.iter().copied());
                    lhs_args.extend(alts2.iter().copied());
                    let lhs = self.m.st().apps(f, &lhs_args);
                    let rhs = self.m.st().apps(alts2[i], &rhs_args);
                    let mut t = self.mk_eq(lhs, rhs)?;
                    for &h in hs.iter().rev() {
                        t = self.mk_arrow(h, t)?;
                    }
                    let mut bs = params.clone();
                    bs.push(motive);
                    bs.extend(ys.iter().copied());
                    bs.extend(alts2.iter().copied());
                    let t = self.m.mk_forall(&bs, t)?;
                    let has_unit_thunk = ys.is_empty() && hs.is_empty() && num_discr_eqs == 0;
                    let info = crate::info::AltInfo { num_fields: ys.len() as u32, num_overlaps: hs.len() as u32, has_unit_thunk };
                    let t = self.unfold_named_pattern(t);
                    each(self, i, t, &info)?;
                    Ok::<_, crate::meta::Ex>((not_alt, info))
                })();
                self.m.set_lctx(saved2);
                let (na, info) = r?;
                not_alts.push(na);
                alt_infos.push(info);
            }
            Ok::<_, crate::meta::Ex>(alt_infos)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean 4.37 `genMatchCongrEqnImpl`: realize the congruence equation `m.congr_eq_{alt_idx+1}` for a single
    /// alternative `alt_idx`.
    pub fn match_congr_eqn(&mut self, m: Name, alt_idx: usize) -> R<Name> {
        let Some(mi) = self.m.info().matchers.get(&m).map(|m| m.to_owned()) else {
            return err(format!("`{}` is not a matcher function", self.m.st_ref().names.display(m)));
        };
        if alt_idx >= mi.alt_num_params.len() {
            return err(format!("`{}` does not have alternative {}", self.m.st_ref().names.display(m), alt_idx + 1));
        }
        let thm_name = self.m.st().names.str(m, &format!("congr_eq_{}", alt_idx + 1));
        if self.m.find(thm_name).is_some() {
            if !self.contains_on_branch(thm_name) {
                self.replay_found_realization(thm_name);
            }
            return Ok(thm_name);
        }
        self.realize_const(m, thm_name, |me| {
            let eta = me.m.enter_eta_struct(false);
            let r = me.match_congr_eqn_realize(m, mi, alt_idx, thm_name);
            me.m.exit_eta_struct(eta);
            r
        })?;
        Ok(thm_name)
    }

    /// Lean 4.37 `genMatchCongrEqnsImpl`: realize all congruence equations `m.congr_eq_1 .. m.congr_eq_n`.
    pub fn match_congr_eqns(&mut self, m: Name) -> R<Vec<Name>> {
        let Some(mi) = self.m.info().matchers.get(&m).map(|m| m.to_owned()) else {
            return err(format!("`{}` is not a matcher function", self.m.st_ref().names.display(m)));
        };
        let n_alts = mi.alt_num_params.len();
        let mut names = Vec::with_capacity(n_alts);
        for i in 0..n_alts {
            names.push(self.match_congr_eqn(m, i)?);
        }
        Ok(names)
    }

    /// `realizeMatchCongrEqn`: the congruence equation `thm_name` for alternative `alt_idx` of matcher `m`.
    fn match_congr_eqn_realize(&mut self, m: Name, mi: MatcherInfo, alt_idx: usize, thm_name: Name) -> R<()> {
        let n_alts = mi.alt_num_params.len();
        let Some(c) = self.m.find(m).cloned() else { return err("unknown matcher") };
        let num_discr_eqs = mi.discr_hnames.iter().filter(|h| h.is_some()).count();
        let us: Vec<crate::level::Level> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.m.forall_telescope_reducing(c.ty)?;
            let np = mi.num_params as usize;
            let nd = mi.num_discrs as usize;
            let params = xs[..np].to_vec();
            let motive = xs[np];
            let discrs = xs[np + 1..np + 1 + nd].to_vec();
            let alts = xs[xs.len() - n_alts..].to_vec();
            let mk_not_alt = |me: &mut Self, j: usize| -> R<Expr> {
                let aj = &mi.alt_infos[j];
                let aj_ty = me.m.fdecl(me.m.fvar_id(alts[j])).ty;
                let saved_j = me.m.lctx();
                let res = (|| {
                    let (ys, _, _, alt_result) = me.forall_alt_telescope(aj_ty, aj.num_fields as usize, aj.has_unit_thunk, 0)?;
                    let saved3 = me.m.lctx();
                    let (_, res_body) = me.m.forall_telescope(alt_result);
                    let patterns = me.m.st_ref().app_args(res_body).1.to_vec();
                    me.m.set_lctx(saved3);
                    let fls = me.m.n("False");
                    let mut not_alt = me.cnst(fls, &[]);
                    for (&d, &p) in discrs.iter().zip(&patterns).rev() {
                        let e = me.mk_eq_heq(d, p)?;
                        not_alt = me.mk_arrow(e, not_alt)?;
                    }
                    let mut bs = discrs.clone();
                    bs.extend(ys.iter().copied());
                    me.m.mk_forall(&bs, not_alt)
                })();
                me.m.set_lctx(saved_j);
                res
            };
            let ai = &mi.alt_infos[alt_idx];
            let alt_ty = self.m.fdecl(self.m.fvar_id(alts[alt_idx])).ty;
            let overlapping = crate::info::overlapping(&mi.overlaps, alt_idx);
            let saved2 = self.m.lctx();
            let r = (|| {
                // `forallAltVarsTelescope`: the pattern variables, the discriminant equations left in the type.
                let (ys, _, args, alt_result) = self.forall_alt_telescope(alt_ty, ai.num_fields as usize, ai.has_unit_thunk, 0)?;
                let saved3 = self.m.lctx();
                let (_, res_body) = self.m.forall_telescope(alt_result);
                let patterns = self.m.st_ref().app_args(res_body).1.to_vec();
                self.m.set_lctx(saved3);
                if patterns.len() != nd {
                    return err("unexpected alternative type");
                }
                let mut heqs = Vec::new();
                for (k, (&d, &p)) in discrs.iter().zip(&patterns).enumerate() {
                    let t = self.mk_eq_heq(d, p)?;
                    let n = self.m.st().names.of(&format!("heq_{}", k + 1));
                    heqs.push(self.m.push_local(n, t, None, BI::Default, false));
                }
                let rhs = self.m.st().apps(alts[alt_idx], &args);
                let rhs = self.mk_app_discr_eqs(rhs, &heqs, num_discr_eqs)?;
                let mut hs = Vec::new();
                for j in overlapping {
                    let not_alt = mk_not_alt(self, j)?;
                    let h = self.instantiate_forall(not_alt, &patterns)?;
                    if let Some(h) = self.simp_h(h, patterns.len())? {
                        hs.push(h);
                    }
                }
                let f = self.cnst(m, &us);
                let mut lhs_args = params.clone();
                lhs_args.push(motive);
                lhs_args.extend(discrs.iter().copied());
                lhs_args.extend(alts.iter().copied());
                let lhs = self.m.st().apps(f, &lhs_args);
                let (lt, rt) = (self.m.infer(lhs)?, self.m.infer(rhs)?);
                let u = self.m.get_level(lt)?;
                let mut t = self.mk_const_app("HEq", &[u], &[lt, lhs, rt, rhs]);
                for &h in hs.iter().rev() {
                    t = self.mk_arrow(h, t)?;
                }
                let mut bs = params.clone();
                bs.push(motive);
                bs.extend(discrs.iter().copied());
                bs.extend(alts.iter().copied());
                bs.extend(ys.iter().copied());
                let heq_pos = bs.len();
                bs.extend(heqs.iter().copied());
                let t = self.m.mk_forall(&bs, t)?;
                Ok::<_, crate::meta::Ex>((self.unfold_named_pattern(t), heq_pos))
            })();
            self.m.set_lctx(saved2);
            r
        })();
        self.m.set_lctx(saved);
        let (ty, heq_pos) = r?;
        if self.in_file {
            let priv_name = self.mk_private_name(thm_name);
            let value = self.with_aux_name_base(priv_name, |me| me.prove_cond_eq_thm(m, ty, heq_pos, mi.num_discrs as usize))?;
            self.add_realized_const(m, Const { name: thm_name, lparams: c.lparams.clone(), ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false })?;
            self.fork_on_add(super::super::decl::AuxKind::Thm, false);
        } else {
            self.add_realized(Const { name: thm_name, lparams: c.lparams.clone(), ty, kind: Kind::Axiom, unsafe_: false });
        }
        Ok(())
    }

    /// Lean's `Match.mkAppDiscrEqs`: `alt` applied to its `h : discr = pattern` parameters, each the equation of
    /// `heqs` of its type.
    fn mk_app_discr_eqs(&mut self, alt: Expr, heqs: &[Expr], num_discr_eqs: usize) -> R<Expr> {
        let mut e = alt;
        let mut ty = self.m.infer(alt)?;
        for _ in 0..num_discr_eqs {
            let E::Pi(_, _, d, b) = self.m.st_ref().get(ty) else { return err("expecting more discriminant equations") };
            let mut found = None;
            for &h in heqs {
                let ht = self.m.fdecl(self.m.fvar_id(h)).ty;
                if self.m.is_def_eq(ht, d)? {
                    found = Some(h);
                    break;
                }
            }
            let Some(h) = found else { return err("could not find a discriminant equation") };
            e = self.m.st().app(e, h);
            ty = self.m.st().instantiate1(b, h);
        }
        Ok(e)
    }

    /// Lean's `constructorApp'?`: the constructor and arguments of `e`, a `Nat` offset `x + k` as
    /// `Nat.succ (x + (k-1))`, a numeral `n` as `Nat.succ (n-1)` (`litToCtor`), otherwise after `whnf`, where an error
    /// means none.
    pub(in crate::elab) fn ctor_args(&mut self, e: Expr) -> R<Option<(Name, Vec<Expr>)>> {
        if let Some((base, k)) = self.m.is_nat_offset(e)? && k != BigUint::ZERO {
            let k = k - 1u32;
            let arg = if k == BigUint::ZERO { base } else { let kk = self.mk_nat_lit_of(k); self.m.mk_nat_add(base, kk) };
            return Ok(Some((self.m.k().nat_succ, vec![arg])));
        }
        if let Some(r) = self.constructor_app(e)? {
            return Ok(Some(r));
        }
        crate::meta::none_on_error(self.m.whnf(e).and_then(|w| self.constructor_app(w)))
    }

    /// Lean's `constructorApp?`: `e`, after `litToCtor`, an application of a constructor to all its parameters and
    /// fields.
    pub(in crate::elab) fn constructor_app(&mut self, e: Expr) -> R<Option<(Name, Vec<Expr>)>> {
        let e = self.lit_to_ctor(e)?;
        let (f, args) = self.m.st_ref().app_args(e);
        let c = crate::or_none!(self.m.st_ref().const_name(f));
        let Some(Const { kind: Kind::Ctor { nparams, nfields, .. }, .. }) = self.m.find(c) else { return Ok(None) };
        Ok(((*nparams + *nfields) as usize == args.len()).then(|| (c, args.to_vec())))
    }

    /// Lean's `litToCtor`: a natural number, integer or `Fin` literal (its type reduced, `getOfNatValue?`) as the
    /// constructor application it stands for; anything else as it is.
    fn lit_to_ctor(&mut self, e: Expr) -> R<Expr> {
        let e = self.m.instantiate_mvars(e);
        if let Some(n) = self.nat_value(e)? {
            return Ok(if n == BigUint::ZERO {
                self.mk_const_app("Nat.zero", &[], &[])
            } else {
                let p = self.mk_nat_lit_of(n - 1u32);
                self.mk_const_app("Nat.succ", &[], &[p])
            });
        }
        if let Some(i) = self.int_value(e)? {
            let (sign, n) = i.into_parts();
            return Ok(if sign == Sign::Minus {
                let p = self.mk_nat_lit_of(n - 1u32);
                self.mk_const_app("Int.negSucc", &[], &[p])
            } else {
                let p = self.mk_nat_lit_of(n);
                self.mk_const_app("Int.ofNat", &[], &[p])
            });
        }
        if let Some((n, v)) = self.fin_value(e)? {
            let (i, n) = (self.mk_nat_lit_of(v), self.mk_nat_lit_of(n));
            let nat = self.mk_const_app("Nat", &[], &[]);
            let lt_inst = self.mk_const_app("instLTNat", &[], &[]);
            let p = self.mk_const_app("LT.lt", &[crate::level::Level(0)], &[nat, lt_inst, i, n]);
            let dec = self.mk_const_app("Nat.decLt", &[], &[i, n]);
            let bool_ = self.mk_const_app("Bool", &[], &[]);
            let tt = self.mk_const_app("Bool.true", &[], &[]);
            let one = self.m.st().lv.succ(crate::level::LevelStore::ZERO);
            let refl = self.mk_const_app("Eq.refl", &[one], &[bool_, tt]);
            let h = self.mk_const_app("of_decide_eq_true", &[], &[p, dec, refl]);
            return Ok(self.mk_const_app("Fin.mk", &[], &[n, i, h]));
        }
        Ok(e)
    }
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Store};
    use crate::meta::Meta;

    /// `simp_h` preserves input equation binder names (adding one `introN` scope) and names
    /// equalities introduced by constructor injection `<field>_eq` + one scope.
    #[test]
    fn simp_h_preserves_not_alt_binder_scopes() {
        let mut e = Elab::new(Meta::new(Store::empty(), Env::new(vec![]), Default::default()));
        let prop = e.m.st.prop();
        let one = e.m.st.lv.succ(crate::level::LevelStore::ZERO);
        let type1 = e.m.st.sort(one);
        for (decl, ty) in [("Nat", type1), ("False", prop)] {
            let name = e.m.n(decl);
            e.m.env.push(Const { name, ty, lparams: Vec::new(), unsafe_: false, kind: Kind::Axiom });
        }
        let nat = e.m.st.cnst(e.m.k.nat, &[]);
        let zero_n = e.m.n("Nat.zero");
        e.m.env.push(Const {
            name: zero_n, ty: nat, lparams: Vec::new(), unsafe_: false,
            kind: Kind::Ctor { induct: e.m.k.nat, cidx: 0, nparams: 0, nfields: 0 },
        });
        // `Eq : ∀ {α : Sort u}, α → α → Prop`
        let u = e.m.n("u");
        let u_lv = e.m.st.lv.param(u);
        let sort_u = e.m.st.sort(u_lv);
        let a_n = e.m.n("α");
        let x_n = e.m.n("x");
        let b0 = e.m.st.bvar(0);
        let b1 = e.m.st.bvar(1);
        let eq_ty = e.m.st.pi(x_n, BI::Default, b1, prop);
        let eq_ty = e.m.st.pi(x_n, BI::Default, b0, eq_ty);
        let eq_ty = e.m.st.pi(a_n, BI::Implicit, sort_u, eq_ty);
        let eq_name = e.m.n("Eq");
        e.m.env.push(Const { name: eq_name, ty: eq_ty, lparams: vec![u], unsafe_: false, kind: Kind::Axiom });

        // `Option : Type u → Type u`, `Option.some : ∀ {α : Type u} (val : α), Option α`
        let opt_n = e.m.n("Option");
        let opt_some_n = e.m.n("Option.some");
        let val_n = e.m.n("val");
        let opt_u = e.m.st.lv.succ(u_lv);
        let type_u = e.m.st.sort(opt_u);
        let opt_ty = e.m.st.pi(a_n, BI::Default, type_u, type_u);
        e.m.env.push(Const {
            name: opt_n, ty: opt_ty, lparams: vec![u], unsafe_: false,
            kind: Kind::Induct { nparams: 1, nindices: 0, all: vec![opt_n], ctors: vec![opt_some_n], is_rec: false, flags: Default::default(), nnested: 0 },
        });
        let opt_c = e.m.st.cnst(opt_n, &[u_lv]);
        let opt_a = e.m.st.app(opt_c, b1);
        let some_ty = e.m.st.pi(val_n, BI::Default, b0, opt_a);
        let some_ty = e.m.st.pi(a_n, BI::Implicit, type_u, some_ty);
        e.m.env.push(Const {
            name: opt_some_n, ty: some_ty, lparams: vec![u], unsafe_: false,
            kind: Kind::Ctor { induct: opt_n, cidx: 0, nparams: 1, nfields: 1 },
        });

        let fls_n = e.m.n("False");
        let fls = e.cnst(fls_n, &[]);
        let dn = e.m.n("d");
        let discr = e.m.push_local(dn, nat, None, BI::Default, false);
        let fn1 = e.m.n("f");
        let f_ty = e.m.st.pi(x_n, BI::Default, nat, nat);
        e.m.env.push(Const { name: fn1, ty: f_ty, lparams: Vec::new(), unsafe_: false, kind: Kind::Axiom });
        let f_expr = e.m.st.cnst(fn1, &[]);

        // 1. Two `notAlt` hypotheses whose surviving equation binders retain their original hygienic names.
        let mut not_alts = Vec::new();
        let mut orig_eq_binders = Vec::new();
        for tag in ["a", "b"] {
            let saved = e.m.lctx();
            let vn = e.m.n(tag);
            let v = e.m.push_local(vn, nat, None, BI::Default, false);
            let fv = e.m.st.app(f_expr, v);
            let eq = e.mk_eq(discr, fv).unwrap();
            let na = e.mk_arrow(eq, fls).unwrap();
            let E::Pi(eq_bn, _, _, _) = e.m.st.get(na) else { panic!("arrow binder") };
            orig_eq_binders.push(eq_bn);
            let na = e.m.mk_forall(&[v], na).unwrap();
            e.m.set_lctx(saved);
            not_alts.push(na);
        }

        let mut out_eq_binders = Vec::new();
        for &na in &not_alts {
            let h = e.simp_h(na, 1).unwrap().expect("non-trivial hypothesis");
            let E::Pi(_, _, _, body) = e.m.st.get(h) else { panic!("var binder") };
            let E::Pi(eq_bn, _, _, _) = e.m.st.get(body) else { panic!("eq binder") };
            out_eq_binders.push(eq_bn);
        }

        for (orig, out) in orig_eq_binders.iter().zip(&out_eq_binders) {
            let orig_s = e.m.st.names.display(*orig);
            let out_s = e.m.st.names.display(*out);
            assert!(out_s.starts_with(&format!("{orig_s}.")), "expected {out_s} to extend {orig_s}");
        }

        // 2. Injection: `Option.some (f n) = Option.some 0 → False` simplifies to `f n = 0 → False`
        // with binder `val_eq._@._hyg.<scope>` (matching `mkNoConfusionCtorArg` + `injectionIntro`).
        let saved = e.m.lctx();
        let nn = e.m.n("n");
        let n_var = e.m.push_local(nn, nat, None, BI::Default, false);
        let some_const = e.m.st.cnst(opt_some_n, &[crate::level::LevelStore::ZERO]);
        let fn_app = e.m.st.app(f_expr, n_var);
        let zero_expr = e.m.st.cnst(zero_n, &[]);
        let lhs = e.m.st.apps(some_const, &[nat, fn_app]);
        let rhs = e.m.st.apps(some_const, &[nat, zero_expr]);
        let inj_eq = e.mk_eq(lhs, rhs).unwrap();
        let inj_na = e.mk_arrow(inj_eq, fls).unwrap();
        let inj_na = e.m.mk_forall(&[n_var], inj_na).unwrap();
        e.m.set_lctx(saved);

        let inj_out = e.simp_h(inj_na, 1).unwrap().expect("non-trivial injected hypothesis");
        let E::Pi(_, _, _, inj_body) = e.m.st.get(inj_out) else { panic!("injected var binder") };
        let E::Pi(inj_bn, _, _, _) = e.m.st.get(inj_body) else { panic!("injected eq binder") };
        let inj_bn_s = e.m.st.names.display(inj_bn);
        assert!(inj_bn_s.starts_with("val_eq._@."), "expected val_eq hygienic binder, got {inj_bn_s}");
    }
}
