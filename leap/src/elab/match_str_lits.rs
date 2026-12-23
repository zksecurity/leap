//! Lean 4.38 `Meta/Match/MatchEqs`: the proofs of match equations about `String` and `ByteArray` literal patterns
//! (`mkStrLitNeProof`, `rwStringLitDite?`, `getStrLitChain?`, `getStrLitChainThm`, `proveUsingStrLitChain?`) and
//! `contradictionForEqns`.
use super::Elab;
use crate::core::Core;
use crate::env::{Block, Const, Kind};
use crate::expr::{BI, E, Expr, ProjIndex};
use crate::level::Level;
use crate::meta::R;
use crate::name::Name;
use rustc_hash::FxHashMap;

/// `minStrLits`: the number of different literals from which `strLitChain` is generated.
const MIN_STR_LITS: usize = 32;

/// A `String` or `ByteArray` literal (`getStrLit?`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum StrOrByteLit {
    Str(String),
    ByteArray(Vec<u8>),
}

/// A matcher whose definition starts with a chain of tests on `String` or `ByteArray` literals (`StrLitChain`).
struct StrLitChain {
    /// The number of arguments of the matcher.
    arity: usize,
    /// The position of the discriminant in the arguments of the matcher.
    discr_pos: usize,
    /// The literals tested by the chain.
    lits: Vec<StrOrByteLit>,
    /// `alt_pos[i]`: the position, in the arguments of the matcher, of the alternative for `lits[i]`.
    alt_pos: Vec<usize>,
    /// The term after the last test, under `arity` binders.
    rest: Expr,
}

impl<C: Core> Elab<C> {
    /// Lean 4.38's `getStrLit?`: a `String` or `ByteArray` literal.
    fn get_str_or_byte_lit(&self, e: Expr) -> Option<StrOrByteLit> {
        let st = self.m.st_ref();
        match st.get(e) {
            E::Str(i) => Some(StrOrByteLit::Str(st.ex.strs[i as usize].to_string())),
            E::ByteArray(i) => Some(StrOrByteLit::ByteArray(st.ex.byte_arrays[i as usize].to_vec())),
            _ => None,
        }
    }

    fn mk_str_or_byte_lit(&mut self, lit: &StrOrByteLit) -> Expr {
        match lit {
            StrOrByteLit::Str(s) => self.mk_str_lit(s),
            StrOrByteLit::ByteArray(b) => {
                let i = self.m.st().ex.byte_arrays.intern(b.clone().into_boxed_slice());
                self.m.st().mk(E::ByteArray(i))
            }
        }
    }

    /// The value of definition `n`.
    fn definition_value(&self, n: Name) -> Option<Expr> {
        match &self.m.find(n)?.kind {
            Kind::Def { value, .. } => Some(*value),
            _ => None,
        }
    }

    /// `realizeConst for_const name build`, as the matcher's equations realize theirs: an existing realization is
    /// replayed on this branch.
    fn realize_matcher_aux(&mut self, for_const: Name, name: Name, build: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        if self.m.find(name).is_some() {
            if !self.contains_on_branch(name) {
                self.replay_found_realization(name);
            }
            return Ok(());
        }
        self.realize_const(for_const, name, build)?;
        Ok(())
    }

    /// `addDecl` of the theorem `name : ty := value` in a matcher's realization (an axiom outside a file build).
    fn add_matcher_aux_thm(&mut self, for_const: Name, name: Name, lparams: Vec<Name>, ty: Expr, value: Expr) -> R<()> {
        if self.in_file {
            self.add_realized_const(for_const, Const { name, lparams, ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false })?;
            self.fork_on_add(super::decl::AuxKind::Thm, false);
        } else {
            self.add_realized(Const { name, lparams, ty, kind: Kind::Axiom, unsafe_: false });
        }
        Ok(())
    }

    fn mk_and_expr(&mut self, a: Expr, b: Expr) -> Expr {
        self.mk_const_app("And", &[], &[a, b])
    }

    fn str_lit_and_proj(&mut self, i: u32, e: Expr) -> Expr {
        let and = self.m.n("And");
        self.m.st().mk(E::Proj(and, ProjIndex::Small(i), e))
    }

    /// Lean 4.38's `mkStrLitNeProof a b l₁ l₂`: a proof of `¬ a = b` for distinct `String` or `ByteArray` literals.
    pub(super) fn mk_str_lit_ne_proof(&mut self, a: Expr, b: Expr, l1: &StrOrByteLit, l2: &StrOrByteLit) -> R<Expr> {
        let p = match (l1, l2) {
            (StrOrByteLit::Str(s1), StrOrByteLit::Str(s2)) => self.mk_string_lit_ne_proof(s1, s2),
            (StrOrByteLit::ByteArray(b1), StrOrByteLit::ByteArray(b2)) => self.mk_byte_array_lit_ne_proof(b1, b2),
            _ => return crate::meta::err("unexpected literals in mkStrLitNeProof"),
        };
        let eq = self.mk_eq(a, b)?;
        let not = self.mk_const_app("Not", &[], &[eq]);
        // `mkExpectedPropHint`.
        Ok(self.mk_const_app("id", &[Level(0)], &[not, p]))
    }

    /// `rwStringLitDite? mvarId`: the goal `dite (a = b) t e = rhs` for `String` or `ByteArray` literals `a` and `b`
    /// rewritten to its selected branch, `t h = rhs` by `dite_eq_left` or `e h = rhs` by `dite_eq_of_not`.
    pub(super) fn rw_string_lit_dite(&mut self, g: u32) -> R<Option<u32>> {
        let saved = self.m.lctx();
        self.m.set_lctx(self.m.mdecl(g).lctx);
        let r = self.rw_string_lit_dite_in_context(g);
        self.m.set_lctx(saved);
        r
    }

    fn rw_string_lit_dite_in_context(&mut self, g: u32) -> R<Option<u32>> {
        // `(← mvarId.getType).eq?`, then `let_expr dite@dite α c h t e := lhs` on the cleaned `lhs`.
        let target = self.m.mdecl(g).ty;
        let Some((lhs, rhs)) = self.syntactic_eq(target) else { return Ok(None) };
        let dite = self.m.k().dite;
        let Some(args) = self.let_expr_app(lhs, dite, 5) else { return Ok(None) };
        let f = self.let_expr_head(lhs);
        let E::Const(_, us) = self.m.st_ref().get(f) else { return Ok(None) };
        let (alpha, c, inst, t, e) = (args[0], args[1], args[2], args[3], args[4]);
        let eq = self.m.k().eq;
        let Some(ca) = self.let_expr_app(c, eq, 3) else { return Ok(None) };
        let (a, b) = (ca[1], ca[2]);
        let (Some(s1), Some(s2)) = (self.get_str_or_byte_lit(a), self.get_str_or_byte_lit(b)) else { return Ok(None) };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        if s1 == s2 {
            let hc = self.mk_eq_refl(a)?;
            let proof = self.mk_const_app("dite_eq_left", &us, &[c, inst, hc, alpha, t, e]);
            let branch = self.m.st().beta(t, &[hc]);
            let ty = self.mk_eq(branch, rhs)?;
            let new = self.new_goal_of(g, ty);
            let v = self.mk_eq_trans(proof, new)?;
            self.m.assign(g, v);
            Ok(Some(self.mvar_id(new)))
        } else {
            let hc = self.mk_str_lit_ne_proof(a, b, &s1, &s2)?;
            let branch = self.m.st().beta(e, &[hc]);
            let ty = self.mk_eq(branch, rhs)?;
            let new = self.new_goal_of(g, ty);
            // The proof of the new goal is under the binder without abstracting `hc`.
            let not_c = self.mk_const_app("Not", &[], &[c]);
            let h = self.m.n("h");
            let proof = self.m.st().lam(h, BI::Default, not_c, new);
            let v = self.mk_const_app("dite_eq_of_not", &us, &[c, inst, alpha, t, e, rhs, hc, proof]);
            self.m.assign(g, v);
            Ok(Some(self.mvar_id(new)))
        }
    }

    /// `let_expr c a₁ … aₙ := e`: the arguments of `e`, an application of constant `c` to `n` arguments once its
    /// annotations and those of each function prefix are cleaned up (`cleanupAnnotations`, `appFnCleanup`).
    fn let_expr_app(&mut self, e: Expr, c: Name, n: usize) -> Option<Vec<Expr>> {
        let mut e = self.sym_cleanup_annotations(e);
        let mut args = Vec::with_capacity(n);
        while let E::App(f, a) = self.m.st_ref().get(e) {
            args.push(a);
            e = self.sym_cleanup_annotations(f);
        }
        args.reverse();
        (args.len() == n && self.m.st_ref().is_const_of(e, c)).then_some(args)
    }

    /// The head of `e`'s application spine, its annotations and those of each function prefix cleaned up.
    fn let_expr_head(&mut self, e: Expr) -> Expr {
        let mut e = self.sym_cleanup_annotations(e);
        while let E::App(f, _) = self.m.st_ref().get(e) {
            e = self.sym_cleanup_annotations(f);
        }
        e
    }

    /// `Expr.eq?`: the sides of `@Eq α a b`, without reducing.
    fn syntactic_eq(&self, e: Expr) -> Option<(Expr, Expr)> {
        let (f, args) = self.m.st_ref().app_args(e);
        (args.len() == 3 && self.m.st_ref().is_const_of(f, self.m.k().eq)).then(|| (args[1], args[2]))
    }

    /// `contradictionForEqns`: close the goal with a hypothesis `a ≠ b` (or `a = b → False`) of definitionally equal
    /// sides, a generalized disequality, or a hypothesis of an empty inductive type. It does not search for a pair
    /// `p` and `¬ p`.
    pub(super) fn contradiction_for_eqns(&mut self, g: u32) -> R<bool> {
        let saved = self.m.lctx();
        self.m.set_lctx(self.m.mdecl(g).lctx);
        let r = self.contradiction_for_eqns_in_context(g);
        self.m.set_lctx(saved);
        r
    }

    fn contradiction_for_eqns_in_context(&mut self, g: u32) -> R<bool> {
        let target = self.goal_type(g);
        let u = self.m.get_level(target)?;
        let xs: Vec<u32> = self.m.ctx_fvars(self.m.lctx()).into_iter().filter(|&x| !self.m.fdecl(x).is_implementation_detail()).collect();
        for x in xs {
            let t = self.m.fdecl(x).ty;
            let h = self.m.st().fvar(x);
            if let Some((_, lhs, rhs)) = self.match_ne(t)? {
                let s = self.m.save();
                if self.m.is_def_eq(lhs, rhs)? {
                    let refl = self.mk_eq_refl(lhs)?;
                    let eq = self.mk_eq(lhs, lhs)?;
                    let v = self.mk_const_app("absurd", &[u], &[eq, target, refl, h]);
                    self.m.assign(g, v);
                    return Ok(true);
                }
                self.m.restore(s);
            }
            if self.is_eqn_thm_hypothesis(t)?
                && let Some(proof) = self.with_new_mctx_depth(|me| me.process_gen_diseq(h, t))?
            {
                let v = self.mk_const_app("False.elim", &[u], &[target, proof]);
                self.m.assign(g, v);
                return Ok(true);
            }
            if self.match_eq(t)?.is_none() && self.match_heq(t)?.is_none() && self.elim_empty_candidate(t)? {
                let s = self.save_elab();
                let g2 = self.exfalso_goal(g)?;
                let mut fuel = 16;
                if self.elim_empty_inductive(g2, x, &mut fuel)? {
                    return Ok(true);
                }
                self.restore_elab(&s);
                self.goal_type(g);
            }
        }
        Ok(false)
    }

    /// `getStrLitChain? matchDeclName`: the chain of at least `minStrLits` tests on `String` literals at the beginning of
    /// the definition of a matcher with one discriminant and no discriminant equations.
    fn str_lit_chain(&mut self, m: Name) -> R<Option<StrLitChain>> {
        let Some(mi) = self.m.info().matchers.get(&m).map(|m| m.to_owned()) else { return Ok(None) };
        if mi.num_discrs != 1 || mi.discr_hnames.iter().any(|h| h.is_some()) {
            return Ok(None);
        }
        let Some(value) = self.definition_value(m) else { return Ok(None) };
        // `MatcherInfo.arity`: the parameters, the motive, the discriminants and the alternatives.
        let arity = mi.num_params as usize + 1 + mi.num_discrs as usize + mi.alt_num_params.len();
        let discr_pos = mi.num_params as usize + 1;
        let mut e = value;
        for _ in 0..arity {
            let E::Lam(_, _, _, b) = self.m.st_ref().get(e) else { return Ok(None) };
            e = b;
        }
        let dite = self.m.k().dite;
        let eq = self.m.k().eq;
        let ndrec_symm = self.m.n("Eq.ndrec_symm");
        let unit = self.m.n("Unit.unit");
        let mut lits = Vec::new();
        let mut alt_pos = Vec::new();
        loop {
            let depth = arity + lits.len();
            let Some(d) = self.let_expr_app(e, dite, 5) else { break };
            let (alpha, c, inst, t, e2) = (d[0], d[1], d[2], d[3], d[4]);
            let Some(ca) = self.let_expr_app(c, eq, 3) else { break };
            let (x, v) = (ca[1], ca[2]);
            let Some(nd) = self.let_expr_app(t, ndrec_symm, 5) else { break };
            let (motive, mm) = (nd[2], nd[3]);
            let Some(lit) = self.get_str_or_byte_lit(v) else { break };
            let E::Lam(_, _, _, rest) = self.m.st_ref().get(e2) else { break };
            let E::App(alt, unit_arg) = self.m.st_ref().get(mm) else { break };
            let E::BVar(alt_idx) = self.m.st_ref().get(alt) else { break };
            let alt_idx = alt_idx as usize;
            let discr_bvar = depth.checked_sub(1 + discr_pos).map(|i| self.m.st().bvar(i as u32));
            if Some(x) != discr_bvar || self.m.st_ref().const_name(unit_arg) != Some(unit) {
                break;
            }
            if !(lits.len() <= alt_idx && alt_idx < depth) {
                break;
            }
            let n = lits.len() as u32;
            if self.has_loose_bvar_lt(alpha, n) || self.has_loose_bvar_lt(inst, n) || self.has_loose_bvar_lt(motive, n) {
                break;
            }
            lits.push(lit);
            alt_pos.push(depth - 1 - alt_idx);
            e = rest;
        }
        let n = lits.len() as u32;
        if lits.len() < MIN_STR_LITS || self.has_loose_bvar_lt(e, n) {
            return Ok(None);
        }
        let rest = self.m.st().lower_loose(e, n, n);
        Ok(Some(StrLitChain { arity, discr_pos, lits, alt_pos, rest }))
    }

    /// `hasLooseBVarLt e n`: whether `e` has a loose bound variable with index smaller than `n`.
    fn has_loose_bvar_lt(&self, e: Expr, n: u32) -> bool {
        (0..n).any(|i| self.m.st_ref().has_loose_bvar(e, i))
    }

    /// `getStrLitChainThm matchDeclName chain`: the auxiliary theorem
    /// `matchDeclName.strLitChain : ∀ params motive x alts (r : motive x), r = matchDeclName params motive x alts →
    /// (x = "a₁" → r ≍ alt₁ ()) ∧ (¬ x = "a₁" → (x = "a₂" → r ≍ alt₂ ()) ∧ (¬ x = "a₂" → ... r ≍ e))`.
    fn str_lit_chain_thm(&mut self, m: Name, chain: &StrLitChain) -> R<Name> {
        let private = self.mk_private_name(m);
        let thm = self.m.st().names.str(private, "strLitChain");
        self.realize_matcher_aux(m, thm, |me| {
            let Some(c) = me.m.find(m).cloned() else { return crate::meta::err("unknown matcher") };
            let us: Vec<Level> = c.lparams.iter().map(|&p| me.m.st().lv.param(p)).collect();
            let Some(value) = me.definition_value(m) else { return crate::meta::err("a matcher without a definition") };
            let saved = me.m.lctx();
            let r = (|| {
                let (xs, _) = me.forall_bounded(c.ty, chain.arity)?;
                let f = me.m.st().cnst(m, &us);
                let app = me.m.st().apps(f, &xs);
                let value = me.m.st().instantiate_lparams(value, &c.lparams, &us);
                let tests = me.m.st().beta(value, &xs);
                let app_ty = me.m.infer(app)?;
                let r_name = me.m.n("r");
                let r = me.m.push_local(r_name, app_ty, None, BI::Default, false);
                let (stmt, proof) = me.str_lit_chain_cases(r, tests, chain.lits.len())?;
                let mut bs = xs.clone();
                bs.push(r);
                let eq = me.mk_eq(r, app)?;
                let h = me.m.n("h");
                let body = me.m.st().pi(h, BI::Default, eq, stmt);
                let ty = me.m.mk_forall(&bs, body)?;
                let value = me.m.mk_lambda(&bs, proof)?;
                Ok::<_, crate::meta::Ex>((ty, value))
            })();
            me.m.set_lctx(saved);
            let (ty, value) = r?;
            me.add_matcher_aux_thm(m, thm, c.lparams.clone(), ty, value)
        })?;
        Ok(thm)
    }

    /// `getStrLitChainThm.mkCases r tests n`: the statement of the cases of the first `n` tests of `tests`, and a proof
    /// of `r = tests → statement`.
    fn str_lit_chain_cases(&mut self, r: Expr, tests: Expr, n: usize) -> R<(Expr, Expr)> {
        if n == 0 {
            let ty = self.m.infer(r)?;
            let tests_ty = self.m.infer(tests)?;
            let u = self.m.get_level(ty)?;
            let stmt = self.mk_const_app("HEq", &[u], &[ty, r, tests_ty, tests]);
            // `mkAppOptM heq_of_eq #[none, r, tests]`: `r = tests → r ≍ tests`.
            let proof = self.mk_const_app("heq_of_eq", &[u], &[ty, r, tests]);
            return Ok((stmt, proof));
        }
        let dite = self.m.k().dite;
        let eq = self.m.k().eq;
        let ndrec_symm = self.m.n("Eq.ndrec_symm");
        let d = self.let_expr_app(tests, dite, 5).expect("a test of the chain");
        let (c, inst, t, e) = (d[1], d[2], d[3], d[4]);
        let ca = self.let_expr_app(c, eq, 3).expect("a test of the chain");
        let (alpha, b, a) = (ca[0], ca[1], ca[2]);
        // `let_expr ndrec@Eq.ndrec_symm _ _ motive m _ := t`: the head constant of `t`'s cleaned spine.
        let nd = self.let_expr_app(t, ndrec_symm, 5).expect("a test of the chain");
        let ndrec = self.let_expr_head(t);
        let E::Const(_, ndrec_us) = self.m.st_ref().get(ndrec) else { unreachable!("`Eq.ndrec_symm` in a test of the chain") };
        let ndrec_us = self.m.st_ref().lv.list_get(ndrec_us).to_vec();
        let (motive, mm) = (nd[2], nd[3]);
        let (u1, u2) = (ndrec_us[0], ndrec_us[1]);
        let E::Lam(_, _, _, rest) = self.m.st_ref().get(e) else { unreachable!("the `else` branch of a test of the chain") };
        let (q, h) = self.str_lit_chain_cases(r, rest, n - 1)?;
        let mb = self.m.st().beta(motive, &[b]);
        let ma = self.m.st().beta(motive, &[a]);
        let heq = self.mk_const_app("HEq", &[u1], &[mb, r, ma, mm]);
        let hn = self.m.n("h");
        let not_c = self.mk_const_app("Not", &[], &[c]);
        let case_t = self.m.st().pi(hn, BI::Default, c, heq);
        let case_e = self.m.st().pi(hn, BI::Default, not_c, q);
        let stmt = self.mk_and_expr(case_t, case_e);
        let h = self.m.st().lam(hn, BI::Default, not_c, h);
        let proof = self.mk_const_app("dite_ndrec_symm_cases", &[u2, u1], &[alpha, a, b, inst, motive, mm, e, r, q, h]);
        Ok((stmt, proof))
    }

    /// `proveUsingStrLitChain? matchDeclName mvarId`: the goal `matchDeclName params motive a alts ≍ rhs` proved by a case
    /// of `matchDeclName.strLitChain`, for a literal `a` of the chain or a variable `a` with a hypothesis
    /// `a = "aᵢ" → False` for each literal of the chain.
    pub(super) fn prove_using_str_lit_chain(&mut self, m: Name, g: u32) -> R<bool> {
        let saved = self.m.lctx();
        self.m.set_lctx(self.m.mdecl(g).lctx);
        let r = self.prove_using_str_lit_chain_in_context(m, g);
        self.m.set_lctx(saved);
        r
    }

    fn prove_using_str_lit_chain_in_context(&mut self, m: Name, g: u32) -> R<bool> {
        let Some(chain) = self.str_lit_chain(m)? else { return Ok(false) };
        // `(← mvarId.getType).heq?`.
        let target = self.m.mdecl(g).ty;
        let heq = self.m.n("HEq");
        let (hf, hargs) = self.m.st_ref().app_args(target);
        if hargs.len() != 4 || !self.m.st_ref().is_const_of(hf, heq) {
            return Ok(false);
        }
        let (lhs, rhs) = (hargs[1], hargs[3]);
        let (f, args) = self.m.st_ref().app_args(lhs);
        let args = args.to_vec();
        if self.m.st_ref().const_name(f) != Some(m) || args.len() != chain.arity {
            return Ok(false);
        }
        let E::Const(_, ls) = self.m.st_ref().get(f) else { return Ok(false) };
        let ls = self.m.st_ref().lv.list_get(ls).to_vec();
        let a = args[chain.discr_pos];
        let mk_chain_thm = |me: &mut Self| -> R<Expr> {
            let thm = me.str_lit_chain_thm(m, &chain)?;
            let refl = me.mk_eq_refl(lhs)?;
            let f = me.m.st().cnst(thm, &ls);
            let mut all = args.clone();
            all.push(lhs);
            all.push(refl);
            Ok(me.m.st().apps(f, &all))
        };
        if let Some(lit) = self.get_str_or_byte_lit(a) {
            let Some(i) = chain.lits.iter().position(|l| *l == lit) else { return Ok(false) };
            let unit = self.mk_const_app("Unit.unit", &[], &[]);
            let expected = self.m.st().app(args[chain.alt_pos[i]], unit);
            if rhs != expected {
                return Ok(false);
            }
            let mut proof = mk_chain_thm(self)?;
            for j in 0..i {
                let lit2 = chain.lits[j].clone();
                let b = self.mk_str_or_byte_lit(&lit2);
                let ne = self.mk_str_lit_ne_proof(a, b, &lit, &lit2)?;
                let p1 = self.str_lit_and_proj(1, proof);
                proof = self.m.st().app(p1, ne);
            }
            let p0 = self.str_lit_and_proj(0, proof);
            let refl = self.mk_eq_refl(a)?;
            let v = self.m.st().app(p0, refl);
            self.m.assign(g, v);
            return Ok(true);
        }
        if !matches!(self.m.st_ref().get(a), E::FVar(_)) {
            return Ok(false);
        }
        let rest = self.m.st().instantiate_rev(chain.rest, &args);
        if rhs != rest {
            return Ok(false);
        }
        // The hypotheses `a = "aᵢ" → False`.
        let eq = self.m.k().eq;
        let fls = self.m.n("False");
        let mut hyps: FxHashMap<StrOrByteLit, Expr> = FxHashMap::default();
        for x in self.m.ctx_fvars(self.m.lctx()) {
            let t = self.m.fdecl(x).ty;
            let E::Pi(_, _, d, b) = self.m.st_ref().get(t) else { continue };
            let Some(da) = self.let_expr_app(d, eq, 3) else { continue };
            let Some(lit) = self.get_str_or_byte_lit(da[2]) else { continue };
            if da[1] == a && self.m.st_ref().const_name(b) == Some(fls) {
                hyps.insert(lit, self.m.st().fvar(x));
            }
        }
        let mut hs = Vec::with_capacity(chain.lits.len());
        for lit in &chain.lits {
            let Some(&h) = hyps.get(lit) else { return Ok(false) };
            hs.push(h);
        }
        let mut proof = mk_chain_thm(self)?;
        for h in hs {
            let p1 = self.str_lit_and_proj(1, proof);
            proof = self.m.st().app(p1, h);
        }
        self.m.assign(g, proof);
        Ok(true)
    }

    /// Whether Lean's `DiteTree.split?` applies to `g`, the goal `dite (x = v) (Eq.ndrec_symm v motive m x) e = rhs`
    /// for a variable `x` and a value `v` with `fun x => rhs` type correct and of type `∀ x, motive x`: then
    /// `splitDiteTree` splits it.
    pub(super) fn dite_tree_applies(&mut self, g: u32) -> R<bool> {
        let saved = self.m.lctx();
        self.m.set_lctx(self.m.mdecl(g).lctx);
        let s = self.m.save();
        let r = self.dite_tree_applies_in_context(g);
        self.m.restore(s);
        self.m.set_lctx(saved);
        r
    }

    fn dite_tree_applies_in_context(&mut self, g: u32) -> R<bool> {
        let target = self.m.mdecl(g).ty;
        let Some((lhs, rhs)) = self.syntactic_eq(target) else { return Ok(false) };
        let dite = self.m.k().dite;
        let eq = self.m.k().eq;
        let Some(d) = self.let_expr_app(lhs, dite, 5) else { return Ok(false) };
        let Some(ca) = self.let_expr_app(d[1], eq, 3) else { return Ok(false) };
        let (alpha, x, v) = (ca[0], ca[1], ca[2]);
        let E::FVar(xid) = self.m.st_ref().get(x) else { return Ok(false) };
        // `isValue`.
        if self.m.st_ref().has_fvar(v) || self.m.st_ref().ex.lbr(v) > 0 || self.m.st_ref().ex.has_any_mvar(v) {
            return Ok(false);
        }
        let ndrec_symm = self.m.n("Eq.ndrec_symm");
        let Some(nd) = self.let_expr_app(d[3], ndrec_symm, 5) else { return Ok(false) };
        let (v2, motive, x2) = (nd[1], nd[2], nd[4]);
        if !self.m.st_ref().expr_eqv(v2, v) || !self.m.st_ref().expr_eqv(x2, x) {
            return Ok(false);
        }
        let body = self.m.st().abstract_fvars(rhs, &[xid]);
        let xn = self.m.n("x");
        let r = self.m.st().lam(xn, BI::Default, alpha, body);
        if !self.m.is_type_correct(r) {
            return Ok(false);
        }
        let b0 = self.m.st().bvar(0);
        let mb = self.m.st().beta(motive, &[b0]);
        let r_ty = self.m.st().pi(xn, BI::Default, alpha, mb);
        let inferred = self.m.infer(r)?;
        self.m.is_def_eq(inferred, r_ty)
    }
}
