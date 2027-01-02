//! Native implementation of Lean's `@[grind]` E-matching pattern selection and `@[grind inj]`
//! (`Lean/Meta/Tactic/Grind/EMatchTheorem.lean`, `Injective.lean`, `Cases.lean`, `Util.lean`,
//! `Lean/Meta/Offset.lean`, `Lean/Meta/Sym/Eta.lean`, `Lean/Meta/Sym/SymM.lean`), emitting exact
//! `Record::GrindEmatch` and `Record::GrindInj` records matching stock Lean.
#![forbid(unsafe_code)]
use super::Elab;
use super::simp::{SimpCfg, SimpCtx};
use crate::core::Core;
use crate::env::Kind;
use crate::expr::{BI, E, Expr, KVal};
use crate::level::{LNode, Level, LevelStore};
use crate::meta::{Ex, R, Transparency as T, err};
use crate::name::{Name, Part};
use crate::record::{Record, Scope};
use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::{Value, json};
use smallvec::SmallVec;
use std::rc::Rc;

const DEFAULT_PRIO: u32 = 1000;

/// Mirror of `Lean.Meta.Grind.EMatchTheoremKind`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum EMatchKind {
    EqLhs(bool),
    EqRhs(bool),
    EqBoth(bool),
    EqBwd,
    Fwd,
    Bwd(bool),
    LeftRight,
    RightLeft,
    Default(bool),
    User,
}

impl EMatchKind {
    pub(super) fn generalize(self) -> bool {
        match self {
            Self::EqLhs(g) | Self::EqRhs(g) | Self::EqBoth(g) | Self::Default(g) | Self::Bwd(g) => g,
            Self::EqBwd | Self::Fwd | Self::LeftRight | Self::RightLeft | Self::User => false,
        }
    }

    pub(super) fn to_attr_core(self) -> &'static str {
        match self {
            Self::EqLhs(true) => "= gen",
            Self::EqLhs(false) => "=",
            Self::EqRhs(true) => "=_ gen",
            Self::EqRhs(false) => "=_",
            Self::EqBoth(false) => "_=_",
            Self::EqBoth(true) => "_=_ gen",
            Self::EqBwd => "←=",
            Self::Fwd => "→",
            Self::Bwd(false) => "←",
            Self::Bwd(true) => "← gen",
            Self::LeftRight => "=>",
            Self::RightLeft => "<=",
            Self::Default(false) => ".",
            Self::Default(true) => ". gen",
            Self::User => "",
        }
    }

    pub(super) fn to_attribute(self, min_indexable: bool) -> String {
        if matches!(self, Self::User) {
            "[grind]".to_string()
        } else if min_indexable {
            format!("[grind! {}]", self.to_attr_core())
        } else {
            format!("[grind {}]", self.to_attr_core())
        }
    }

    fn explain_failure(self) -> &'static str {
        match self {
            Self::EqLhs(_) => "failed to find pattern in the left-hand side of the theorem's conclusion",
            Self::EqRhs(_) => "failed to find pattern in the right-hand side of the theorem's conclusion",
            Self::EqBoth(_) => unreachable!("eqBoth is expanded before pattern selection"),
            Self::EqBwd => "failed to use theorem's conclusion as a pattern",
            Self::Fwd => "failed to find patterns in the antecedents of the theorem",
            Self::Bwd(_) => "failed to find patterns in the theorem's conclusion",
            Self::LeftRight => "failed to find patterns searching from left to right",
            Self::RightLeft => "failed to find patterns searching from right to left",
            Self::Default(_) => "failed to find patterns",
            Self::User => unreachable!(),
        }
    }
}

/// Mirror of `Lean.HeadIndex`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(super) enum HeadIndex {
    FVar(u32),
    MVar(u32),
    Const(Name),
    Proj(Name, u32),
    LitNat(BigUint),
    LitStr(Box<str>),
    LitBytes(Box<[u8]>),
    Sort,
    Lam,
    ForallE,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PatternArgKind {
    Relevant,
    InstImplicit,
    Proof,
    TypeFormer,
    OutParam,
}

impl PatternArgKind {
    fn is_support(self) -> bool {
        !matches!(self, Self::Relevant)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ParentKind {
    Regular,
    EqBwdPattern,
    GenPattern,
}

#[derive(Clone, Default)]
struct NormState {
    symbols: Vec<HeadIndex>,
    symbol_set: FxHashSet<HeadIndex>,
    bvars_found: FxHashSet<u32>,
}

struct CollectorState {
    patterns: Vec<Expr>,
    done: bool,
}

/// Symbol priorities table (`SymbolPriorities` + pending module `Record::GrindSymbolPrio`).
#[derive(Clone)]
pub(super) struct SymPrios {
    base: Rc<FxHashMap<Name, u32>>,
    local: Rc<FxHashMap<Name, u32>>,
}

impl SymPrios {
    fn get_prio(&self, n: Name) -> u32 {
        self.local
            .get(&n)
            .or_else(|| self.base.get(&n))
            .copied()
            .unwrap_or(DEFAULT_PRIO)
    }
}

pub(super) struct EmatchBuilt {
    pub(super) decl: Name,
    pub(super) proof: Name,
    pub(super) kind: EMatchKind,
    pub(super) min_indexable: bool,
    pub(super) num_params: u32,
    pub(super) patterns: Vec<Expr>,
    pub(super) symbols: Vec<HeadIndex>,
}

fn is_opaque_for_indexing(names: &crate::name::Names, decl: Name) -> bool {
    let Some(leaf) = names.last_str(decl) else { return false };
    match leaf {
        "ite" => names.prefix(decl) == Name::ANON,
        "ofNat" => {
            let p1 = names.prefix(decl);
            names.last_str(p1) == Some("OfNat") && names.prefix(p1) == Name::ANON
        }
        "nestedProof" | "eqBwdPattern" | "nestedDecidable" => {
            let p1 = names.prefix(decl);
            if names.last_str(p1) != Some("Grind") { return false; }
            let p2 = names.prefix(p1);
            names.last_str(p2) == Some("Lean") && names.prefix(p2) == Name::ANON
        }
        _ => false,
    }
}

fn is_grind_const(names: &crate::name::Names, decl: Name, leaf_expected: &str) -> bool {
    if names.last_str(decl) != Some(leaf_expected) {
        return false;
    }
    let p1 = names.prefix(decl);
    if names.last_str(p1) != Some("Grind") {
        return false;
    }
    let p2 = names.prefix(p1);
    names.last_str(p2) == Some("Lean") && names.prefix(p2) == Name::ANON
}

fn is_congr_eqn_reserved_name_suffix(s: &str) -> bool {
    let Some(rest) = s.strip_prefix("congr_eq_") else {
        return false;
    };
    !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit())
}

fn strip_private_name(names: &mut crate::name::Names, n: Name) -> Option<Name> {
    // `_private.<mod>.<idx>.<rest>` -> `<rest>`
    let mut parts: Vec<Part> = Vec::new();
    let mut cur = n;
    while cur != Name::ANON {
        parts.push(names.part(cur));
        cur = names.prefix(cur);
    }
    parts.reverse();
    if parts.first().and_then(|p| match p { Part::Str(s) => Some(names.sym_str(*s)), _ => None }) != Some("_private") {
        return None;
    }
    let num_pos = parts.iter().position(|p| matches!(p, Part::Num(_)))?;
    let mut out = Name::ANON;
    for p in &parts[num_pos + 1..] {
        out = match *p {
            Part::Str(s) => {
                let text = names.sym_str(s).to_string();
                names.str(out, &text)
            }
            Part::Num(k) => names.num(out, k),
        };
    }
    Some(out)
}

/// Per-module cached `SimpCtx` for `Grind.normalize`, reused across consecutive `@[grind]` calls
/// whenever no Lean meta call, scope change, or simp/simproc mutation intervened.
pub(super) struct GrindNormCache {
    meta_epoch: u64,
    norm_gen: u64,
    scope_depth: usize,
    active_scopes: Vec<Name>,
    ctx: SimpCtx,
}

/// Per-module cached `symbolPrioExt` snapshot, reused across consecutive `@[grind]` calls.
pub(super) struct GrindPrioCache {
    meta_epoch: u64,
    prio_gen: u64,
    scope_depth: usize,
    active_scopes: Vec<Name>,
    prios: SymPrios,
}

impl<C: Core> Elab<C> {
    /// Collect active `SymbolPriorities` (from `symbolPrioExt` + active module `Record::GrindSymbolPrio`).
    pub(super) fn grind_symbol_prios(&mut self) -> R<SymPrios> {
        let scope_depth = self.command.scopes.len();
        if let Some(cached) = &self.grind_prio_cache
            && cached.meta_epoch == self.grind_meta_epoch
            && cached.prio_gen == self.grind_prio_gen
            && cached.scope_depth == scope_depth
            && cached.active_scopes.len() == self.command.scope.active.len()
            && cached.active_scopes.iter().all(|n| self.command.scope.active.contains(n))
        {
            return Ok(cached.prios.clone());
        }
        let base = self.lean_meta_grind_symbol_prios()?;
        let mut local = FxHashMap::default();
        let active = &self.command.scope.active;
        for r in self.new_entries.iter() {
            if let Record::GrindSymbolPrio { name, prio, scope } = r
                && scope.is_none_or(|ns| active.contains(&ns))
            {
                local.insert(*name, *prio);
            }
        }
        let prios = SymPrios { base, local: Rc::new(local) };
        self.grind_prio_cache = Some(GrindPrioCache {
            meta_epoch: self.grind_meta_epoch,
            prio_gen: self.grind_prio_gen,
            scope_depth,
            active_scopes: self.command.scope.active.iter().copied().collect(),
            prios: prios.clone(),
        });
        Ok(prios)
    }

    /// `wasOriginallyTheorem`: whether `decl` was originally declared as a theorem.
    pub(super) fn grind_was_originally_theorem(&mut self, decl: Name) -> R<bool> {
        match self.m.find(decl).map(|ci| ci.kind.clone()) {
            Some(Kind::Thm { .. }) => Ok(true),
            Some(Kind::Axiom) => {
                if let Some(orig) = self.m.env_get(decl) {
                    if matches!(orig.kind, Kind::Thm { .. }) {
                        return Ok(true);
                    }
                    if !matches!(orig.kind, Kind::Axiom) {
                        return Ok(false);
                    }
                }
                if self.m.module_of(decl).is_some() {
                    self.lean_meta_imported_axiom_is_theorem(decl)
                } else {
                    Ok(false)
                }
            }
            _ => Ok(false),
        }
    }

    /// `isCasesAttrCandidate?` (`Cases.lean:54`).
    pub(super) fn grind_is_cases_candidate(&self, decl: Name, eager: bool) -> Option<Name> {
        match self.m.find(decl).map(|c| &c.kind) {
            Some(Kind::Induct { is_rec, .. }) if !*is_rec || !eager => Some(decl),
            _ => None,
        }
    }

    /// `isInductivePredicate?` (`Basic.lean:2547`): inductive type whose reduced target is `Prop`.
    pub(super) fn grind_is_inductive_predicate(&mut self, decl: Name) -> R<Option<Vec<Name>>> {
        let Some((ty, ctors)) = self.m.find(decl).and_then(|c| match &c.kind {
            Kind::Induct { ctors, .. } => Some((c.ty, ctors.clone())),
            _ => None,
        }) else {
            return Ok(None);
        };
        let saved = self.m.lctx();
        let is_pred = (|| -> R<bool> {
            let mut t = ty;
            loop {
                t = self.m.with_transparency(T::Default, |m| m.whnf(t))?;
                let E::Pi(n, bi, d, b) = self.m.st_ref().get(t) else { break };
                let x = self.m.push_local_raw(n, d, None, bi);
                t = self.m.st().instantiate1(b, x);
            }
            let t = self.whnf_d(t)?;
            Ok(matches!(self.m.st_ref().get(t), E::Sort(u) if self.m.st_ref().lv.is_zero(u)))
        })();
        self.m.set_lctx(saved);
        Ok(if is_pred? { Some(ctors) } else { None })
    }

    /// Emit `Record::GrindEmatch` for a built `EmatchBuilt`.
    pub(super) fn grind_ematch_record(&mut self, set: Name, built: &EmatchBuilt, scope: Scope) -> Record {
        let st = self.m.st_ref();
        let patterns = built.patterns.iter().map(|&p| expr_to_grind_json(st, p)).collect();
        let symbols = built.symbols.iter().map(|s| head_to_grind_json(&st.names, s)).collect();
        Record::GrindEmatch {
            set,
            thm: built.decl,
            proof: built.proof,
            kind: built.kind.to_attr_core().to_string(),
            min_indexable: built.min_indexable,
            num_params: built.num_params,
            patterns,
            symbols,
            level_params: Vec::new(),
            cnstrs: Vec::new(),
            scope,
        }
    }

    /// `Extension.addEMatchAttr` (`EMatchTheorem.lean:1436`).
    pub(super) fn grind_add_ematch_attr(
        &mut self,
        set: Name,
        decl: Name,
        scope: Scope,
        thm_kind: EMatchKind,
        prios: &SymPrios,
        min_indexable: bool,
        use_old: bool,
        out: &mut Vec<Record>,
    ) -> R<()> {
        let ensure_no_min = |min: bool| -> R<()> {
            if min { err("redundant modifier `!` in `grind` attribute") } else { Ok(()) }
        };
        match thm_kind {
            EMatchKind::EqLhs(_) => {
                ensure_no_min(min_indexable)?;
                self.grind_add_eq_attr(set, decl, scope, thm_kind, true, out)
            }
            EMatchKind::EqRhs(_) => {
                ensure_no_min(min_indexable)?;
                self.grind_add_eq_attr(set, decl, scope, thm_kind, false, out)
            }
            EMatchKind::EqBoth(_) => {
                ensure_no_min(min_indexable)?;
                self.grind_add_eq_attr(set, decl, scope, thm_kind, true, out)?;
                self.grind_add_eq_attr(set, decl, scope, thm_kind, false, out)
            }
            _ => {
                let is_thm_ctor_ax = self.grind_was_originally_theorem(decl)?
                    || matches!(self.m.find(decl).map(|c| &c.kind), Some(Kind::Ctor { .. } | Kind::Axiom));
                if !is_thm_ctor_ax {
                    ensure_no_min(min_indexable)?;
                    self.grind_add_eq_attr(set, decl, scope, thm_kind, true, out)
                } else {
                    let built = self.grind_mk_ematch_for_decl(decl, thm_kind, prios, min_indexable, use_old)?;
                    out.push(self.grind_ematch_record(set, &built, scope));
                    Ok(())
                }
            }
        }
    }

    /// `Extension.addGrindEqAttr` (`EMatchTheorem.lean:1410`).
    pub(super) fn grind_add_eq_attr(
        &mut self,
        set: Name,
        decl: Name,
        scope: Scope,
        thm_kind: EMatchKind,
        use_lhs: bool,
        out: &mut Vec<Record>,
    ) -> R<()> {
        if self.grind_was_originally_theorem(decl)? {
            let built = self.grind_mk_ematch_eq_theorem(decl, true, use_lhs, thm_kind.generalize())?;
            out.push(self.grind_ematch_record(set, &built, scope));
            return Ok(());
        }
        let eqns = self.eqns_for(decl)?;
        if let Some(eqns) = eqns {
            let mut built_all = Vec::with_capacity(eqns.len());
            for eqn in eqns {
                built_all.push(self.grind_mk_ematch_eq_theorem(eqn, true, true, false)?);
            }
            if !use_lhs {
                return err(format!(
                    "`{}` is a definition, you must only use the left-hand side for extracting patterns",
                    self.m.st_ref().names.display(decl)
                ));
            }
            for built in built_all {
                out.push(self.grind_ematch_record(set, &built, scope));
            }
            return Ok(());
        }
        err(format!(
            "`{}` attribute can only be applied to equational theorems or function definitions",
            thm_kind.to_attribute(false)
        ))
    }

    /// `Extension.addInjectiveAttr` (`Injective.lean`).
    pub(super) fn grind_add_injective_attr(&mut self, set: Name, decl: Name, scope: Scope, out: &mut Vec<Record>) -> R<()> {
        let info = self.m.find(decl).cloned().ok_or_else(|| Ex::error("unknown constant"))?;
        let has_universes = !info.lparams.is_empty();
        let proof = self.grind_get_proof_for_decl(decl, true)?;
        let ty = self.m.infer(proof)?;
        let saved = self.m.lctx();
        let res = (|| -> R<Vec<Name>> {
            let (xs, cur) = self.m.forall_telescope(ty);
            let inj_name = self.m.n("Function.Injective");
            let (head, args) = self.m.st_ref().app_args(cur);
            if self.m.st_ref().const_name(head) != Some(inj_name) || args.len() != 3 {
                return err(format!(
                    "invalid `[grind inj]` theorem, resulting type is not of the form `Function.Injective <fun>`\n  {}",
                    self.pretty_diagnostic_term(cur)?
                ));
            }
            if xs.is_empty() && has_universes {
                return err(format!(
                    "invalid `[grind inj]` theorem, theorem has universe levels, but no hypotheses\n  {}",
                    self.pretty_diagnostic_term(cur)?
                ));
            }
            let f = self.expr_eta(args[2]);
            let mut cs = Vec::new();
            let mut seen = FxHashSet::default();
            if let E::Const(c, _) = self.m.st_ref().get(f) {
                cs.push(c);
            } else {
                self.grind_inj_collect_fn_names(f, &mut cs, &mut seen)?;
            }
            if cs.is_empty() {
                return err(format!(
                    "invalid `[grind inj]` theorem, injective function must use at least one constant function symbol\n  {}",
                    self.pretty_diagnostic_term(f)?
                ));
            }
            Ok(cs)
        })();
        self.m.set_lctx(saved);
        let cs = res?;
        // Note: Lean's `NameSet` (`RBTree Name Name.quickCmp`) iterates in `Name.quickCmp` order (`cs.toList`).
        let mut cs = cs;
        cs.sort_by(|&a, &b| name_quick_cmp(&self.m.st_ref().names, a, b));
        let names = &self.m.st_ref().names;
        let symbols = cs.into_iter().map(|c| json!({ "const": crate::record::name_json(names, c) })).collect();
        out.push(Record::GrindInj {
            set,
            inj: decl,
            proof: decl,
            symbols,
            level_params: Vec::new(),
            scope,
        });
        Ok(())
    }

    fn grind_inj_collect_fn_names(&mut self, e: Expr, out: &mut Vec<Name>, seen: &mut FxHashSet<Name>) -> R<()> {
        if !matches!(self.m.st_ref().get(e), E::App(..)) {
            return Ok(());
        }
        let (f, args) = self.m.st_ref().app_args(e);
        if let E::Const(c, _) = self.m.st_ref().get(f) && seen.insert(c) {
            out.push(c);
        }
        let kinds = self.grind_pattern_arg_kinds(f, args.len())?;
        for (i, &arg) in args.iter().enumerate() {
            let kind = kinds.get(i).copied().unwrap_or(PatternArgKind::Relevant);
            if matches!(kind, PatternArgKind::Relevant | PatternArgKind::TypeFormer) {
                self.grind_inj_collect_fn_names(arg, out, seen)?;
            }
        }
        Ok(())
    }

    fn grind_get_proof_for(&mut self, decl: Name) -> R<Expr> {
        self.grind_get_proof_for_decl(decl, false)
    }

    fn grind_get_proof_for_decl(&mut self, decl: Name, for_grind_decl: bool) -> R<Expr> {
        let info = self.m.find(decl).cloned().ok_or_else(|| Ex::error("unknown constant"))?;
        if !self.grind_was_originally_theorem(decl)? && !self.m.is_prop(info.ty)? {
            let label = if for_grind_decl { "`grind`" } else { "E-matching" };
            let shown = self.unresolve_name_global_avoiding_locals(decl);
            return err(format!(
                "invalid {label} theorem `{}`, type is not a proposition",
                self.m.st_ref().names.display(shown)
            ));
        }
        let us: Vec<Level> = info.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        Ok(self.m.st().cnst(decl, &us))
    }

    fn grind_is_match_congr_eq_const(&mut self, proof: Expr) -> bool {
        let E::Const(decl, _) = self.m.st_ref().get(proof) else { return false };
        let Some(suffix) = self.m.st_ref().names.last_str(decl).map(str::to_string) else { return false };
        if !is_congr_eqn_reserved_name_suffix(&suffix) {
            return false;
        }
        let p = self.m.st_ref().names.prefix(decl);
        if self.m.info().matchers.contains_key(&p) {
            return true;
        }
        if let Some(user_p) = strip_private_name(&mut self.m.st().names, p) {
            return self.m.info().matchers.contains_key(&user_p);
        }
        false
    }

    /// `preprocessMatchCongrEqType` (`EMatchTheorem.lean:170`).
    fn grind_preprocess_match_congr_eq_type(&mut self, ty: Expr) -> R<Expr> {
        let saved = self.m.lctx();
        let res = (|| -> R<Expr> {
            let (hs, result_ty) = self.grind_forall_telescope_reducing(ty)?;
            let eq_n = self.m.k().eq;
            let heq_n = self.m.k().heq;
            let (res_fn, mut res_args) = self.m.st_ref().app_args(result_ty);
            let lhs = match (self.m.st_ref().const_name(res_fn), res_args.len()) {
                (Some(c), 3) if c == eq_n => res_args[1],
                (Some(c), 4) if c == heq_n => res_args[1],
                _ => return Ok(ty),
            };
            let (lhs_fn, mut args) = self.m.st_ref().app_args(lhs);
            let E::Const(matcher_name, _) = self.m.st_ref().get(lhs_fn) else { return Ok(ty) };
            let Some(mi) = self.m.info().matchers.get(&matcher_name) else { return Ok(ty) };
            let start = (mi.num_params + 1) as usize;
            let end = (start + mi.num_discrs as usize).min(args.len());
            for &h in &hs {
                let h_ty = self.m.infer(h)?;
                let (hf, hargs) = self.m.st_ref().app_args(h_ty);
                match (self.m.st_ref().get(hf), hargs.len()) {
                    (E::Const(c, us), 3) if c == eq_n => {
                        let (alpha, hl, hr) = (hargs[0], hargs[1], hargs[2]);
                        for arg in &mut args[start..end] {
                            if hl == *arg {
                                *arg = self.grind_mk_gen_pattern(us, alpha, h, hl, hr);
                                break;
                            }
                        }
                    }
                    (E::Const(c, us), 4) if c == heq_n => {
                        let (alpha, hl, beta, hr) = (hargs[0], hargs[1], hargs[2], hargs[3]);
                        for arg in &mut args[start..end] {
                            if hl == *arg {
                                *arg = self.grind_mk_gen_heq_pattern(us, alpha, beta, h, hl, hr);
                                break;
                            }
                        }
                    }
                    _ => {}
                }
            }
            let lhs_new = self.m.st().apps(lhs_fn, &args);
            res_args[1] = lhs_new;
            let result_new = self.m.st().apps(res_fn, &res_args);
            self.m.mk_forall(&hs, result_new)
        })();
        self.m.set_lctx(saved);
        res
    }

    /// `detectGeneralizedPatterns?` (`EMatchTheorem.lean:214`).
    fn grind_detect_generalized_patterns(&mut self, ty: Expr) -> R<Expr> {
        let gen_pat_name = self.m.n("Lean.Grind.genPattern");
        self.record_extra_mod_use_from_decl(gen_pat_name, false)?;
        let saved = self.m.lctx();
        let res = (|| -> R<Expr> {
            let (hs, result_ty) = self.grind_forall_telescope_reducing(ty)?;
            let hs_ids: FxHashSet<u32> = hs.iter().filter_map(|&e| match self.m.st_ref().get(e) {
                E::FVar(id) => Some(id),
                _ => None,
            }).collect();
            let eq_n = self.m.k().eq;
            let heq_n = self.m.k().heq;
            let mut subst: FxHashMap<u32, Expr> = FxHashMap::default();
            for &h in &hs {
                let h_ty = self.m.infer(h)?;
                let (hf, hargs) = self.m.st_ref().app_args(h_ty);
                match (self.m.st_ref().get(hf), hargs.len()) {
                    (E::Const(c, us), 3) if c == eq_n => {
                        let (alpha, hl, hr) = (hargs[0], hargs[1], hargs[2]);
                        if let E::FVar(fv) = self.m.st_ref().get(hl)
                            && hs_ids.contains(&fv)
                            && !self.grind_contains_fvar(hr, fv)
                            && !subst.contains_key(&fv)
                        {
                            let hr = self.grind_apply_fvar_subst(&subst, hr);
                            let pat = self.grind_mk_gen_pattern(us, alpha, h, hl, hr);
                            subst.insert(fv, pat);
                        }
                    }
                    (E::Const(c, us), 4) if c == heq_n => {
                        let (alpha, hl, beta, hr) = (hargs[0], hargs[1], hargs[2], hargs[3]);
                        if let E::FVar(fv) = self.m.st_ref().get(hl)
                            && hs_ids.contains(&fv)
                            && !self.grind_contains_fvar(hr, fv)
                            && !subst.contains_key(&fv)
                        {
                            let hr = self.grind_apply_fvar_subst(&subst, hr);
                            let pat = self.grind_mk_gen_heq_pattern(us, alpha, beta, h, hl, hr);
                            subst.insert(fv, pat);
                        }
                    }
                    _ => {}
                }
            }
            if subst.is_empty() {
                return Ok(ty);
            }
            let result_new = self.grind_apply_fvar_subst(&subst, result_ty);
            if result_new == result_ty {
                return Ok(ty);
            }
            self.m.mk_forall(&hs, result_new)
        })();
        self.m.set_lctx(saved);
        res
    }

    fn grind_infer_ematch_proof_type(&mut self, proof: Expr, generalize: bool) -> R<Expr> {
        let ty = self.m.infer(proof)?;
        if self.grind_is_match_congr_eq_const(proof) {
            self.grind_preprocess_match_congr_eq_type(ty)
        } else if generalize {
            self.grind_detect_generalized_patterns(ty)
        } else {
            Ok(ty)
        }
    }

    fn grind_mk_gen_pattern(&mut self, us: crate::level::Levels, alpha: Expr, h: Expr, x: Expr, val: Expr) -> Expr {
        let n = self.m.n("Lean.Grind.genPattern");
        let ls: SmallVec<[Level; 4]> = self.m.st_ref().lv.list_get(us).into();
        let c = self.m.st().cnst(n, &ls);
        self.m.st().apps(c, &[alpha, h, x, val])
    }

    fn grind_mk_gen_heq_pattern(&mut self, us: crate::level::Levels, alpha: Expr, beta: Expr, h: Expr, x: Expr, val: Expr) -> Expr {
        let n = self.m.n("Lean.Grind.genHEqPattern");
        let ls: SmallVec<[Level; 4]> = self.m.st_ref().lv.list_get(us).into();
        let c = self.m.st().cnst(n, &ls);
        self.m.st().apps(c, &[alpha, beta, h, x, val])
    }

    fn grind_mk_eq_bwd_pattern(&mut self, us: crate::level::Levels, alpha: Expr, lhs: Expr, rhs: Expr) -> Expr {
        let n = self.m.n("Lean.Grind.eqBwdPattern");
        let ls: SmallVec<[Level; 4]> = self.m.st_ref().lv.list_get(us).into();
        let c = self.m.st().cnst(n, &ls);
        self.m.st().apps(c, &[alpha, lhs, rhs])
    }

    fn grind_mk_offset_pattern(&mut self, pat: Expr, k: BigUint) -> Expr {
        let n = self.m.n("Lean.Grind.offset");
        let c = self.m.st().cnst(n, &[]);
        let lit = if let Some(u) = k.to_u64() {
            self.m.st().nat_lit(u)
        } else {
            let idx = self.m.st().ex.bignats.intern(k);
            self.m.st().mk(E::BigNat(idx))
        };
        self.m.st().apps(c, &[pat, lit])
    }

    fn grind_is_offset_pattern(&self, pat: Expr) -> Option<(Expr, BigUint)> {
        let st = self.m.st_ref();
        let (f, args) = st.app_args(pat);
        if args.len() != 2 { return None; }
        let E::Const(c, _) = st.get(f) else { return None };
        if !is_grind_const(&st.names, c, "offset") { return None; }
        let k = match st.get(args[1]) {
            E::Nat(n) => BigUint::from(n),
            E::BigNat(i) => st.ex.bignats[i as usize].clone(),
            _ => return None,
        };
        Some((args[0], k))
    }

    fn grind_mk_ground_pattern(&mut self, e: Expr) -> Expr {
        let k = self.m.n("grind.ground_pat");
        let kv = self.m.st().kv(&[(k, KVal::Bool(true))]);
        self.m.st().mdata(kv, e)
    }

    fn grind_dont_care(&mut self) -> Expr {
        let n = self.m.st().names.str(Name::ANON, "[grind_dontcare]");
        self.m.st().cnst(n, &[])
    }

    /// `preprocessPattern` (`EMatchTheorem.lean:274`).
    fn grind_preprocess_pattern(&mut self, pat: Expr, normalize_pattern: bool) -> R<Expr> {
        let pat = self.m.instantiate_mvars(pat);
        let pat = self.grind_sym_unfold_reducible(pat)?;
        let pat = if normalize_pattern {
            let pat = self.grind_normalize(pat)?;
            self.grind_sym_eta_reduce_all(pat)
        } else {
            pat
        };
        let pat = self.grind_detect_offsets(pat)?;
        self.grind_sym_fold_projs(pat)
    }

    /// `Grind.normalize` (with default `normConfig`: `zeta = true`, `zetaDelta = true`,
    /// `backward.grind.normalizer = true` via native `self.simp_main` + `normExt` + `Grind.getSimprocs`).
    fn grind_normalize(&mut self, e: Expr) -> R<Expr> {
        let scope_depth = self.command.scopes.len();
        let mut ctx = if let Some(cached) = self.grind_norm_cache.take() {
            if cached.meta_epoch == self.grind_meta_epoch
                && cached.norm_gen == self.grind_norm_gen
                && cached.scope_depth == scope_depth
                && cached.active_scopes.len() == self.command.scope.active.len()
                && cached.active_scopes.iter().all(|n| self.command.scope.active.contains(n))
            {
                cached.ctx
            } else {
                self.build_grind_norm_ctx()?
            }
        } else {
            self.build_grind_norm_ctx()?
        };
        let meta_epoch = self.grind_meta_epoch;
        let norm_gen = self.grind_norm_gen;
        let res = self.simp_main(&mut ctx, e);
        ctx.clear_run_state();
        self.grind_norm_cache = Some(GrindNormCache {
            meta_epoch,
            norm_gen,
            scope_depth,
            active_scopes: self.command.scope.active.iter().copied().collect(),
            ctx,
        });
        Ok(res?.expr)
    }

    fn build_grind_norm_ctx(&mut self) -> R<SimpCtx> {
        let norm_set = self.m.n("Lean.Meta.Grind.normExt");
        let cfg = SimpCfg {
            arith: true,
            zeta: true,
            zeta_delta: true,
            bit_vec_of_nat: false,
            catch_runtime: false,
            warn_exponents: false,
            implicit_def_eq_proofs: false,
            ..SimpCfg::default()
        };
        let mut ctx = SimpCtx::new(vec![norm_set], cfg);
        ctx.base = Some(norm_set);
        ctx.simprocs = false;
        self.add_set_state(&mut ctx, norm_set);
        for name in ["GE.ge", "GT.gt", "Nat.cast", "Bool.xor", "Ne"] {
            let c = self.m.n(name);
            if self.m.find(c).is_some() {
                ctx.unfold.insert(c);
            }
        }
        self.lean_meta_grind_simprocs(&mut ctx)?;
        Ok(ctx)
    }

    /// `Sym.unfoldReducible` (`SymM.lean:258`).
    fn grind_sym_unfold_reducible(&mut self, root: Expr) -> R<Expr> {
        if !self.grind_has_unfold_reducible_target(root) {
            return Ok(root);
        }
        let mut cache: FxHashMap<Expr, Expr> = FxHashMap::default();
        self.grind_unfold_reducible_visit(root, &mut cache)
    }

    fn grind_has_unfold_reducible_target(&self, root: Expr) -> bool {
        let mut stack = vec![root];
        let mut seen = FxHashSet::default();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) { continue; }
            match self.m.st_ref().get(e) {
                E::Const(c, _) => {
                    if self.m.info().red(c) == crate::info::Red::Reducible
                        && !self.m.info().projections.contains_key(&c)
                        && !is_grind_const(&self.m.st_ref().names, c, "EqMatch")
                        && !is_grind_const(&self.m.st_ref().names, c, "MatchCond")
                        && !is_grind_const(&self.m.st_ref().names, c, "nestedDecidable")
                    {
                        return true;
                    }
                }
                E::App(f, a) => { stack.push(f); stack.push(a); }
                E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => { stack.push(d); stack.push(b); }
                E::Let(_, t, v, b, _) => { stack.push(t); stack.push(v); stack.push(b); }
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        false
    }

    fn grind_unfold_reducible_visit(&mut self, mut e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if let Some(&r) = cache.get(&e) {
            return Ok(r);
        }
        let orig = e;
        loop {
            if self.is_unfold_reducible_app(e)
                && let Some(v) = self.m.unfold_definition(e)?
            {
                e = v;
                continue;
            }
            break;
        }
        let out = match self.m.st_ref().get(e) {
            E::App(f, a) => {
                let f2 = self.grind_unfold_reducible_visit(f, cache)?;
                let a2 = self.grind_unfold_reducible_visit(a, cache)?;
                if f2 == f && a2 == a { e } else { self.m.st().app(f2, a2) }
            }
            E::Lam(n, bi, d, b) => {
                let d2 = self.grind_unfold_reducible_visit(d, cache)?;
                let saved = self.m.lctx();
                let x = self.m.push_local_raw(n, d2, None, bi);
                let b_inst = self.m.st().instantiate1(b, x);
                let b2 = self.grind_unfold_reducible_visit(b_inst, cache);
                self.m.set_lctx(saved);
                let b2 = b2?;
                let E::FVar(fid) = self.m.st_ref().get(x) else { unreachable!() };
                let b_abs = self.m.st().abstract_fvars(b2, &[fid]);
                if d2 == d && b_abs == b { e } else { self.m.st().lam(n, bi, d2, b_abs) }
            }
            E::Pi(n, bi, d, b) => {
                let d2 = self.grind_unfold_reducible_visit(d, cache)?;
                let saved = self.m.lctx();
                let x = self.m.push_local_raw(n, d2, None, bi);
                let b_inst = self.m.st().instantiate1(b, x);
                let b2 = self.grind_unfold_reducible_visit(b_inst, cache);
                self.m.set_lctx(saved);
                let b2 = b2?;
                let E::FVar(fid) = self.m.st_ref().get(x) else { unreachable!() };
                let b_abs = self.m.st().abstract_fvars(b2, &[fid]);
                if d2 == d && b_abs == b { e } else { self.m.st().pi(n, bi, d2, b_abs) }
            }
            E::Let(n, t, v, b, nd) => {
                let t2 = self.grind_unfold_reducible_visit(t, cache)?;
                let v2 = self.grind_unfold_reducible_visit(v, cache)?;
                let saved = self.m.lctx();
                let x = self.m.push_local_raw(n, t2, Some(v2), BI::Default);
                let b_inst = self.m.st().instantiate1(b, x);
                let b2 = self.grind_unfold_reducible_visit(b_inst, cache);
                self.m.set_lctx(saved);
                let b2 = b2?;
                let E::FVar(fid) = self.m.st_ref().get(x) else { unreachable!() };
                let b_abs = self.m.st().abstract_fvars(b2, &[fid]);
                if t2 == t && v2 == v && b_abs == b { e } else { self.m.st().mk(E::Let(n, t2, v2, b_abs, nd)) }
            }
            E::Proj(s, i, x) => {
                let x2 = self.grind_unfold_reducible_visit(x, cache)?;
                if x2 == x { e } else { self.m.st().mk(E::Proj(s, i, x2)) }
            }
            E::MData(kv, x) => {
                let x2 = self.grind_unfold_reducible_visit(x, cache)?;
                if x2 == x { e } else { self.m.st().mdata(kv, x2) }
            }
            _ => e,
        };
        cache.insert(orig, out);
        Ok(out)
    }

    /// `Sym.etaReduceAll` (`Sym/Eta.lean`).
    fn grind_sym_eta_reduce_all(&mut self, root: Expr) -> Expr {
        let mut cache: FxHashMap<Expr, Expr> = FxHashMap::default();
        self.grind_eta_visit(root, &mut cache)
    }

    fn grind_eta_reduce_head(&mut self, e: Expr) -> Expr {
        let mut body = e;
        let mut n = 0u32;
        while let E::Lam(_, _, _, b) = self.m.st_ref().get(body) {
            body = b;
            n += 1;
        }
        if n == 0 {
            return e;
        }
        let mut cur = body;
        for i in 0..n {
            if let E::App(f, a) = self.m.st_ref().get(cur)
                && matches!(self.m.st_ref().get(a), E::BVar(j) if j == i)
            {
                cur = f;
            } else {
                return e;
            }
        }
        if self.grind_has_loose_bvar_in_range(cur, n) {
            return e;
        }
        self.m.st().lower_loose(cur, n, n)
    }

    fn grind_has_loose_bvar_in_range(&self, root: Expr, n: u32) -> bool {
        if self.m.st_ref().ex.lbr(root) == 0 {
            return false;
        }
        let mut stack = vec![(root, 0u32)];
        while let Some((e, depth)) = stack.pop() {
            if self.m.st_ref().ex.lbr(e) <= depth {
                continue;
            }
            match self.m.st_ref().get(e) {
                E::BVar(i) => {
                    if i >= depth && i - depth < n {
                        return true;
                    }
                }
                E::App(f, a) => { stack.push((f, depth)); stack.push((a, depth)); }
                E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => {
                    stack.push((d, depth));
                    stack.push((b, depth + 1));
                }
                E::Let(_, t, v, b, _) => {
                    stack.push((t, depth));
                    stack.push((v, depth));
                    stack.push((b, depth + 1));
                }
                E::Proj(_, _, x) | E::MData(_, x) => stack.push((x, depth)),
                _ => {}
            }
        }
        false
    }

    fn grind_eta_visit(&mut self, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> Expr {
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let out = match self.m.st_ref().get(e) {
            E::Lam(n, bi, d, b) => {
                let reduced = self.grind_eta_reduce_head(e);
                if reduced != e {
                    self.grind_eta_visit(reduced, cache)
                } else {
                    let d2 = self.grind_eta_visit(d, cache);
                    let b2 = self.grind_eta_visit(b, cache);
                    if d2 == d && b2 == b { e } else { self.m.st().lam(n, bi, d2, b2) }
                }
            }
            E::Pi(n, bi, d, b) => {
                let d2 = self.grind_eta_visit(d, cache);
                let b2 = self.grind_eta_visit(b, cache);
                if d2 == d && b2 == b { e } else { self.m.st().pi(n, bi, d2, b2) }
            }
            E::Let(n, t, v, b, nd) => {
                let t2 = self.grind_eta_visit(t, cache);
                let v2 = self.grind_eta_visit(v, cache);
                let b2 = self.grind_eta_visit(b, cache);
                if t2 == t && v2 == v && b2 == b { e } else { self.m.st().mk(E::Let(n, t2, v2, b2, nd)) }
            }
            E::App(f, a) => {
                let f2 = self.grind_eta_visit(f, cache);
                let a2 = self.grind_eta_visit(a, cache);
                if f2 == f && a2 == a { e } else { self.m.st().app(f2, a2) }
            }
            E::Proj(s, i, x) => {
                let x2 = self.grind_eta_visit(x, cache);
                if x2 == x { e } else { self.m.st().mk(E::Proj(s, i, x2)) }
            }
            E::MData(kv, x) => {
                let x2 = self.grind_eta_visit(x, cache);
                if x2 == x { e } else { self.m.st().mdata(kv, x2) }
            }
            _ => e,
        };
        cache.insert(e, out);
        out
    }

    /// `detectOffsets` (`EMatchTheorem.lean:67-77`).
    fn grind_detect_offsets(&mut self, root: Expr) -> R<Expr> {
        let mut cache: FxHashMap<Expr, Expr> = FxHashMap::default();
        self.grind_detect_offsets_visit(root, root, &mut cache)
    }

    fn grind_detect_offsets_visit(&mut self, root: Expr, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if let Some(&r) = cache.get(&e) {
            return Ok(r);
        }
        let mut cur = e;
        if cur != root {
            match self.m.st_ref().get(cur) {
                E::Let(..) | E::Lam(..) | E::Pi(..) => {
                    cache.insert(e, cur);
                    return Ok(cur);
                }
                _ => {
                    if let Some((base, k)) = self.grind_is_offset(cur)?
                        && !k.is_zero()
                    {
                        cur = self.grind_mk_offset_pattern(base, k);
                    }
                }
            }
        }
        let out = match self.m.st_ref().get(cur) {
            E::App(f, a) => {
                let f2 = self.grind_detect_offsets_visit(root, f, cache)?;
                let a2 = self.grind_detect_offsets_visit(root, a, cache)?;
                if f2 == f && a2 == a { cur } else { self.m.st().app(f2, a2) }
            }
            E::Proj(s, i, x) => {
                let x2 = self.grind_detect_offsets_visit(root, x, cache)?;
                if x2 == x { cur } else { self.m.st().mk(E::Proj(s, i, x2)) }
            }
            E::MData(kv, x) => {
                let x2 = self.grind_detect_offsets_visit(root, x, cache)?;
                if x2 == x { cur } else { self.m.st().mdata(kv, x2) }
            }
            _ => cur,
        };
        cache.insert(e, out);
        Ok(out)
    }

    /// `expandOffsetPatterns` (`EMatchTheorem.lean:87-97`).
    fn grind_expand_offset_patterns(&mut self, e: Expr) -> Expr {
        let mut cache: FxHashMap<Expr, Expr> = FxHashMap::default();
        self.grind_expand_offsets_visit(e, &mut cache)
    }

    fn grind_expand_offsets_visit(&mut self, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> Expr {
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let mut cur = e;
        match self.m.st_ref().get(cur) {
            E::Let(..) | E::Lam(..) | E::Pi(..) => {
                cache.insert(e, cur);
                return cur;
            }
            _ => {
                if let Some((base, k)) = self.grind_is_offset_pattern(cur)
                    && !k.is_zero()
                {
                    let lit = self.m.mk_nat_big(k);
                    cur = self.grind_mk_nat_add(base, lit);
                }
            }
        }
        let out = match self.m.st_ref().get(cur) {
            E::App(f, a) => {
                let f2 = self.grind_expand_offsets_visit(f, cache);
                let a2 = self.grind_expand_offsets_visit(a, cache);
                if f2 == f && a2 == a { cur } else { self.m.st().app(f2, a2) }
            }
            E::Proj(s, i, x) => {
                let x2 = self.grind_expand_offsets_visit(x, cache);
                if x2 == x { cur } else { self.m.st().mk(E::Proj(s, i, x2)) }
            }
            E::MData(kv, x) => {
                let x2 = self.grind_expand_offsets_visit(x, cache);
                if x2 == x { cur } else { self.m.st().mdata(kv, x2) }
            }
            _ => cur,
        };
        cache.insert(e, out);
        out
    }

    fn grind_mk_nat_add(&mut self, a: Expr, b: Expr) -> Expr {
        let hadd = self.m.n("HAdd.hAdd");
        let nat_n = self.m.k().nat;
        let nat = self.m.st().cnst(nat_n, &[]);
        let inst = self.grind_mk_inst_hadd_nat();
        let z = LevelStore::ZERO;
        let c = self.m.st().cnst(hadd, &[z, z, z]);
        self.m.st().apps(c, &[nat, nat, nat, inst, a, b])
    }

    fn grind_mk_inst_add_nat(&mut self) -> Expr {
        let n = self.m.n("instAddNat");
        self.m.st().cnst(n, &[])
    }

    fn grind_mk_inst_hadd_nat(&mut self) -> Expr {
        let inst_h = self.m.n("instHAdd");
        let nat_n = self.m.k().nat;
        let nat = self.m.st().cnst(nat_n, &[]);
        let add_nat = self.grind_mk_inst_add_nat();
        let z = LevelStore::ZERO;
        let c = self.m.st().cnst(inst_h, &[z]);
        self.m.st().apps(c, &[nat, add_nat])
    }

    fn grind_matches_instance(&mut self, e: Expr, inst: Expr) -> R<bool> {
        let saved = self.m.save();
        let d = self.m.enter_depth();
        let ok = self.m.with_transparency(T::Instances, |m| m.is_def_eq(e, inst));
        self.m.exit_depth(d);
        self.m.restore(saved);
        ok
    }

    /// `Lean.Meta.evalNat` (`Offset.lean:29`).
    fn grind_eval_nat(&mut self, e: Expr) -> R<Option<BigUint>> {
        let e = self.m.instantiate_mvars(e);
        match self.m.st_ref().get(e) {
            E::Nat(n) => return Ok(Some(BigUint::from(n))),
            E::BigNat(i) => return Ok(Some(self.m.st_ref().ex.bignats[i as usize].clone())),
            E::MData(_, inner) => return self.grind_eval_nat(inner),
            E::Const(c, _) if c == self.m.k().nat_zero => return Ok(Some(BigUint::zero())),
            E::MVar(_) => {
                let e2 = self.m.instantiate_mvars(e);
                return if e2 == e { Ok(None) } else { self.grind_eval_nat(e2) };
            }
            E::App(..) => {}
            _ => return Ok(None),
        }
        let Some((_, c, args)) = self.grind_match_const_app(e) else { return Ok(None) };
        let k = self.m.k();
        if c == k.of_nat && args.len() == 3 {
            if self.grind_is_inst_structural(args[2], "instOfNatNat", 1) {
                return self.grind_eval_nat(args[1]);
            }
            return Ok(None);
        }
        if c == k.nat_succ && args.len() == 1 {
            return Ok(self.grind_eval_nat(args[0])?.map(|v| v + 1u32));
        }
        if c == k.nat_add && args.len() == 2 {
            let (Some(a), Some(b)) = (self.grind_eval_nat(args[0])?, self.grind_eval_nat(args[1])?) else { return Ok(None) };
            return Ok(Some(a + b));
        }
        let name_str = self.m.st_ref().names.display(c);
        match (name_str.as_str(), args.len()) {
            ("Add.add", 4) => {
                if !self.grind_is_inst_structural(args[1], "instAddNat", 0) { return Ok(None); }
                let (Some(a), Some(b)) = (self.grind_eval_nat(args[2])?, self.grind_eval_nat(args[3])?) else { return Ok(None) };
                Ok(Some(a + b))
            }
            ("HAdd.hAdd", 6) => {
                if !self.grind_is_inst_h_binop(args[3], "instHAdd", "instAddNat") { return Ok(None); }
                let (Some(a), Some(b)) = (self.grind_eval_nat(args[4])?, self.grind_eval_nat(args[5])?) else { return Ok(None) };
                Ok(Some(a + b))
            }
            ("Nat.sub", 2) => {
                let (Some(a), Some(b)) = (self.grind_eval_nat(args[0])?, self.grind_eval_nat(args[1])?) else { return Ok(None) };
                Ok(Some(if a > b { a - b } else { BigUint::zero() }))
            }
            ("Sub.sub", 4) => {
                if !self.grind_is_inst_structural(args[1], "instSubNat", 0) { return Ok(None); }
                let (Some(a), Some(b)) = (self.grind_eval_nat(args[2])?, self.grind_eval_nat(args[3])?) else { return Ok(None) };
                Ok(Some(if a > b { a - b } else { BigUint::zero() }))
            }
            ("HSub.hSub", 6) => {
                if !self.grind_is_inst_h_binop(args[3], "instHSub", "instSubNat") { return Ok(None); }
                let (Some(a), Some(b)) = (self.grind_eval_nat(args[4])?, self.grind_eval_nat(args[5])?) else { return Ok(None) };
                Ok(Some(if a > b { a - b } else { BigUint::zero() }))
            }
            ("Nat.mul", 2) => {
                let (Some(a), Some(b)) = (self.grind_eval_nat(args[0])?, self.grind_eval_nat(args[1])?) else { return Ok(None) };
                Ok(Some(a * b))
            }
            ("Mul.mul", 4) => {
                if !self.grind_is_inst_structural(args[1], "instMulNat", 0) { return Ok(None); }
                let (Some(a), Some(b)) = (self.grind_eval_nat(args[2])?, self.grind_eval_nat(args[3])?) else { return Ok(None) };
                Ok(Some(a * b))
            }
            ("HMul.hMul", 6) => {
                if !self.grind_is_inst_h_binop(args[3], "instHMul", "instMulNat") { return Ok(None); }
                let (Some(a), Some(b)) = (self.grind_eval_nat(args[4])?, self.grind_eval_nat(args[5])?) else { return Ok(None) };
                Ok(Some(a * b))
            }
            ("Nat.div", 2) => {
                let (Some(a), Some(b)) = (self.grind_eval_nat(args[0])?, self.grind_eval_nat(args[1])?) else { return Ok(None) };
                Ok(Some(if b.is_zero() { BigUint::zero() } else { a / b }))
            }
            ("Div.div", 4) => {
                if !self.grind_is_inst_structural(args[1], "Nat.instDiv", 0) { return Ok(None); }
                let (Some(a), Some(b)) = (self.grind_eval_nat(args[2])?, self.grind_eval_nat(args[3])?) else { return Ok(None) };
                Ok(Some(if b.is_zero() { BigUint::zero() } else { a / b }))
            }
            ("HDiv.hDiv", 6) => {
                if !self.grind_is_inst_h_binop(args[3], "instHDiv", "Nat.instDiv") { return Ok(None); }
                let (Some(a), Some(b)) = (self.grind_eval_nat(args[4])?, self.grind_eval_nat(args[5])?) else { return Ok(None) };
                Ok(Some(if b.is_zero() { BigUint::zero() } else { a / b }))
            }
            ("Nat.mod", 2) => {
                let (Some(a), Some(b)) = (self.grind_eval_nat(args[0])?, self.grind_eval_nat(args[1])?) else { return Ok(None) };
                Ok(Some(if b.is_zero() { a } else { a % b }))
            }
            ("Mod.mod", 4) => {
                if !self.grind_is_inst_structural(args[1], "Nat.instMod", 0) { return Ok(None); }
                let (Some(a), Some(b)) = (self.grind_eval_nat(args[2])?, self.grind_eval_nat(args[3])?) else { return Ok(None) };
                Ok(Some(if b.is_zero() { a } else { a % b }))
            }
            ("HMod.hMod", 6) => {
                if !self.grind_is_inst_h_binop(args[3], "instHMod", "Nat.instMod") { return Ok(None); }
                let (Some(a), Some(b)) = (self.grind_eval_nat(args[4])?, self.grind_eval_nat(args[5])?) else { return Ok(None) };
                Ok(Some(if b.is_zero() { a } else { a % b }))
            }
            ("Nat.pow", 2) => self.grind_eval_pow(args[0], args[1]),
            ("NatPow.pow", 4) => {
                if !self.grind_is_inst_structural(args[1], "instNatPowNat", 0) { return Ok(None); }
                self.grind_eval_pow(args[2], args[3])
            }
            ("Pow.pow", 5) => {
                if !self.grind_is_inst_pow_nat(args[2]) { return Ok(None); }
                self.grind_eval_pow(args[3], args[4])
            }
            ("HPow.hPow", 6) => {
                if !self.grind_is_inst_hpow_nat(args[3]) { return Ok(None); }
                self.grind_eval_pow(args[4], args[5])
            }
            _ => Ok(None),
        }
    }

    fn grind_eval_pow(&mut self, base: Expr, exp: Expr) -> R<Option<BigUint>> {
        let Some(n) = self.grind_eval_nat(exp)? else { return Ok(None) };
        if !self.m.check_exponent(&n, true) {
            self.log_refused_exponents()?;
            return Ok(None);
        }
        let Some(exp_u32) = n.to_u32() else { return Ok(None) };
        let Some(b) = self.grind_eval_nat(base)? else { return Ok(None) };
        Ok(Some(b.pow(exp_u32)))
    }

    fn grind_is_inst_structural(&mut self, e: Expr, name: &str, arity: usize) -> bool {
        let Some((_, c, args)) = self.grind_match_const_app(e) else { return false };
        args.len() == arity && self.m.st_ref().names.display(c) == name
    }

    fn grind_is_inst_h_binop(&mut self, e: Expr, outer: &str, inner: &str) -> bool {
        let Some((_, c, args)) = self.grind_match_const_app(e) else { return false };
        args.len() == 2
            && self.m.st_ref().names.display(c) == outer
            && self.grind_is_inst_structural(args[1], inner, 0)
    }

    fn grind_is_inst_pow_nat(&mut self, e: Expr) -> bool {
        let Some((_, c, args)) = self.grind_match_const_app(e) else { return false };
        args.len() == 2
            && self.m.st_ref().names.display(c) == "instPowNat"
            && self.grind_is_inst_structural(args[1], "instNatPowNat", 0)
    }

    fn grind_is_inst_hpow_nat(&mut self, e: Expr) -> bool {
        let Some((_, c, args)) = self.grind_match_const_app(e) else { return false };
        args.len() == 3
            && self.m.st_ref().names.display(c) == "instHPow"
            && self.grind_is_inst_pow_nat(args[2])
    }

    /// `Lean.Meta.isOffset?` (`Offset.lean:94`).
    fn grind_is_offset(&mut self, e: Expr) -> R<Option<(Expr, BigUint)>> {
        let Some((_, c, args)) = self.grind_match_const_app(e) else { return Ok(None) };
        let k = self.m.k();
        if c == k.nat_succ && args.len() == 1 {
            let (s, off) = self.grind_is_offset(args[0])?.unwrap_or((args[0], BigUint::zero()));
            return Ok(Some((s, off + 1u32)));
        }
        if c == k.nat_add && args.len() == 2 {
            let Some(v) = self.grind_eval_nat(args[1])? else { return Ok(None) };
            let (s, off) = self.grind_is_offset(args[0])?.unwrap_or((args[0], BigUint::zero()));
            return Ok(Some((s, off + v)));
        }
        let name = self.m.st_ref().names.display(c);
        if name == "Add.add" && args.len() == 4 {
            let inst = self.grind_mk_inst_add_nat();
            if !self.grind_matches_instance(args[1], inst)? { return Ok(None); }
            let Some(v) = self.grind_eval_nat(args[3])? else { return Ok(None) };
            let (s, off) = self.grind_is_offset(args[2])?.unwrap_or((args[2], BigUint::zero()));
            return Ok(Some((s, off + v)));
        }
        if name == "HAdd.hAdd" && args.len() == 6 {
            let inst = self.grind_mk_inst_hadd_nat();
            if !self.grind_matches_instance(args[3], inst)? { return Ok(None); }
            let Some(v) = self.grind_eval_nat(args[5])? else { return Ok(None) };
            let (s, off) = self.grind_is_offset(args[4])?.unwrap_or((args[4], BigUint::zero()));
            return Ok(Some((s, off + v)));
        }
        Ok(None)
    }

    /// `Sym.foldProjs` (`SymM.lean:265`).
    fn grind_sym_fold_projs(&mut self, root: Expr) -> R<Expr> {
        if !self.grind_has_proj(root) {
            return Ok(root);
        }
        let mut cache: FxHashMap<Expr, Expr> = FxHashMap::default();
        self.grind_fold_projs_visit(root, &mut cache)
    }

    fn grind_has_proj(&self, root: Expr) -> bool {
        let mut stack = vec![root];
        let mut seen = FxHashSet::default();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) { continue; }
            match self.m.st_ref().get(e) {
                E::Proj(..) => return true,
                E::App(f, a) => { stack.push(f); stack.push(a); }
                E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => { stack.push(d); stack.push(b); }
                E::Let(_, t, v, b, _) => { stack.push(t); stack.push(v); stack.push(b); }
                E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        false
    }

    fn grind_fold_projs_visit(&mut self, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if let Some(&r) = cache.get(&e) {
            return Ok(r);
        }
        let out = match self.m.st_ref().get(e) {
            E::App(f, a) => {
                let f2 = self.grind_fold_projs_visit(f, cache)?;
                let a2 = self.grind_fold_projs_visit(a, cache)?;
                if f2 == f && a2 == a { e } else { self.m.st().app(f2, a2) }
            }
            E::Lam(n, bi, d, b) => {
                let d2 = self.grind_fold_projs_visit(d, cache)?;
                let saved = self.m.lctx();
                let x = self.m.push_local_raw(n, d2, None, bi);
                let b_inst = self.m.st().instantiate1(b, x);
                let b2 = self.grind_fold_projs_visit(b_inst, cache);
                self.m.set_lctx(saved);
                let b2 = b2?;
                let E::FVar(fid) = self.m.st_ref().get(x) else { unreachable!() };
                let b_abs = self.m.st().abstract_fvars(b2, &[fid]);
                if d2 == d && b_abs == b { e } else { self.m.st().lam(n, bi, d2, b_abs) }
            }
            E::Pi(n, bi, d, b) => {
                let d2 = self.grind_fold_projs_visit(d, cache)?;
                let saved = self.m.lctx();
                let x = self.m.push_local_raw(n, d2, None, bi);
                let b_inst = self.m.st().instantiate1(b, x);
                let b2 = self.grind_fold_projs_visit(b_inst, cache);
                self.m.set_lctx(saved);
                let b2 = b2?;
                let E::FVar(fid) = self.m.st_ref().get(x) else { unreachable!() };
                let b_abs = self.m.st().abstract_fvars(b2, &[fid]);
                if d2 == d && b_abs == b { e } else { self.m.st().pi(n, bi, d2, b_abs) }
            }
            E::Let(n, t, v, b, nd) => {
                let t2 = self.grind_fold_projs_visit(t, cache)?;
                let v2 = self.grind_fold_projs_visit(v, cache)?;
                let saved = self.m.lctx();
                let x = self.m.push_local_raw(n, t2, Some(v2), BI::Default);
                let b_inst = self.m.st().instantiate1(b, x);
                let b2 = self.grind_fold_projs_visit(b_inst, cache);
                self.m.set_lctx(saved);
                let b2 = b2?;
                let E::FVar(fid) = self.m.st_ref().get(x) else { unreachable!() };
                let b_abs = self.m.st().abstract_fvars(b2, &[fid]);
                if t2 == t && v2 == v && b_abs == b { e } else { self.m.st().mk(E::Let(n, t2, v2, b_abs, nd)) }
            }
            E::MData(kv, x) => {
                let x2 = self.grind_fold_projs_visit(x, cache)?;
                if x2 == x { e } else { self.m.st().mdata(kv, x2) }
            }
            E::Proj(s, i, x) => {
                let x2 = self.grind_fold_projs_visit(x, cache)?;
                let cur = if x2 == x { e } else { self.m.st().mk(E::Proj(s, i, x2)) };
                if let Some(field) = self.m.info().structures.get(&s)
                    .and_then(|info| i.small().and_then(|idx| info.field_names.get(idx as usize).copied()))
                {
                    let saved_t = self.m.transparency();
                    self.m.set_transparency(T::Default);
                    let folded = self.mk_projection(x2, field);
                    self.m.set_transparency(saved_t);
                    let folded = folded?;
                    self.grind_fold_projs_visit(folded, cache)?
                } else {
                    cur
                }
            }
            _ => e,
        };
        cache.insert(e, out);
        Ok(out)
    }

    /// `splitWhileForbidden` (`EMatchTheorem.lean:375`).
    fn grind_split_while_forbidden(&mut self, pat: Expr) -> Vec<Expr> {
        let mut out = Vec::new();
        self.grind_split_forbidden_go(pat, &mut out);
        out
    }

    fn grind_split_forbidden_go(&mut self, pat: Expr, out: &mut Vec<Expr>) {
        if let Some((_, c, args)) = self.grind_match_const_app(pat) {
            let iff_n = self.m.n("Iff");
            let k = self.m.k();
            if c == k.not && args.len() == 1 {
                self.grind_split_forbidden_go(args[0], out);
                return;
            }
            if (c == k.and || c == k.or || c == iff_n) && args.len() == 2 {
                self.grind_split_forbidden_go(args[0], out);
                self.grind_split_forbidden_go(args[1], out);
                return;
            }
            if c == k.eq && args.len() == 3 {
                self.grind_split_forbidden_go(args[1], out);
                self.grind_split_forbidden_go(args[2], out);
                return;
            }
            if c == k.heq && args.len() == 4 {
                self.grind_split_forbidden_go(args[1], out);
                self.grind_split_forbidden_go(args[3], out);
                return;
            }
        }
        out.push(pat);
    }

    /// `NormalizePattern.getPatternArgKinds` (`EMatchTheorem.lean:546`).
    fn grind_pattern_arg_kinds(&mut self, f: Expr, num_args: usize) -> R<Vec<PatternArgKind>> {
        let f_ty = self.m.infer(f)?;
        let saved = self.m.lctx();
        let res = (|| -> R<Vec<PatternArgKind>> {
            let (xs, body) = self.grind_forall_bounded_telescope(f_ty, num_args)?;
            // Compute `hasFwdDeps` exactly as `Lean.Meta.getFunInfoAux` (`FunInfo.lean:112-134`):
            // parameter `i` has forward deps iff `xs[i]` occurs in any later `xs[j].type` or in `body`.
            let x_ids: Vec<u32> = xs.iter().map(|&x| self.m.fvar_id(x)).collect();
            let mut has_fwd_deps = vec![false; xs.len()];
            for j in 0..xs.len() {
                let ty = self.m.fdecl(x_ids[j]).ty;
                for i in 0..j {
                    if !has_fwd_deps[i] && self.grind_contains_fvar(ty, x_ids[i]) {
                        has_fwd_deps[i] = true;
                    }
                }
            }
            for i in 0..xs.len() {
                if !has_fwd_deps[i] && self.grind_contains_fvar(body, x_ids[i]) {
                    has_fwd_deps[i] = true;
                }
            }
            let mut kinds = Vec::with_capacity(xs.len());
            let out_param_n = self.m.k().out_param;
            for (idx, &x) in xs.iter().enumerate() {
                if self.m.is_prop(x)? {
                    kinds.push(PatternArgKind::Relevant);
                } else if self.m.is_proof(x)? {
                    kinds.push(PatternArgKind::Proof);
                } else if self.is_type_former(x)? {
                    if !has_fwd_deps[idx] {
                        kinds.push(PatternArgKind::Relevant);
                    } else {
                        kinds.push(PatternArgKind::TypeFormer);
                    }
                } else {
                    let fid = x_ids[idx];
                    let decl = self.m.fdecl(fid);
                    let (bi, ty) = (decl.bi, decl.ty);
                    if bi == BI::Inst {
                        kinds.push(PatternArgKind::InstImplicit);
                    } else if self.m.is_class(ty)?.is_some() {
                        kinds.push(PatternArgKind::InstImplicit);
                    } else if matches!(self.m.st_ref().get(ty), E::App(f, _) if self.m.st_ref().const_name(f) == Some(out_param_n)) {
                        kinds.push(PatternArgKind::OutParam);
                    } else {
                        kinds.push(PatternArgKind::Relevant);
                    }
                }
            }
            Ok(kinds)
        })();
        self.m.set_lctx(saved);
        res
    }

    fn grind_is_candidate_symbol(prios: &SymPrios, min_prio: u32, decl: Name, root: bool) -> bool {
        let p = prios.get_prio(decl);
        if p == 0 {
            return false;
        }
        if root { p >= min_prio } else { true }
    }

    fn grind_save_symbol(&self, st: &mut NormState, h: HeadIndex) {
        if let HeadIndex::Const(c) = h
            && (is_grind_const(&self.m.st_ref().names, c, "genHEqPattern")
                || is_grind_const(&self.m.st_ref().names, c, "genPattern"))
        {
            return;
        }
        if st.symbol_set.insert(h.clone()) {
            st.symbols.push(h);
        }
    }

    fn grind_save_symbols_at(&self, st: &mut NormState, root: Expr) {
        let mut stack = vec![root];
        let mut seen = FxHashSet::default();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) { continue; }
            let store = self.m.st_ref();
            if matches!(store.get(e), E::App(..) | E::Const(..)) {
                if let E::Const(c, _) = store.get(store.app_fn(e))
                    && is_opaque_for_indexing(&store.names, c)
                {
                    continue;
                }
            }
            match store.get(e) {
                E::Const(c, _) => self.grind_save_symbol(st, HeadIndex::Const(c)),
                E::App(f, a) => { stack.push(a); stack.push(f); }
                E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => { stack.push(b); stack.push(d); }
                E::Let(_, t, v, b, _) => { stack.push(b); stack.push(v); stack.push(t); }
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
    }

    fn grind_get_pattern_fn(
        &self,
        prios: &SymPrios,
        min_prio: u32,
        pattern: Expr,
        in_support: bool,
        root: bool,
        arg_kind: PatternArgKind,
    ) -> Option<Expr> {
        let store = self.m.st_ref();
        if !matches!(store.get(pattern), E::App(..) | E::Const(..)) {
            return None;
        }
        let f = store.app_fn(pattern);
        match store.get(f) {
            E::Const(decl, _) => {
                if !Self::grind_is_candidate_symbol(prios, min_prio, decl, root) {
                    return None;
                }
                if is_grind_const(&store.names, decl, "genPattern")
                    || is_grind_const(&store.names, decl, "genHEqPattern")
                {
                    return Some(f);
                }
                if in_support {
                    if matches!(arg_kind, PatternArgKind::TypeFormer | PatternArgKind::Relevant)
                        && matches!(self.m.find(decl).map(|c| &c.kind), Some(Kind::Induct { .. }))
                    {
                        return Some(f);
                    }
                    return None;
                }
                Some(f)
            }
            E::FVar(_) => if in_support { None } else { Some(f) },
            _ => None,
        }
    }

    fn grind_to_parent_kind(&self, f: Expr) -> ParentKind {
        let store = self.m.st_ref();
        let E::Const(c, _) = store.get(f) else { return ParentKind::Regular };
        if is_grind_const(&store.names, c, "eqBwdPattern") {
            ParentKind::EqBwdPattern
        } else if is_grind_const(&store.names, c, "genHEqPattern")
            || is_grind_const(&store.names, c, "genPattern")
        {
            ParentKind::GenPattern
        } else {
            ParentKind::Regular
        }
    }

    fn grind_head_index(&self, e: Expr) -> HeadIndex {
        let store = self.m.st_ref();
        let mut cur = e;
        loop {
            match store.get(cur) {
                E::App(f, _) => cur = f,
                E::Let(_, _, _, b, _) | E::MData(_, b) => cur = b,
                E::FVar(id) => return HeadIndex::FVar(id),
                E::MVar(id) => return HeadIndex::MVar(id),
                E::Const(c, _) => return HeadIndex::Const(c),
                E::Proj(s, i, _) => return HeadIndex::Proj(s, i.small().unwrap_or(0)),
                E::Nat(k) => return HeadIndex::LitNat(BigUint::from(k)),
                E::BigNat(i) => return HeadIndex::LitNat(store.ex.bignats[i as usize].clone()),
                E::Str(s) => return HeadIndex::LitStr(store.ex.strs[s as usize].clone()),
                E::ByteArray(i) => return HeadIndex::LitBytes(store.ex.byte_arrays[i as usize].clone()),
                E::Sort(_) => return HeadIndex::Sort,
                E::Lam(..) => return HeadIndex::Lam,
                E::Pi(..) => return HeadIndex::ForallE,
                E::BVar(_) => return HeadIndex::Sort,
            }
        }
    }

    /// `NormalizePattern.go` (`EMatchTheorem.lean:632`).
    fn grind_norm_go(
        &mut self,
        prios: &SymPrios,
        min_prio: u32,
        st: &mut NormState,
        pattern: Expr,
        in_support: bool,
        root: bool,
    ) -> R<Expr> {
        if let Some((e, k)) = self.grind_is_offset_pattern(pattern) {
            let e = self.grind_norm_go_arg(prios, min_prio, st, e, in_support, PatternArgKind::Relevant, ParentKind::Regular)?;
            let dc = self.grind_dont_care();
            return Ok(if e == dc { dc } else { self.grind_mk_offset_pattern(e, k) });
        }
        let Some(f) = self.grind_get_pattern_fn(prios, min_prio, pattern, in_support, root, PatternArgKind::Relevant) else {
            return err(format!(
                "invalid pattern, (non-forbidden) application expected\n  {}",
                self.pretty_diagnostic_term(pattern)?
            ));
        };
        let parent_kind = self.grind_to_parent_kind(f);
        if parent_kind == ParentKind::Regular {
            let h = self.grind_head_index(f);
            self.grind_save_symbol(st, h);
        }
        let (_, mut args) = self.m.st_ref().app_args(pattern);
        let arg_kinds = self.grind_pattern_arg_kinds(f, args.len())?;
        for i in 0..args.len() {
            let arg = args[i];
            let arg_kind = arg_kinds.get(i).copied().unwrap_or(PatternArgKind::Relevant);
            args[i] = self.grind_norm_go_arg(prios, min_prio, st, arg, in_support || arg_kind.is_support(), arg_kind, parent_kind)?;
        }
        Ok(self.m.st().apps(f, &args))
    }

    fn grind_norm_go_arg(
        &mut self,
        prios: &SymPrios,
        min_prio: u32,
        st: &mut NormState,
        arg: Expr,
        in_support: bool,
        arg_kind: PatternArgKind,
        parent_kind: ParentKind,
    ) -> R<Expr> {
        if self.m.st_ref().ex.lbr(arg) == 0 {
            if self.m.st_ref().ex.has_any_mvar(arg) {
                return Ok(self.grind_dont_care());
            }
            if self.m.is_proof(arg)? {
                return Ok(self.grind_dont_care());
            }
            let arg = self.grind_expand_offset_patterns(arg);
            if !in_support && parent_kind == ParentKind::Regular {
                self.grind_save_symbols_at(st, arg);
            }
            return Ok(self.grind_mk_ground_pattern(arg));
        }
        match self.m.st_ref().get(arg) {
            E::BVar(idx) => {
                if in_support && st.bvars_found.contains(&idx) && parent_kind != ParentKind::GenPattern {
                    Ok(self.grind_dont_care())
                } else {
                    st.bvars_found.insert(idx);
                    Ok(arg)
                }
            }
            _ => {
                if self.grind_get_pattern_fn(prios, min_prio, arg, in_support, false, arg_kind).is_some() {
                    self.grind_norm_go(prios, min_prio, st, arg, in_support, false)
                } else {
                    Ok(self.grind_dont_care())
                }
            }
        }
    }

    fn grind_norm_patterns(
        &mut self,
        patterns: &[Expr],
        prios: &SymPrios,
        min_prio: u32,
    ) -> R<(Vec<Expr>, Vec<HeadIndex>, FxHashSet<u32>)> {
        let mut st = NormState::default();
        let mut out = Vec::with_capacity(patterns.len());
        for &p in patterns {
            out.push(self.grind_norm_go(prios, min_prio, &mut st, p, false, true)?);
        }
        Ok((out, st.symbols, st.bvars_found))
    }

    fn grind_collect_fvars(&self, root: Expr) -> FxHashSet<u32> {
        let mut out = FxHashSet::default();
        if !self.m.st_ref().has_fvar(root) {
            return out;
        }
        let mut stack = vec![root];
        let mut seen = FxHashSet::default();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) || !self.m.st_ref().has_fvar(e) {
                continue;
            }
            match self.m.st_ref().get(e) {
                E::FVar(id) => { out.insert(id); }
                E::App(f, a) => { stack.push(f); stack.push(a); }
                E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => { stack.push(d); stack.push(b); }
                E::Let(_, t, v, b, _) => { stack.push(t); stack.push(v); stack.push(b); }
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        out
    }

    fn grind_check_type_fvars(&self, thm_vars: &FxHashSet<u32>, found: &FxHashSet<u32>, ty: Expr) -> bool {
        self.grind_collect_fvars(ty)
            .into_iter()
            .all(|fid| !thm_vars.contains(&fid) || found.contains(&fid))
    }

    fn grind_can_be_synthesized(&mut self, thm_vars: &FxHashSet<u32>, found: &FxHashSet<u32>, inst_ty: Expr) -> R<bool> {
        let saved = self.m.lctx();
        let res = (|| -> R<bool> {
            let (xs, ty) = self.grind_forall_telescope_reducing(inst_ty)?;
            for &x in &xs {
                let x_ty = self.m.infer(x)?;
                if !self.grind_check_type_fvars(thm_vars, found, x_ty) {
                    return Ok(false);
                }
            }
            let (class_fn, class_args) = self.m.st_ref().app_args(ty);
            let class_fn_ty = self.m.infer(class_fn)?;
            let (params, _) = self.grind_forall_bounded_telescope(class_fn_ty, class_args.len())?;
            let out_n = self.m.k().out_param;
            let semi_n = self.m.k().semi_out_param;
            for (&param, &class_arg) in params.iter().zip(class_args.iter()) {
                let param_ty = self.m.infer(param)?;
                let head = self.m.st_ref().const_name(self.m.st_ref().app_fn(param_ty));
                if head != Some(semi_n) && head != Some(out_n) && !self.grind_check_type_fvars(thm_vars, found, class_arg) {
                    return Ok(false);
                }
            }
            Ok(true)
        })();
        self.m.set_lctx(saved);
        res
    }

    /// `checkCoverage` (`EMatchTheorem.lean:756`). Returns `Ok(Vec::new())` when covered, or missing param indices.
    fn grind_check_coverage(&mut self, proof: Expr, num_params: usize, bvars_found: &FxHashSet<u32>) -> R<Vec<usize>> {
        if bvars_found.len() == num_params {
            return Ok(Vec::new());
        }
        let proof_ty = self.m.infer(proof)?;
        let saved = self.m.lctx();
        let res = (|| -> R<Vec<usize>> {
            let (xs, _) = self.grind_forall_bounded_telescope(proof_ty, num_params)?;
            let x_ids: Vec<u32> = xs.iter().map(|&e| match self.m.st_ref().get(e) {
                E::FVar(id) => id,
                _ => unreachable!(),
            }).collect();
            let thm_vars: FxHashSet<u32> = x_ids.iter().copied().collect();
            let mut found: FxHashSet<u32> = FxHashSet::default();
            let mut pattern_vars = Vec::with_capacity(bvars_found.len());
            for &bidx in bvars_found {
                let idx = num_params - bidx as usize - 1;
                if let Some(&fid) = x_ids.get(idx) {
                    found.insert(fid);
                    pattern_vars.push(fid);
                }
            }
            for &pv in &pattern_vars {
                let ty = self.m.fdecl(pv).ty;
                for fid in self.grind_collect_fvars(ty) {
                    if thm_vars.contains(&fid) {
                        found.insert(fid);
                    }
                }
            }
            if found.len() == num_params {
                return Ok(Vec::new());
            }
            let mut processed: FxHashSet<u32> = pattern_vars.into_iter().collect();
            loop {
                let mut modified = false;
                for &fid in &x_ids {
                    if processed.contains(&fid) {
                        continue;
                    }
                    let decl = self.m.fdecl(fid);
                    let (bi, x_ty) = (decl.bi, decl.ty);
                    if found.contains(&fid) {
                        for f2 in self.grind_collect_fvars(x_ty) {
                            if thm_vars.contains(&f2) {
                                found.insert(f2);
                            }
                        }
                        processed.insert(fid);
                        modified = true;
                    } else {
                        let inst_implicit = bi == BI::Inst || self.m.is_class(x_ty)?.is_some();
                        if inst_implicit {
                            if self.grind_can_be_synthesized(&thm_vars, &found, x_ty)? {
                                found.insert(fid);
                                for f2 in self.grind_collect_fvars(x_ty) {
                                    if thm_vars.contains(&f2) {
                                        found.insert(f2);
                                    }
                                }
                                processed.insert(fid);
                                modified = true;
                            }
                        } else if self.m.is_prop(x_ty)? && self.grind_check_type_fvars(&thm_vars, &found, x_ty) {
                            found.insert(fid);
                            processed.insert(fid);
                            modified = true;
                        }
                    }
                }
                if found.len() == num_params {
                    return Ok(Vec::new());
                }
                if !modified {
                    break;
                }
            }
            let mut missing = Vec::new();
            for (i, &fid) in x_ids.iter().enumerate() {
                if !found.contains(&fid) {
                    missing.push(i);
                }
            }
            Ok(missing)
        })();
        self.m.set_lctx(saved);
        res
    }

    fn grind_mk_ematch_core(
        &mut self,
        decl: Name,
        proof: Expr,
        num_params: usize,
        patterns: &[Expr],
        kind: EMatchKind,
        min_indexable: bool,
    ) -> R<EmatchBuilt> {
        let prios = self.grind_symbol_prios()?;
        let (patterns, symbols, bvars_found) = self.grind_norm_patterns(patterns, &prios, 1)?;
        if symbols.is_empty() {
            return err(format!(
                "invalid pattern for `{}`\nthe pattern does not contain constant symbols for indexing",
                self.m.st_ref().names.display(decl)
            ));
        }
        let missing = self.grind_check_coverage(proof, num_params, &bvars_found)?;
        if !missing.is_empty() {
            return err(format!(
                "invalid pattern(s) for `{}`\nthe following theorem parameters cannot be instantiated",
                self.m.st_ref().names.display(decl)
            ));
        }
        Ok(EmatchBuilt {
            decl,
            proof: decl,
            kind,
            min_indexable,
            num_params: num_params as u32,
            patterns,
            symbols,
        })
    }

    /// `mkEMatchEqTheorem` (`EMatchTheorem.lean:947`).
    fn grind_mk_ematch_eq_theorem(&mut self, decl: Name, normalize_pattern: bool, use_lhs: bool, generalize: bool) -> R<EmatchBuilt> {
        let proof = self.grind_get_proof_for(decl)?;
        let ty = self.grind_infer_ematch_proof_type(proof, generalize)?;
        let saved = self.m.lctx();
        let res = (|| -> R<(usize, Vec<Expr>)> {
            let (xs, concl) = self.grind_forall_telescope_reducing(ty)?;
            let (f, args) = self.m.st_ref().app_args(concl);
            let iff_n = self.m.n("Iff");
            let k = self.m.k();
            let (lhs, rhs) = match (self.m.st_ref().const_name(f), args.len()) {
                (Some(c), 3) if c == k.eq => (args[1], args[2]),
                (Some(c), 2) if c == iff_n => (args[0], args[1]),
                (Some(c), 4) if c == k.heq => (args[1], args[3]),
                _ => {
                    return err(format!(
                        "invalid E-matching equality theorem, conclusion must be an equality\n  {}",
                        self.pretty_diagnostic_term(concl)?
                    ));
                }
            };
            let pat = if use_lhs { lhs } else { rhs };
            let pat = self.grind_preprocess_pattern(pat, normalize_pattern)?;
            let x_ids: Vec<u32> = xs.iter().map(|&e| match self.m.st_ref().get(e) {
                E::FVar(id) => id,
                _ => unreachable!(),
            }).collect();
            let abs = self.m.st().abstract_fvars(pat, &x_ids);
            let pats = self.grind_split_while_forbidden(abs);
            Ok((xs.len(), pats))
        })();
        self.m.set_lctx(saved);
        let (num_params, pats) = res?;
        let kind = if use_lhs { EMatchKind::EqLhs(generalize) } else { EMatchKind::EqRhs(generalize) };
        self.grind_mk_ematch_core(decl, proof, num_params, &pats, kind, false)
    }

    /// `mkEMatchEqBwdTheoremCore` (`EMatchTheorem.lean:910`).
    fn grind_mk_ematch_eq_bwd_theorem(&mut self, decl: Name, proof: Expr) -> R<EmatchBuilt> {
        let ty = self.grind_infer_ematch_proof_type(proof, false)?;
        let saved = self.m.lctx();
        let res = (|| -> R<(usize, Vec<Expr>)> {
            let (xs, concl) = self.grind_forall_telescope_reducing(ty)?;
            let (f, args) = self.m.st_ref().app_args(concl);
            let (us, alpha, lhs, rhs) = match (self.m.st_ref().get(f), args.len()) {
                (E::Const(c, us), 3) if c == self.m.k().eq => (us, args[0], args[1], args[2]),
                _ => {
                    return err(format!(
                        "invalid E-matching `←=` theorem, conclusion must be an equality\n  {}",
                        self.pretty_diagnostic_term(concl)?
                    ));
                }
            };
            let pat = self.grind_mk_eq_bwd_pattern(us, alpha, lhs, rhs);
            let pat = self.grind_preprocess_pattern(pat, true)?;
            let x_ids: Vec<u32> = xs.iter().map(|&e| match self.m.st_ref().get(e) {
                E::FVar(id) => id,
                _ => unreachable!(),
            }).collect();
            let abs = self.m.st().abstract_fvars(pat, &x_ids);
            Ok((xs.len(), vec![abs]))
        })();
        self.m.set_lctx(saved);
        let (num_params, pats) = res?;
        self.grind_mk_ematch_core(decl, proof, num_params, &pats, EMatchKind::EqBwd, false)
    }

    /// `mkEMatchTheoremForDecl` (`EMatchTheorem.lean:1399`).
    fn grind_mk_ematch_for_decl(
        &mut self,
        decl: Name,
        kind: EMatchKind,
        prios: &SymPrios,
        min_indexable: bool,
        use_old: bool,
    ) -> R<EmatchBuilt> {
        let proof = self.grind_get_proof_for(decl)?;
        if let Some(built) = self.grind_mk_ematch_with_kind(decl, proof, kind, prios, true, min_indexable, use_old)? {
            Ok(built)
        } else {
            err(format!(
                "`@{} theorem {}` {}, consider using different options or the `grind_pattern` command",
                kind.to_attribute(min_indexable),
                self.m.st_ref().names.display(decl),
                kind.explain_failure()
            ))
        }
    }

    /// `mkEMatchTheoremWithKind?` (`EMatchTheorem.lean:1335`).
    #[allow(clippy::too_many_arguments)]
    fn grind_mk_ematch_with_kind(
        &mut self,
        decl: Name,
        proof: Expr,
        kind: EMatchKind,
        prios: &SymPrios,
        ground_patterns: bool,
        min_indexable: bool,
        use_old: bool,
    ) -> R<Option<EmatchBuilt>> {
        match kind {
            EMatchKind::EqLhs(generalize) => return Ok(Some(self.grind_mk_ematch_eq_theorem(decl, true, true, generalize)?)),
            EMatchKind::EqRhs(generalize) => return Ok(Some(self.grind_mk_ematch_eq_theorem(decl, true, false, generalize)?)),
            EMatchKind::EqBwd => return Ok(Some(self.grind_mk_ematch_eq_bwd_theorem(decl, proof)?)),
            _ => {}
        }
        let ty = self.grind_infer_ematch_proof_type(proof, kind.generalize())?;
        let saved = self.m.lctx();
        let saved_t = self.m.transparency();
        self.m.set_transparency(T::Reducible);
        let telescope = self.grind_forall_telescope_reducing(ty);
        self.m.set_transparency(saved_t);
        let res = (|| -> R<Option<EmatchBuilt>> {
            let (xs, concl) = telescope?;
            let mut prop_types = Vec::new();
            for &x in &xs {
                let x_ty = self.m.infer(x)?;
                if self.m.is_prop(x_ty)? {
                    prop_types.push(x_ty);
                }
            }
            let search_places: Vec<Expr> = match kind {
                EMatchKind::Fwd => {
                    if prop_types.is_empty() {
                        return err(format!(
                            "invalid `grind` forward theorem, theorem `{}` does not have propositional hypotheses",
                            self.m.st_ref().names.display(decl)
                        ));
                    }
                    prop_types
                }
                EMatchKind::Bwd(_) => vec![concl],
                EMatchKind::LeftRight => {
                    let mut v = prop_types;
                    v.push(concl);
                    v
                }
                EMatchKind::RightLeft => {
                    let mut v = vec![concl];
                    prop_types.reverse();
                    v.extend(prop_types);
                    v
                }
                EMatchKind::Default(_) => {
                    let mut v = vec![concl];
                    v.extend(prop_types);
                    v
                }
                _ => unreachable!(),
            };
            let used_prios = self.grind_collect_used_prios(prios, &search_places);
            let x_ids: Vec<u32> = xs.iter().map(|&e| match self.m.st_ref().get(e) {
                E::FVar(id) => id,
                _ => unreachable!(),
            }).collect();
            for min_prio in used_prios {
                if let Some((patterns, symbols)) = self.grind_collect_patterns(proof, &x_ids, &search_places, prios, min_prio, min_indexable, use_old)? {
                    return Ok(Some(EmatchBuilt {
                        decl,
                        proof: decl,
                        kind,
                        min_indexable,
                        num_params: xs.len() as u32,
                        patterns,
                        symbols,
                    }));
                }
                if ground_patterns
                    && let Some((pat, symbols)) = self.grind_collect_ground_pattern(proof, &x_ids, &search_places, prios, min_prio)?
                {
                    return Ok(Some(EmatchBuilt {
                        decl,
                        proof: decl,
                        kind,
                        min_indexable,
                        num_params: xs.len() as u32,
                        patterns: vec![pat],
                        symbols,
                    }));
                }
            }
            Ok(None)
        })();
        self.m.set_lctx(saved);
        res
    }

    fn grind_collect_used_prios(&self, prios: &SymPrios, search_places: &[Expr]) -> Vec<u32> {
        let mut set = FxHashSet::default();
        let mut seen = FxHashSet::default();
        let mut stack: Vec<Expr> = search_places.to_vec();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) { continue; }
            match self.m.st_ref().get(e) {
                E::Const(c, _) => {
                    let p = prios.get_prio(c);
                    if p > 0 {
                        set.insert(p);
                    }
                }
                E::App(f, a) => { stack.push(f); stack.push(a); }
                E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => { stack.push(d); stack.push(b); }
                E::Let(_, t, v, b, _) => { stack.push(t); stack.push(v); stack.push(b); }
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        let mut v: Vec<u32> = set.into_iter().collect();
        if v.is_empty() {
            v.push(DEFAULT_PRIO);
        } else {
            v.sort_unstable_by(|a, b| b.cmp(a));
        }
        v
    }

    #[allow(clippy::too_many_arguments)]
    fn grind_collect_patterns(
        &mut self,
        proof: Expr,
        x_ids: &[u32],
        search_places: &[Expr],
        prios: &SymPrios,
        min_prio: u32,
        min_indexable: bool,
        use_old: bool,
    ) -> R<Option<(Vec<Expr>, Vec<HeadIndex>)>> {
        let mut nst = NormState::default();
        let mut cst = CollectorState { patterns: Vec::new(), done: false };
        for &place in search_places {
            let place = self.grind_preprocess_pattern(place, true)?;
            if use_old {
                self.grind_old_collect(proof, x_ids, prios, min_prio, &mut nst, &mut cst, place)?;
            } else {
                self.grind_new_collect(proof, x_ids, prios, min_prio, min_indexable, &mut nst, &mut cst, place)?;
            }
            if cst.done {
                return Ok(Some((cst.patterns, nst.symbols)));
            }
        }
        Ok(None)
    }

    fn grind_is_pattern_fn_candidate(&self, x_ids: &[u32], prios: &SymPrios, min_prio: u32, f: Expr) -> bool {
        match self.m.st_ref().get(f) {
            E::Const(c, _) => Self::grind_is_candidate_symbol(prios, min_prio, c, true),
            E::FVar(id) => !x_ids.contains(&id),
            _ => false,
        }
    }

    fn grind_add_new_pattern(&mut self, proof: Expr, num_params: usize, nst: &NormState, cst: &mut CollectorState, p: Expr) -> R<()> {
        let done = self.grind_check_coverage(proof, num_params, &nst.bvars_found)?.is_empty();
        cst.patterns.push(p);
        cst.done = done;
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn grind_new_collect(
        &mut self,
        proof: Expr,
        x_ids: &[u32],
        prios: &SymPrios,
        min_prio: u32,
        min_indexable: bool,
        nst: &mut NormState,
        cst: &mut CollectorState,
        e: Expr,
    ) -> R<()> {
        if cst.done {
            return Ok(());
        }
        match self.m.st_ref().get(e) {
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                let arg_kinds = self.grind_pattern_arg_kinds(f, args.len())?;
                if self.grind_is_pattern_fn_candidate(x_ids, prios, min_prio, f)
                    && let Some(p) = self.grind_normalize_pattern_opt(x_ids, prios, min_prio, nst, e, &args, &arg_kinds, min_indexable)?
                {
                    self.grind_add_new_pattern(proof, x_ids.len(), nst, cst, p)?;
                    return Ok(());
                }
                for (&arg, &arg_kind) in args.iter().zip(arg_kinds.iter()) {
                    if self.grind_is_offset_pattern(arg).is_some() {
                        continue;
                    }
                    if !arg_kind.is_support() {
                        self.grind_new_collect(proof, x_ids, prios, min_prio, min_indexable, nst, cst, arg)?;
                    }
                }
            }
            E::Pi(_, _, d, b) => {
                if self.m.st_ref().ex.lbr(b) == 0 && self.m.is_prop(d)? && self.m.is_prop(b)? {
                    self.grind_new_collect(proof, x_ids, prios, min_prio, min_indexable, nst, cst, d)?;
                    self.grind_new_collect(proof, x_ids, prios, min_prio, min_indexable, nst, cst, b)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn grind_normalize_pattern_opt(
        &mut self,
        x_ids: &[u32],
        prios: &SymPrios,
        min_prio: u32,
        nst: &mut NormState,
        e: Expr,
        args: &[Expr],
        arg_kinds: &[PatternArgKind],
        min_indexable: bool,
    ) -> R<Option<Expr>> {
        let p = self.m.st().abstract_fvars(e, x_ids);
        if self.m.st_ref().ex.lbr(p) == 0 {
            return Ok(None);
        }
        let state_before = nst.clone();
        let p = match self.grind_norm_go(prios, min_prio, nst, p, false, true) {
            Ok(p) => p,
            Err(ex) if ex.is_runtime() => return Err(ex),
            Err(_) => {
                *nst = state_before;
                return Ok(None);
            }
        };
        let num_new = nst.bvars_found.iter().filter(|b| !state_before.bvars_found.contains(b)).count();
        if num_new == 0 {
            *nst = state_before;
            return Ok(None);
        }
        if min_indexable {
            let state_after = nst.clone();
            for (&arg, &arg_kind) in args.iter().zip(arg_kinds.iter()) {
                if arg_kind.is_support() {
                    continue;
                }
                if matches!(self.m.st_ref().get(arg), E::FVar(_)) {
                    continue;
                }
                if self.grind_is_offset_pattern(arg).is_some() {
                    continue;
                }
                let arg_fn = self.m.st_ref().app_fn(arg);
                if self.grind_is_pattern_fn_candidate(x_ids, prios, min_prio, arg_fn) {
                    let p_arg = self.m.st().abstract_fvars(arg, x_ids);
                    *nst = state_before.clone();
                    match self.grind_norm_go(prios, min_prio, nst, p_arg, false, true) {
                        Ok(_) => {}
                        Err(ex) if ex.is_runtime() => return Err(ex),
                        Err(_) => {
                            *nst = state_before;
                            return Ok(None);
                        }
                    }
                    let num_arg_new = nst.bvars_found.iter().filter(|b| !state_before.bvars_found.contains(b)).count();
                    if num_arg_new == num_new {
                        *nst = state_before;
                        return Ok(None);
                    }
                }
            }
            *nst = state_after;
        }
        Ok(Some(p))
    }

    fn grind_collect_pattern_bvars(&self, root: Expr) -> Vec<u32> {
        let mut out = Vec::new();
        let mut stack = vec![root];
        while let Some(e) = stack.pop() {
            match self.m.st_ref().get(e) {
                E::App(f, a) => { stack.push(a); stack.push(f); }
                E::MData(_, b) => stack.push(b),
                E::BVar(idx) => {
                    if !out.contains(&idx) {
                        out.push(idx);
                    }
                }
                _ => {}
            }
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn grind_old_collect(
        &mut self,
        proof: Expr,
        x_ids: &[u32],
        prios: &SymPrios,
        min_prio: u32,
        nst: &mut NormState,
        cst: &mut CollectorState,
        e: Expr,
    ) -> R<()> {
        if cst.done {
            return Ok(());
        }
        match self.m.st_ref().get(e) {
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                let arg_kinds = self.grind_pattern_arg_kinds(f, args.len())?;
                if self.grind_is_pattern_fn_candidate(x_ids, prios, min_prio, f) {
                    let saved = nst.clone();
                    let p = self.m.st().abstract_fvars(e, x_ids);
                    if self.m.st_ref().ex.lbr(p) > 0 {
                        match self.grind_norm_go(prios, min_prio, nst, p, false, true) {
                            Ok(p) => {
                                if saved.bvars_found.len() < nst.bvars_found.len() {
                                    let p_bvars: Vec<u32> = self.grind_collect_pattern_bvars(p)
                                        .into_iter()
                                        .filter(|b| !saved.bvars_found.contains(b))
                                        .collect();
                                    let (_, p_args) = self.m.st_ref().app_args(p);
                                    let mut has_child = false;
                                    for (&parg, &arg_kind) in p_args.iter().zip(arg_kinds.iter()) {
                                        if arg_kind.is_support() { continue; }
                                        if matches!(self.m.st_ref().get(parg), E::BVar(_)) { continue; }
                                        if self.grind_is_offset_pattern(parg).is_some() { continue; }
                                        let s_arg: FxHashSet<u32> = self.grind_collect_pattern_bvars(parg)
                                            .into_iter()
                                            .filter(|b| !saved.bvars_found.contains(b))
                                            .collect();
                                        if p_bvars.iter().all(|b| s_arg.contains(b)) {
                                            has_child = true;
                                            break;
                                        }
                                    }
                                    if !has_child {
                                        self.grind_add_new_pattern(proof, x_ids.len(), nst, cst, p)?;
                                        return Ok(());
                                    }
                                }
                            }
                            Err(ex) if ex.is_runtime() => return Err(ex),
                            Err(_) => {}
                        }
                        *nst = saved;
                    }
                }
                for (&arg, &arg_kind) in args.iter().zip(arg_kinds.iter()) {
                    if !arg_kind.is_support() {
                        self.grind_old_collect(proof, x_ids, prios, min_prio, nst, cst, arg)?;
                    }
                }
            }
            E::Pi(_, _, d, b) => {
                if self.m.st_ref().ex.lbr(b) == 0 && self.m.is_prop(d)? && self.m.is_prop(b)? {
                    self.grind_old_collect(proof, x_ids, prios, min_prio, nst, cst, d)?;
                    self.grind_old_collect(proof, x_ids, prios, min_prio, nst, cst, b)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// `collectGroundPattern?` (`EMatchTheorem.lean:1182`).
    fn grind_collect_ground_pattern(
        &mut self,
        proof: Expr,
        x_ids: &[u32],
        search_places: &[Expr],
        prios: &SymPrios,
        min_prio: u32,
    ) -> R<Option<(Expr, Vec<HeadIndex>)>> {
        let empty = FxHashSet::default();
        if !self.grind_check_coverage(proof, x_ids.len(), &empty)?.is_empty() {
            return Ok(None);
        }
        let mut nst = NormState::default();
        for &place in search_places {
            let place = self.grind_preprocess_pattern(place, true)?;
            let abs = self.m.st().abstract_fvars(place, x_ids);
            if let Some(r) = self.grind_ground_visit(x_ids, prios, min_prio, &mut nst, abs)? {
                return Ok(Some((r, nst.symbols)));
            }
        }
        Ok(None)
    }

    fn grind_ground_visit(
        &mut self,
        x_ids: &[u32],
        prios: &SymPrios,
        min_prio: u32,
        nst: &mut NormState,
        e: Expr,
    ) -> R<Option<Expr>> {
        match self.m.st_ref().get(e) {
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                if self.grind_is_pattern_fn_candidate(x_ids, prios, min_prio, f) {
                    let p = self.grind_norm_go(prios, min_prio, nst, e, false, true)?;
                    return Ok(Some(p));
                }
                let kinds = self.grind_pattern_arg_kinds(f, args.len())?;
                for (&arg, &kind) in args.iter().zip(kinds.iter()) {
                    if !kind.is_support()
                        && let Some(r) = self.grind_ground_visit(x_ids, prios, min_prio, nst, arg)?
                    {
                        return Ok(Some(r));
                    }
                }
                Ok(None)
            }
            E::Pi(_, _, d, b) => {
                if self.m.st_ref().ex.lbr(b) == 0 && self.m.is_prop(d)? && self.m.is_prop(b)? {
                    if let Some(r) = self.grind_ground_visit(x_ids, prios, min_prio, nst, d)? {
                        return Ok(Some(r));
                    }
                    return self.grind_ground_visit(x_ids, prios, min_prio, nst, b);
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    // --- Small expression/telescope helpers ---

    fn grind_forall_telescope_reducing(&mut self, ty: Expr) -> R<(Vec<Expr>, Expr)> {
        self.m.forall_telescope_reducing(ty)
    }

    fn grind_forall_bounded_telescope(&mut self, mut ty: Expr, bound: usize) -> R<(Vec<Expr>, Expr)> {
        let mut xs = Vec::with_capacity(bound);
        while xs.len() < bound {
            if let E::Pi(n, bi, d, b) = self.m.st_ref().get(ty) {
                let x = self.m.push_local(n, d, None, bi, false);
                xs.push(x);
                ty = self.m.st().instantiate1(b, x);
                continue;
            }
            let t2 = self.m.whnf(ty)?;
            let E::Pi(n, bi, d, b) = self.m.st_ref().get(t2) else { break };
            let x = self.m.push_local(n, d, None, bi, false);
            xs.push(x);
            ty = self.m.st().instantiate1(b, x);
        }
        Ok((xs, ty))
    }

    fn grind_contains_fvar(&self, root: Expr, target: u32) -> bool {
        if !self.m.st_ref().has_fvar(root) {
            return false;
        }
        let mut stack = vec![root];
        let mut seen = FxHashSet::default();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) || !self.m.st_ref().has_fvar(e) {
                continue;
            }
            match self.m.st_ref().get(e) {
                E::FVar(id) if self.m.st_ref().same_fvar(id, target) => return true,
                E::App(f, a) => { stack.push(f); stack.push(a); }
                E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => { stack.push(d); stack.push(b); }
                E::Let(_, t, v, b, _) => { stack.push(t); stack.push(v); stack.push(b); }
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        false
    }

    fn grind_apply_fvar_subst(&mut self, subst: &FxHashMap<u32, Expr>, root: Expr) -> Expr {
        if subst.is_empty() || !self.m.st_ref().has_fvar(root) {
            return root;
        }
        let mut cache = FxHashMap::default();
        self.grind_subst_visit(subst, root, &mut cache)
    }

    fn grind_subst_visit(&mut self, subst: &FxHashMap<u32, Expr>, e: Expr, cache: &mut FxHashMap<Expr, Expr>) -> Expr {
        if !self.m.st_ref().has_fvar(e) {
            return e;
        }
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let out = match self.m.st_ref().get(e) {
            E::FVar(id) => subst.get(&id).copied().unwrap_or(e),
            E::App(f, a) => {
                let f2 = self.grind_subst_visit(subst, f, cache);
                let a2 = self.grind_subst_visit(subst, a, cache);
                if f2 == f && a2 == a { e } else { self.m.st().app(f2, a2) }
            }
            E::Lam(n, bi, d, b) => {
                let d2 = self.grind_subst_visit(subst, d, cache);
                let b2 = self.grind_subst_visit(subst, b, cache);
                if d2 == d && b2 == b { e } else { self.m.st().lam(n, bi, d2, b2) }
            }
            E::Pi(n, bi, d, b) => {
                let d2 = self.grind_subst_visit(subst, d, cache);
                let b2 = self.grind_subst_visit(subst, b, cache);
                if d2 == d && b2 == b { e } else { self.m.st().pi(n, bi, d2, b2) }
            }
            E::Let(n, t, v, b, nd) => {
                let t2 = self.grind_subst_visit(subst, t, cache);
                let v2 = self.grind_subst_visit(subst, v, cache);
                let b2 = self.grind_subst_visit(subst, b, cache);
                if t2 == t && v2 == v && b2 == b { e } else { self.m.st().mk(E::Let(n, t2, v2, b2, nd)) }
            }
            E::Proj(s, i, x) => {
                let x2 = self.grind_subst_visit(subst, x, cache);
                if x2 == x { e } else { self.m.st().mk(E::Proj(s, i, x2)) }
            }
            E::MData(kv, x) => {
                let x2 = self.grind_subst_visit(subst, x, cache);
                if x2 == x { e } else { self.m.st().mdata(kv, x2) }
            }
            _ => e,
        };
        cache.insert(e, out);
        out
    }

    fn grind_match_const_app(&mut self, e: Expr) -> Option<(Expr, Name, SmallVec<[Expr; 8]>)> {
        let mut cur = self.cleanup_annotations(e);
        let mut rev_args: SmallVec<[Expr; 8]> = SmallVec::new();
        while let E::App(f, a) = self.m.st_ref().get(cur) {
            rev_args.push(a);
            cur = self.cleanup_annotations(f);
        }
        let E::Const(name, _) = self.m.st_ref().get(cur) else { return None };
        rev_args.reverse();
        Some((cur, name, rev_args))
    }
}

fn name_quick_cmp(names: &crate::name::Names, a: Name, b: Name) -> std::cmp::Ordering {
    names.lean_hash(a).cmp(&names.lean_hash(b)).then_with(|| name_quick_cmp_aux(names, a, b))
}

fn name_quick_cmp_aux(names: &crate::name::Names, a: Name, b: Name) -> std::cmp::Ordering {
    use std::cmp::Ordering::*;
    if a == b {
        return Equal;
    }
    if a.is_anon() {
        return Less;
    }
    if b.is_anon() {
        return Greater;
    }
    let last = match (names.part(a), names.part(b)) {
        (Part::Num(x), Part::Num(y)) => x.cmp(&y),
        (Part::Num(_), Part::Str(_)) => Less,
        (Part::Str(_), Part::Num(_)) => Greater,
        (Part::Str(x), Part::Str(y)) => names.sym_str(x).cmp(names.sym_str(y)),
    };
    last.then_with(|| name_quick_cmp_aux(names, names.prefix(a), names.prefix(b)))
}

// --- Exact JSON serialization matching `LeapMeta.lean` (`levelJson`, `exprJson`, `headJson`), whose objects have their
// fields in alphabetical order (`Json.mkObj`) ---

fn level_to_grind_json(st: &crate::env::Store, l: Level) -> Value {
    match st.lv.get(l) {
        LNode::Zero => Value::String("zero".to_string()),
        LNode::Succ(a) => json!({ "succ": level_to_grind_json(st, a) }),
        LNode::Max(a, b) => json!({ "max": [level_to_grind_json(st, a), level_to_grind_json(st, b)] }),
        LNode::IMax(a, b) => json!({ "imax": [level_to_grind_json(st, a), level_to_grind_json(st, b)] }),
        LNode::Param(n) => json!({ "param": crate::record::name_json(&st.names, n) }),
        LNode::MVar(_) => json!({ "mvar": Value::Null }),
    }
}

fn bi_to_str(bi: BI) -> &'static str {
    match bi {
        BI::Default => "default",
        BI::Implicit => "implicit",
        BI::StrictImplicit => "strictImplicit",
        BI::Inst => "instImplicit",
    }
}

fn expr_to_grind_json(st: &crate::env::Store, e: Expr) -> Value {
    match st.get(e) {
        E::BVar(i) => json!({ "bvar": i }),
        E::Sort(u) => json!({ "sort": level_to_grind_json(st, u) }),
        E::Const(n, us) => {
            let ls: Vec<Value> = st.lv.list_get(us).iter().map(|&u| level_to_grind_json(st, u)).collect();
            json!({ "const": crate::record::name_json(&st.names, n), "us": ls })
        }
        E::App(f, a) => json!({ "app": [expr_to_grind_json(st, f), expr_to_grind_json(st, a)] }),
        E::Lam(_, bi, t, b) => json!({ "lam": [expr_to_grind_json(st, t), expr_to_grind_json(st, b), bi_to_str(bi)] }),
        E::Pi(_, bi, t, b) => json!({ "forallE": [expr_to_grind_json(st, t), expr_to_grind_json(st, b), bi_to_str(bi)] }),
        E::Let(_, t, v, b, _) => json!({ "letE": [expr_to_grind_json(st, t), expr_to_grind_json(st, v), expr_to_grind_json(st, b)] }),
        E::Nat(k) => json!({ "natVal": k.to_string() }),
        E::BigNat(i) => json!({ "natVal": st.ex.bignats[i as usize].to_string() }),
        E::Str(s) => json!({ "strVal": st.ex.strs[s as usize].as_ref() }),
        E::ByteArray(i) => json!({ "bytesVal": st.ex.byte_arrays[i as usize].as_ref() }),
        E::MData(kv, inner) => {
            let data: Vec<Value> = st.kv_entries(kv).iter().map(|(k, v)| {
                let vj = match v {
                    KVal::Str(s) => json!({ "string": s.as_ref() }),
                    KVal::Bool(b) => json!({ "bool": b }),
                    KVal::Name(n) => json!({ "name": crate::record::name_json(&st.names, *n) }),
                    KVal::Nat(n) => json!({ "nat": n.to_string() }),
                    KVal::Int(n) => json!({ "int": n.to_string() }),
                    KVal::Syntax(_) => json!({ "syntax": Value::Null }),
                };
                json!([crate::record::name_json(&st.names, *k), vj])
            }).collect();
            json!({ "data": data, "mdata": expr_to_grind_json(st, inner) })
        }
        E::Proj(s, i, inner) => {
            let idx = i.small().unwrap_or(0);
            json!({ "proj": [crate::record::name_json(&st.names, s), idx, expr_to_grind_json(st, inner)] })
        }
        E::FVar(_) => json!({ "fvar": Value::Null }),
        E::MVar(_) => json!({ "mvar": Value::Null }),
    }
}

fn head_to_grind_json(names: &crate::name::Names, h: &HeadIndex) -> Value {
    match h {
        HeadIndex::Const(n) => json!({ "const": crate::record::name_json(names, *n) }),
        HeadIndex::Proj(s, i) => json!({ "proj": [crate::record::name_json(names, *s), i] }),
        HeadIndex::LitNat(k) => json!({ "lit": k.to_string() }),
        HeadIndex::LitStr(s) => json!({ "lit": s.as_ref() }),
        HeadIndex::LitBytes(bs) => json!({ "litBytes": bs.as_ref() }),
        HeadIndex::FVar(_) => Value::String("fvar".to_string()),
        HeadIndex::MVar(_) => Value::String("mvar".to_string()),
        HeadIndex::Sort => Value::String("sort".to_string()),
        HeadIndex::Lam => Value::String("lam".to_string()),
        HeadIndex::ForallE => Value::String("forallE".to_string()),
    }
}
