//! The term-level interface to the checking engine, and declaration checking.
use crate::{
    declaration::{Declaration, Safety, Signature},
    env::*,
    error::{Error, KernelException, LocalContext},
    nbe::{Engine, Store},
    term::*,
};
pub(crate) type Result<T> = std::result::Result<T, crate::error::Error>;

/// Check a definition, theorem, opaque constant or axiom: its type is a type
/// (a proposition for a theorem) and its value, if any, has that type. The
/// term storage and the store are handed back with the verdict. Its spellings
/// resolve in `context`, the one captured when it was declared: a panic for
/// [`crate::synthetic::Context::LIVE`], which a check of a job never uses. A check that reaches a binary Nat
/// operation without a native verdict in `store` stops; the operation's verdict is recorded and the declaration
/// checked again from the start.
pub(crate) fn check_declaration(
    mut t: Terms,
    env: &Environment,
    context: &crate::synthetic::Context,
    mut store: Store,
    d: &Decl,
    value: Option<Expr>,
    theorem: bool,
    limits: crate::limits::Limits,
) -> (Terms, Store, Result<()>) {
    assert!(!context.live(), "a declaration checks in the context captured when it was declared");
    let (r, remaining) = loop {
        let frozen = t.frozen();
        let mut en = Engine::new(
            t,
            Some(&frozen),
            env,
            context,
            store,
            d.params.clone(),
            d.unsafe_,
            d.partial,
        );
        en.native_on_demand();
        en.limit_recursion(limits.max_rec_depth());
        en.budget = crate::limits::Budget::from(limits);
        let r = check_typed(&mut en, d, value, theorem);
        let r = en.budget.finish(r);
        let wanted = en.wanted();
        let remaining = en.budget.remaining();
        (t, store) = en.into_parts();
        match wanted {
            Some(op) => {
                crate::native::authorized(&mut t, env, context, store.verdicts(), op);
            }
            None => break (r, remaining),
        }
    };
    let r = match r {
        Ok(()) => Ok(()),
        Err(error) => {
            let mut error = declaration_error(error, &t, d, value);
            error.set_remaining_heartbeats(remaining);
            error.attach(&mut t, env);
            Err(error)
        }
    };
    (t, store, r)
}

#[cold]
fn declaration_error(error: Error, terms: &Terms, d: &Decl, value: Option<Expr>) -> Error {
    if !error.is_unknown_local() {
        return error;
    }
    let expr = if terms.has_free_at(d.ty) {
        d.ty
    } else {
        value.unwrap_or(d.ty)
    };
    Error::structured(
        KernelException::DeclHasFVars { name: d.name, expr },
        "unknown local",
    )
}

/// `check_declaration` on an engine under the declaration's parameters.
fn check_typed(en: &mut Engine<'_>, d: &Decl, value: Option<Expr>, theorem: bool) -> Result<()> {
    let level = en
        .check_decl_type(d.ty)
        .map_err(|error| en.type_expected(error, d.ty, "type expected"))?;
    if theorem && !en.is_level_zero(level) {
        return Err(Error::structured(
            KernelException::ThmTypeIsNotProp {
                name: d.name,
                ty: d.ty,
            },
            "theorem type is not a proposition",
        ));
    }
    if let Some(value) = value {
        let ok = match en.check_decl_value(value, d.ty) {
            Ok(true) => return Ok(()),
            Ok(false) => false,
            Err(error @ Error::Unsupported(_)) => return Err(error),
            Err(error) => {
                // Re-run via standard path for exact structured diagnostic with source binders.
                let vt = en.infer_term(true, value)?;
                let ty = en.eval_term(d.ty)?;
                if !en.types_agree(vt, ty)? {
                    false
                } else {
                    return Err(error);
                }
            }
        };
        if !ok {
            let vt = en.infer_term(true, value)?;
            let given_type = en.read_back(vt)?;
            let signature = Signature {
                name: d.name,
                params: d.params.clone(),
                ty: d.ty,
            };
            let declaration = if theorem {
                Declaration::Theorem { signature, value }
            } else if let Kind::Definition { hints, .. } = d.kind {
                Declaration::Definition {
                    signature,
                    value,
                    hints,
                    safety: if d.partial {
                        Safety::Partial
                    } else if d.unsafe_ {
                        Safety::Unsafe
                    } else {
                        Safety::Safe
                    },
                }
            } else {
                Declaration::Opaque {
                    signature,
                    value,
                    unsafe_: d.unsafe_,
                }
            };
            return Err(Error::structured(
                KernelException::DeclTypeMismatch {
                    declaration,
                    given_type,
                },
                "value does not have the declared type",
            ));
        }
    }
    Ok(())
}

/// Type checking on terms, for checking inductive types, quotients and
/// reserved declarations. Locals are `Node::Free` indices into the engine's
/// locals.
pub(crate) struct Checker<'a> {
    pub en: Engine<'a>,
    /// The environment's canonical type annotation gadgets, found on first use.
    pub(crate) gadgets: Option<crate::inductive::Gadgets>,
    #[cfg(test)]
    pub(crate) reductions: usize,
    #[cfg(test)]
    pub(crate) certifications: usize,
}
impl<'a> Checker<'a> {
    /// A checker with no locals, owning the term storage `t` and keeping its
    /// values in `store`, which may hold values of earlier checkers over the
    /// same terms.
    /// A checker resolving spellings in `context` (in `env` without one).
    pub(crate) fn new(t: Terms, env: &'a Environment, context: &'a crate::synthetic::Context, store: Store, params: Vec<Name>) -> Self {
        Self::with_safety(t, env, context, store, params, false)
    }

    pub(crate) fn with_safety(
        t: Terms,
        env: &'a Environment,
        context: &'a crate::synthetic::Context,
        mut store: Store,
        params: Vec<Name>,
        unsafe_: bool,
    ) -> Self {
        store.new_local_context();
        Self {
            en: Engine::new(t, None, env, context, store, params, unsafe_, false),
            gadgets: None,
            #[cfg(test)]
            reductions: 0,
            #[cfg(test)]
            certifications: 0,
        }
    }
    /// A checker that continues the local context of an earlier checker over
    /// the same store, with that checker's locals and binders: as one checker
    /// spanning both would, it gives each local the value it had there. No
    /// checker may have been made over the store in between.
    pub(crate) fn continuing(
        t: Terms,
        env: &'a Environment,
        context: &'a crate::synthetic::Context,
        store: Store,
        params: Vec<Name>,
        unsafe_: bool,
        locals: Vec<(Expr, Option<Expr>)>,
        local_binders: Vec<(u32, Expr)>,
    ) -> Self {
        let mut ck = Self {
            en: Engine::new(t, None, env, context, store, params, unsafe_, false),
            gadgets: None,
            #[cfg(test)]
            reductions: 0,
            #[cfg(test)]
            certifications: 0,
        };
        ck.en.initialize_locals(locals);
        ck.en.local_binders = local_binders;
        ck
    }
    /// The term storage and the store, handed back to their owner.
    pub(crate) fn into_parts(self) -> (Terms, Store) {
        self.en.into_parts()
    }
    #[cfg(test)]
    pub(crate) fn show(&self, e: Expr, depth: usize) -> String {
        if depth == 0 {
            return format!("#{e}");
        }
        let sub = |e| self.show(e, depth - 1);
        match self.en.t.unpack(e) {
            Node::Bound(i) => format!("b{i}"),
            Node::Free(i) => format!("x{i}"),
            Node::Sort(l) => format!("Sort({:?})", self.en.t.u.levels[l as usize]),
            Node::Const(n, us) => format!("{}.{us:?}", self.en.env.names()[n as usize]),
            Node::App(f, a) => format!("({} {})", sub(f), sub(a)),
            Node::Pi(a, b) => format!("(Pi {} {})", sub(a), sub(b)),
            Node::Lam(a, b) => format!("(fun {} {})", sub(a), sub(b)),
            Node::Let(a, v, b) => format!("(let {} := {}; {})", sub(a), sub(v), sub(b)),
            Node::Proj(n, i, a) => format!("{}.{}({})", self.en.env.names()[n as usize], i, sub(a)),
            Node::Nat(n) => n.to_string(),
            Node::Str(s) => format!("{s:?}"),
        }
    }
    fn local_context(&self) -> LocalContext {
        self.en.diagnostic_context()
    }
    /// Register an internal local, or a local opened from the given source binder.
    pub(crate) fn local(&mut self, ty: Expr, val: Option<Expr>, binder: Option<Expr>) -> Expr {
        let i = self.en.push_local(ty, val);
        if let Some(binder) = binder {
            self.en.local_binders.push((i, binder));
        }
        self.en.t.node(Node::Free(i))
    }
    /// Fully infer the annotation in the current context before adding the local.
    pub(crate) fn checked_local(&mut self, ty: Expr, binder: Option<Expr>) -> Result<Expr> {
        self.en.infer_term(true, ty)?;
        Ok(self.local(ty, None, binder))
    }
    /// The annotation of local `v`.
    pub(crate) fn annotation(&self, v: Expr) -> Expr {
        self.en.locals()[self.free(v) as usize].0
    }
    /// The index of local `v`.
    fn free(&self, v: Expr) -> u32 {
        match self.en.t.view_node(v) {
            NodeView::Free(i) => i,
            _ => unreachable!(),
        }
    }
    /// Whether the locals `vars` have consecutive indices.
    fn consecutive(&self, vars: &[Expr]) -> bool {
        let mut i = 1;
        while i < vars.len() {
            if self.free(vars[i]) != self.free(vars[i - 1]) + 1 {
                return false;
            }
            i += 1;
        }
        true
    }
    pub(crate) fn bind(&mut self, vars: &[Expr], mut body: Expr, lambda: bool) -> Expr {
        // Consecutive locals are abstracted in one pass over the body, and
        // each binder type over the locals before it.
        if let (Some(&first), Some(&last)) = (vars.first(), vars.last())
            && self.consecutive(vars)
        {
            let lo = self.free(first);
            body = self.en.t.abstract_range(body, lo, self.free(last));
            for i in (lo..lo + vars.len() as u32).rev() {
                let ty = self.en.locals()[i as usize].0;
                let ty = if i > lo {
                    self.en.t.abstract_range(ty, lo, i - 1)
                } else {
                    ty
                };
                body = self.en.t.node(if lambda {
                    Node::Lam(ty, body)
                } else {
                    Node::Pi(ty, body)
                });
            }
            return body;
        }
        for &v in vars.iter().rev() {
            let NodeView::Free(i) = self.en.t.view_node(v) else {
                unreachable!()
            };
            body = self.en.t.abstract_free(body, i, 0);
            let ty = self.en.locals()[i as usize].0;
            body = self.en.t.node(if lambda {
                Node::Lam(ty, body)
            } else {
                Node::Pi(ty, body)
            });
        }
        body
    }
    /// Walk the Π binders of `e` while `next` gives a value for each: it
    /// gets the binder's position, its domain with the earlier binders
    /// replaced by their values, and its source node. The values, and the rest of `e` with them
    /// replaced. Each part of `e` is instantiated once.
    pub(crate) fn telescope(
        &mut self,
        e: Expr,
        mut next: impl FnMut(&mut Self, usize, Expr, Expr) -> Result<Option<Expr>>,
    ) -> Result<(Vec<Expr>, Expr)> {
        let mut values = Vec::new();
        let mut body = e;
        while let NodeView::Pi(a, b) = self.en.t.view_node(body) {
            let domain = self.en.t.subst_many(a, &values);
            let Some(v) = next(self, values.len(), domain, body)? else {
                break;
            };
            values.push(v);
            body = b;
        }
        let rest = self.en.t.subst_many(body, &values);
        Ok((values, rest))
    }
    /// The universe level of `e`'s type, which must be a sort.
    pub(crate) fn infer_sort(&mut self, e: Expr, check: bool) -> Result<Level> {
        let en = &mut self.en;
        let ty = en.infer_term(check, e)?;
        let l = en.level_of_sort(ty).map_err(|error| {
            en.type_expected(
                error,
                e,
                format!("sort expected as the type of expression {e}"),
            )
        })?;
        Ok(en.export_level(l))
    }
    /// The level of the sort that the type `e` reduces to: its certified weak
    /// head normal form must be a literal `Sort`, as in Lean's `ensure_sort`.
    pub(crate) fn ensure_sort(&mut self, e: Expr) -> Result<Level> {
        let w = self.whnf(e)?;
        if let NodeView::Sort(l) = self.en.t.view_node(w) {
            Ok(l)
        } else {
            let lctx = self.local_context();
            Err(Error::structured(
                KernelException::TypeExpected { lctx, expr: e },
                format!("type expected at expression {e}"),
            ))
        }
    }
    /// The source node, domain and body (with loose bound variable 0) of a function type.
    pub(crate) fn pi(&mut self, e: Expr) -> Result<(Expr, Expr, Expr)> {
        let w = self.whnf(e)?;
        if let NodeView::Pi(a, b) = self.en.t.view_node(w) {
            Ok((w, a, b))
        } else {
            let lctx = self.local_context();
            Err(Error::structured(
                KernelException::FunExpected { lctx, expr: e },
                format!("function type expected at expression {e}"),
            ))
        }
    }
    /// Whether `e`'s type is `Prop`.
    pub(crate) fn is_prop(&mut self, e: Expr) -> Result<bool> {
        let en = &mut self.en;
        let ty = en.infer_term(false, e)?;
        en.is_sort_zero(ty)
    }
    pub(crate) fn infer(&mut self, e: Expr, check: bool) -> Result<Expr> {
        let en = &mut self.en;
        let ty = en.infer_term(check, e)?;
        en.read_back(ty)
    }
    /// The weak head normal form of the type `e`, certified by `certify`.
    pub(crate) fn whnf(&mut self, e: Expr) -> Result<Expr> {
        let w = self.reduce(e)?;
        self.certify(e, w)?;
        Ok(w)
    }
    /// The weak head normal form of `e`, read back without a certificate.
    pub(crate) fn reduce(&mut self, e: Expr) -> Result<Expr> {
        #[cfg(test)]
        {
            self.reductions += 1;
        }
        if self.is_whnf(e) {
            return Ok(e);
        }
        let en = &mut self.en;
        let v = en.eval_term(e)?;
        let w = en.weak_head(v)?;
        en.read_back(w)
    }
    /// Check that a weak head reduct `w` of the type `e` is a type that
    /// converts with it.
    pub(crate) fn certify(&mut self, e: Expr, w: Expr) -> Result<()> {
        if w == e {
            return Ok(());
        }
        #[cfg(test)]
        {
            self.certifications += 1;
        }
        self.infer_sort(e, true)?;
        self.infer_sort(w, true)?;
        if !self.defeq(e, w)? {
            return Err("weak head reduct does not convert with the type it was reduced from".into());
        }
        Ok(())
    }
    /// Whether `e` is syntactically in weak head normal form: a binder, sort
    /// or literal, or an application of a constant that neither unfolds nor
    /// eliminates, or of a local without a value.
    fn is_whnf(&self, e: Expr) -> bool {
        match self.en.t.view_node(e) {
            NodeView::Pi(..) | NodeView::Lam(..) | NodeView::Sort(_) | NodeView::Nat | NodeView::Str => true,
            NodeView::App(..) | NodeView::Const(..) | NodeView::Free(_) => {
                let (head, _) = self.en.t.head_arity(e);
                match self.en.t.view_node(head) {
                    NodeView::Const(n, _) => matches!(
                        self.en.env.decls().get(&n).map(|d| &d.kind),
                        Some(
                            Kind::Inductive { .. }
                                | Kind::Constructor { .. }
                                | Kind::Axiom
                                | Kind::Opaque
                        )
                    ),
                    NodeView::Free(i) => self
                        .en
                        .locals()
                        .get(i as usize)
                        .is_some_and(|(_, v)| v.is_none()),
                    _ => false,
                }
            }
            _ => false,
        }
    }
    #[cfg(test)]
    pub(crate) fn check_type(&mut self, e: Expr, expected: Expr) -> Result<bool> {
        let en = &mut self.en;
        let actual = en.infer_term(true, e)?;
        let expected = en.eval_term(expected)?;
        en.types_agree(actual, expected)
    }
    pub(crate) fn defeq(&mut self, a: Expr, b: Expr) -> Result<bool> {
        let en = &mut self.en;
        let a = en.eval_term(a)?;
        let b = en.eval_term(b)?;
        en.types_agree(a, b)
    }
    pub(crate) fn named_const(&mut self, n: &str, us: &[Level]) -> Result<Expr> {
        let n = crate::synthetic::require(self.en.env, self.en.context, n)?;
        self.en.env.get(n)?;
        Ok(self.en.t.constant(n, us))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigUint;
    use num_traits::Zero;

    fn axiom(env: &mut Environment, name: &str, ty: Expr) -> Name {
        let name = env.name(name);
        env.insert(Decl {
            name,
            params: vec![],
            ty,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        name
    }

    #[test]
    fn proposition_families_require_their_full_arity_and_universe() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let one = t.succ(0);
        let sort_one = t.node(Node::Sort(one));
        let nat_name = env.name("Nat");
        env.insert(Decl {
            name: nat_name,
            params: vec![],
            ty: sort_one,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let nat = t.constant(nat_name, &[]);
        let z_name = env.name("z");
        env.insert(Decl {
            name: z_name,
            params: vec![],
            ty: nat,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let z = t.constant(z_name, &[]);
        let u_name = env.name("u");
        let u = t.level(Univ::Param(u_name));
        let sort_u = t.node(Node::Sort(u));
        let family_type = t.node(Node::Pi(nat, sort_u));
        let family_name = env.name("P");
        env.insert(Decl {
            name: family_name,
            params: vec![u_name],
            ty: family_type,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let prop_family = t.constant(family_name, &[0]);
        let data_family = t.constant(family_name, &[one]);
        let proposition = t.app(prop_family, z);
        let data_type = t.app(data_family, z);
        let overapplied = t.app(proposition, z);
        let mut checker = Checker::new(t, &env, &crate::synthetic::Context::LIVE, crate::nbe::Store::default(), vec![]);
        assert!(!checker.is_prop(prop_family).unwrap());
        assert!(checker.is_prop(proposition).unwrap());
        assert!(!checker.is_prop(data_type).unwrap());
        assert!(checker.is_prop(overapplied).is_err());
    }
    #[test]
    fn and_recursor_can_discard_its_proof_fields() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let prop = t.node(Node::Sort(0));
        let one = t.succ(0);
        let type_ = t.node(Node::Sort(one));
        let nat = axiom(&mut env, "Nat", type_);
        let nat = t.constant(nat, &[]);
        let p = axiom(&mut env, "P", prop);
        let p = t.constant(p, &[]);
        let q = axiom(&mut env, "Q", prop);
        let q = t.constant(q, &[]);
        let both = env.name("And");
        let ctor = env.name("And.intro");
        let rec = env.name("And.rec");
        let both_expr = t.constant(both, &[]);
        env.insert(Decl {
            name: both,
            params: vec![],
            ty: prop,
            kind: Kind::Inductive {
                params: 0,
                indices: 0,
                ctors: vec![ctor],
                recursive: false,
                reflexive: false,
                nested: 0,
                all: vec![both],
                result: 0,
                index: 0,
            },
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let tail = t.node(Node::Pi(q, both_expr));
        let ctor_type = t.node(Node::Pi(p, tail));
        env.insert(Decl {
            name: ctor,
            params: vec![],
            ty: ctor_type,
            kind: Kind::Constructor {
                induct: both,
                params: 0,
                fields: 2,
            },
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let h = axiom(&mut env, "h", both_expr);
        let h = t.constant(h, &[]);
        let mut ck = Checker::new(t, &env, &crate::synthetic::Context::LIVE, crate::nbe::Store::default(), vec![]);
        let motive_type = ck.en.t.node(Node::Pi(both_expr, type_));
        let motive = ck.local(motive_type, None, None);
        let x = ck.local(p, None, None);
        let y = ck.local(q, None, None);
        let cf = ck.en.t.constant(ctor, &[]);
        let constructed = ck.en.t.apps(cf, &[x, y]);
        let result = ck.en.t.app(motive, constructed);
        let minor_type = ck.bind(&[x, y], result, false);
        let minor = ck.local(minor_type, None, None);
        let major = ck.local(both_expr, None, None);
        let result = ck.en.t.app(motive, major);
        let rec_type = ck.bind(&[motive, minor, major], result, false);
        let rhs = ck.en.t.apps(minor, &[x, y]);
        let rhs = ck.bind(&[motive, minor, x, y], rhs, true);
        let (mut t, _) = ck.into_parts();
        env.insert(Decl {
            name: rec,
            params: vec![],
            ty: rec_type,
            kind: Kind::Recursor {
                params: 0,
                indices: 0,
                motives: 1,
                minors: 1,
                rules: vec![Rule {
                    ctor,
                    nfields: 2,
                    rhs,
                }],
                k: false,
                induct: both,
            },
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let motive = t.node(Node::Lam(both_expr, nat));
        let zero = t.node(Node::Nat(BigUint::zero().into()));
        let tail = t.node(Node::Lam(q, zero));
        let minor = t.node(Node::Lam(p, tail));
        let rf = t.constant(rec, &[]);
        let call = t.apps(rf, &[motive, minor, h]);
        let mut ck = Checker::new(t, &env, &crate::synthetic::Context::LIVE, crate::nbe::Store::default(), vec![]);
        let ty = ck.infer(call, true).unwrap();
        assert!(ck.defeq(ty, nat).unwrap());
        assert!(ck.defeq(call, zero).unwrap());
    }

    #[test]
    fn function_eta_checks_the_domain_even_when_results_are_proofs() {
        let mut terms = Terms::new();
        let mut env = Environment::new();
        let prop = terms.node(Node::Sort(0));
        let p = axiom(&mut env, "p", prop);
        let q = axiom(&mut env, "q", prop);
        let p = terms.constant(p, &[]);
        let q = terms.constant(q, &[]);
        let h = axiom(&mut env, "h", p);
        let h = terms.constant(h, &[]);
        let function_type = terms.node(Node::Pi(q, p));
        let g = axiom(&mut env, "g", function_type);
        let g = terms.constant(g, &[]);
        let lambda = terms.node(Node::Lam(p, h));
        let mut checker = Checker::new(terms, &env, &crate::synthetic::Context::LIVE, crate::nbe::Store::default(), vec![]);
        checker.infer(lambda, true).unwrap();
        assert!(!checker.defeq(lambda, g).unwrap());
    }

    #[test]
    fn checker_context_distinguishes_source_openings_from_internal_locals() {
        use crate::{env::Environment, nbe::Store, term::Terms};
        let environment = Environment::new();
        let mut ck = Checker::new(Terms::new(), &environment, &crate::synthetic::Context::LIVE, Store::default(), vec![]);
        let prop = ck.en.t.node(Node::Sort(0));
        let one = ck.en.t.succ(0);
        let ty = ck.en.t.node(Node::Sort(one));
        ck.local(ty, None, None);
        let binder = ck.en.t.node(Node::Pi(ty, ty));
        let (locals, _) = ck.telescope(binder, |ck, _, domain, source| {
            Ok(Some(ck.local(domain, None, Some(source))))
        }).unwrap();
        let bad = ck.en.t.app(prop, locals[0]);
        let error = ck.infer(bad, true).unwrap_err();
        let KernelException::FunExpected { lctx, .. } = error.exception() else {
            panic!("{error:?}")
        };
        assert_eq!(lctx.locals.len(), 2);
        assert_eq!(lctx.locals[0].binder, None);
        assert_eq!(lctx.locals[1].binder, Some(binder));
    }

    #[test]
    fn check_typed_rejects_diagnostic_failure_without_fallback_accept() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let prop = t.node(Node::Sort(0));
        let one = t.succ(0);
        let type0 = t.node(Node::Sort(one));
        let name = env.str_name(0, "BadDef");
        // Value `Prop Prop` fails with FunExpected during check_decl_value;
        // check_typed must return Err with the structured diagnostic.
        let bad_val = t.app(prop, prop);
        let d = Decl {
            name,
            params: vec![],
            ty: type0,
            kind: Kind::Definition { value: bad_val, hints: Hints::Abbrev },
            unsafe_: false,
            partial: false,
            identity: None,
        };
        let mut ck = Checker::new(t, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![]);
        let err = check_typed(&mut ck.en, &d, Some(bad_val), false).unwrap_err();
        assert!(matches!(err.exception(), KernelException::FunExpected { .. }), "{err:?}");
    }

}
