//! Lean's `Kernel.whnf`, `Kernel.isDefEq` and `Kernel.check`: reduction, conversion and type inference of terms in a
//! local context, outside any declaration. A query term carries its local context as its first `n` λ/let binders;
//! let values stay definitions of their locals. The context is not type checked, as in Lean; inference checks the
//! term itself, and a refusal is the kernel's structured exception.
use super::Input;
use crate::check::{Checker, Result};
use crate::expr_ast::Node;
use crate::nbe::Store;
use crate::term::{Expr, Name};
use rustc_hash::FxHashSet;

/// A query: Lean's `Kernel.whnf`, `Kernel.check` or `Kernel.isDefEq`.
#[derive(Clone, Copy)]
enum Query {
    Whnf(Expr),
    Infer(Expr),
    DefEq(Expr, Expr),
}

/// A query's answer: a term, or whether two terms are definitionally equal.
enum Answer {
    Term(Expr),
    DefEq(bool),
}

impl Input {
    /// The weak head normal form of `e` under its first `n` binders, closed over them again as λs, with universe
    /// parameters `params`. Queued checks are finished first.
    pub fn whnf_under(&mut self, params: Vec<Name>, e: Expr, n: usize) -> Result<Expr> {
        match self.query(params, Query::Whnf(e), n)? {
            Answer::Term(w) => Ok(w),
            Answer::DefEq(_) => unreachable!("a reduction answers a term"),
        }
    }
    /// The type of `e` under its first `n` binders, inferred with full checking and closed over them again as Πs,
    /// with universe parameters `params`. Queued checks are finished first; a refusal carries the kernel's
    /// structured exception.
    pub fn infer_under(&mut self, params: Vec<Name>, e: Expr, n: usize) -> Result<Expr> {
        match self.query(params, Query::Infer(e), n)? {
            Answer::Term(ty) => Ok(ty),
            Answer::DefEq(_) => unreachable!("an inference answers a term"),
        }
    }
    /// Whether `a` and `b` are definitionally equal under their first `n` binders, which must be the same local
    /// context, with universe parameters `params`. Queued checks are finished first.
    pub fn is_def_eq_under(&mut self, params: Vec<Name>, a: Expr, b: Expr, n: usize) -> Result<bool> {
        match self.query(params, Query::DefEq(a, b), n)? {
            Answer::DefEq(equal) => Ok(equal),
            Answer::Term(_) => unreachable!("a conversion answers whether it holds"),
        }
    }
    /// `query` under the first `n` binders of its terms, from the native verdicts the input knows. A query that
    /// reaches a binary Nat operation without a native verdict stops; the operation's verdict is recorded and the
    /// query asked again.
    fn query(&mut self, params: Vec<Name>, query: Query, n: usize) -> Result<Answer> {
        self.flush()?;
        match query {
            Query::Whnf(e) | Query::Infer(e) => self.check_string_literals(e)?,
            Query::DefEq(a, b) => {
                self.check_string_literals(a)?;
                self.check_string_literals(b)?;
            }
        }
        let known = self.live_known();
        let mut store = Store::with_verdicts(known, self.pooled_verdicts(known));
        loop {
            let mut ck = Checker::new(std::mem::take(&mut self.t), &self.env, &crate::synthetic::Context::LIVE, store, params.clone());
            ck.en.native_on_demand();
            let r = answer(&mut ck, query, n);
            let wanted = ck.en.wanted();
            (self.t, store) = ck.into_parts();
            match wanted {
                Some(op) => {
                    crate::native::authorized(&mut self.t, &self.env, &crate::synthetic::Context::LIVE, store.verdicts(), op);
                }
                None => return r,
            }
        }
    }
}

/// The answer to `query` under the first `n` binders of its terms.
fn answer(ck: &mut Checker<'_>, query: Query, n: usize) -> Result<Answer> {
    match query {
        Query::Whnf(e) => {
            let (locals, bodies) = open(ck, &[e], n)?;
            let w = ck.reduce(bodies[0])?;
            check_levels(ck, w)?;
            Ok(Answer::Term(if locals.is_empty() { w } else { ck.bind(&locals, w, true) }))
        }
        Query::Infer(e) => {
            let (locals, bodies) = open(ck, &[e], n)?;
            let ty = ck.infer(bodies[0], true)?;
            check_levels(ck, ty)?;
            Ok(Answer::Term(if locals.is_empty() { ty } else { ck.bind(&locals, ty, false) }))
        }
        Query::DefEq(a, b) => {
            let (_, bodies) = open(ck, &[a, b], n)?;
            Ok(Answer::DefEq(ck.defeq(bodies[0], bodies[1])?))
        }
    }
}

/// Open the first `n` binders of each term in `es` as the same locals, taken from the first term's binders.
fn open(ck: &mut Checker<'_>, es: &[Expr], n: usize) -> Result<(Vec<Expr>, Vec<Expr>)> {
    let mut locals: Vec<Expr> = Vec::new();
    let mut bodies = Vec::new();
    for (q, &e) in es.iter().enumerate() {
        let mut body = e;
        let mut i = 0;
        while i < n {
            body = match ck.en.t.nodes[body as usize] {
                Node::Lam(ty, b) => {
                    if q == 0 {
                        let ty = ck.en.t.subst_many(ty, &locals);
                        locals.push(ck.local(ty, None, None));
                    }
                    b
                }
                Node::Let(ty, v, b) => {
                    if q == 0 {
                        let ty = ck.en.t.subst_many(ty, &locals);
                        let v = ck.en.t.subst_many(v, &locals);
                        locals.push(ck.local(ty, Some(v), None));
                    }
                    b
                }
                _ => return Err(format!("query term {q} has fewer than {n} local binders").into()),
            };
            i += 1;
        }
        bodies.push(ck.en.t.subst_many(body, &locals));
    }
    Ok((locals, bodies))
}

/// Check that every universe level occurring in `root` is allowed under `ck`'s universe parameters.
fn check_levels(ck: &Checker<'_>, root: Expr) -> Result<()> {
    let t = &ck.en.t;
    let params = &ck.en.params;
    let mut seen = FxHashSet::default();
    let mut todo = vec![root];
    while let Some(expr) = todo.pop() {
        if !seen.insert(expr) {
            continue;
        }
        match &t.nodes[expr as usize] {
            Node::Sort(level) => {
                if !t.u.level_allowed(*level, params) {
                    return Err(crate::error::undefined_universe(ck.en.env, &t.u.levels, *level, params));
                }
            }
            Node::Const(_, levels) => {
                let ls = levels.as_slice();
                let mut i = 0;
                while i < ls.len() {
                    let level = ls[i];
                    if !t.u.level_allowed(level, params) {
                        return Err(crate::error::undefined_universe(ck.en.env, &t.u.levels, level, params));
                    }
                    i += 1;
                }
            }
            Node::Pi(a, b) | Node::Lam(a, b) | Node::App(a, b) => {
                todo.push(*a);
                todo.push(*b);
            }
            Node::Let(a, b, c) => {
                todo.push(*a);
                todo.push(*b);
                todo.push(*c);
            }
            Node::Proj(_, _, s) => {
                todo.push(*s);
            }
            Node::Bound(_) | Node::Free(_) | Node::Nat(_) | Node::Str(_) => {}
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::declaration::{Declaration, Safety, Signature};
    use crate::env::Hints;
    use std::num::NonZeroUsize;

    #[test]
    fn whnf_and_def_eq_in_a_local_context() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let name = input.env.str_name(0, "PropAlias");
        let one = input.t.succ(0);
        let type0 = input.t.node(Node::Sort(one));
        let prop = input.t.node(Node::Sort(0));
        input
            .declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty: type0 },
                value: prop,
                hints: Hints::Abbrev,
                safety: Safety::Safe,
            })
            .unwrap();
        let alias = input.t.constant(name, &[]);
        assert_eq!(input.whnf_under(vec![], alias, 0).unwrap(), prop);
        // `let x : Type := PropAlias; x` reduces to `Prop` under the let, closed over it as a λ.
        let x = input.t.node(Node::Bound(0));
        let under_let = input.t.node(Node::Let(type0, alias, x));
        let expected = input.t.node(Node::Lam(type0, prop));
        assert_eq!(input.whnf_under(vec![], under_let, 1).unwrap(), expected);
        // In `fun (y : Type) => _`, `y` converts with itself and not with `Prop`.
        let y = input.t.node(Node::Lam(type0, x));
        let p = input.t.node(Node::Lam(type0, prop));
        assert!(input.is_def_eq_under(vec![], y, y, 1).unwrap());
        assert!(!input.is_def_eq_under(vec![], y, p, 1).unwrap());
        assert!(input.whnf_under(vec![], alias, 1).is_err());
    }

    #[test]
    fn inference_in_a_local_context_returns_structured_exceptions() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let one = input.t.succ(0);
        let type0 = input.t.node(Node::Sort(one));
        let two = input.t.succ(one);
        let type1 = input.t.node(Node::Sort(two));
        // In `fun (y : Type) => y`, `y : Type`, closed over the local as `(y : Type) → Type`.
        let y = input.t.node(Node::Bound(0));
        let under = input.t.node(Node::Lam(type0, y));
        let expected = input.t.node(Node::Pi(type0, type0));
        assert_eq!(input.infer_under(vec![], under, 1).unwrap(), expected);
        assert_eq!(input.infer_under(vec![], type0, 0).unwrap(), type1);
        // With `axiom N : Type`, `fun (y : Type) => N.1 y` projects out of `Type`, which is not an application
        // of `N`: Lean's `invalidProj`.
        let name = input.env.str_name(0, "N");
        input
            .declare(Declaration::Axiom { signature: Signature { name, params: vec![], ty: type0 }, unsafe_: false })
            .unwrap();
        let proj = input.t.node(Node::Proj(name, 0, y));
        let bad = input.t.node(Node::Lam(type0, proj));
        let error = input.infer_under(vec![], bad, 1).unwrap_err();
        assert!(matches!(error.exception(), crate::error::KernelException::InvalidProj { .. }), "{error:?}");
    }

    #[test]
    fn whnf_and_infer_under_reject_out_of_scope_universe_params() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let u = input.env.str_name(0, "u");
        let lu = input.t.level(crate::level_ast::Univ::Param(u));
        let sort_u = input.t.node(Node::Sort(lu));
        let one = input.t.succ(0);
        let type0 = input.t.node(Node::Sort(one));
        // `Sort u` is rejected when `u` is not in `params`, accepted when `u` is in `params`.
        assert!(input.whnf_under(vec![], sort_u, 0).is_err());
        assert!(input.infer_under(vec![], sort_u, 0).is_err());
        assert_eq!(input.whnf_under(vec![u], sort_u, 0).unwrap(), sort_u);
        assert!(input.infer_under(vec![u], sort_u, 0).is_ok());
        // Under a binder (`n = 1`), `fun (_ : Type) => Sort u` is also rejected when `u` is out of scope.
        let under = input.t.node(Node::Lam(type0, sort_u));
        assert!(input.whnf_under(vec![], under, 1).is_err());
        assert!(input.infer_under(vec![], under, 1).is_err());
        assert!(input.whnf_under(vec![u], under, 1).is_ok());
        assert!(input.infer_under(vec![u], under, 1).is_ok());
    }
}
