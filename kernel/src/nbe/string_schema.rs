use super::Known;
use crate::{
    env::{Decl, Environment, Kind},
    term::*,
};

const SHAPE_BUDGET: u32 = 4096;

fn safe(env: &Environment, name: Option<Name>) -> Option<&Decl> {
    let d = env.decls().get(&name?)?;
    (!d.unsafe_ && !d.partial).then_some(d.as_ref())
}

fn structure<'a>(env: &'a Environment, d: &Decl, fields: usize) -> Option<&'a Decl> {
    let Kind::Inductive {
        params: 0,
        indices: 0,
        recursive: false,
        nested: 0,
        ctors,
        has_projections: true,
        has_eta: true,
        ..
    } = &d.kind
    else {
        return None;
    };
    if ctors.len() != 1 {
        return None;
    }
    let ctor = safe(env, Some(ctors[0]))?;
    let Kind::Constructor { induct, params: 0, fields: count } = ctor.kind else {
        return None;
    };
    (ctor.params.is_empty() && induct == d.name && count == fields).then_some(ctor)
}

pub(super) fn supported(t: &Terms, env: &Environment, k: Known) -> bool {
    string_shape(t, env, k).is_some() && byte_array(t, env, k)
}

fn string_shape(t: &Terms, env: &Environment, k: Known) -> Option<()> {
    let string = safe(env, k.string)?;
    let ctor = structure(env, string, 2)?;
    let char_ = safe(env, k.char_)?;
    let of_nat = safe(env, k.char_of_nat)?;
    let of_list = safe(env, k.string_of_list)?;
    let (list, nat, bytes) = (k.list?, k.nat?, k.byte_array?);
    let s = Syntax(t);
    let NodeView::Pi(first, rest) = t.view_node(ctor.ty) else {
        return None;
    };
    let NodeView::Pi(_, result) = t.view_node(rest) else {
        return None;
    };
    // The UTF-8 verifier checks the second field's dependent proposition.
    (s.type_one(string)
        && s.type_one(char_)
        && s.head(first, bytes)
        && s.head(result, string.name)
        && of_nat.params.is_empty()
        && s.pi(of_nat.ty, |a| s.head(a, nat), |b| s.head(b, char_.name))
        && of_list.params.is_empty()
        && s.pi(
            of_list.ty,
            |a| s.applied(a, list, char_.name),
            |b| s.head(b, string.name),
        )
        && of_list_shape(t, env, of_list))
    .then_some(())
}

pub(super) fn byte_array(t: &Terms, env: &Environment, k: Known) -> bool {
    byte_shape(t, env, k).is_some()
}

/// `String.ofList` is `fun data => C a₁ … aₖ` for a constructor `C`, its body
/// built only from `data`, constants at levels without parameters and
/// applications: one unfolding of an application stops at `C`.
fn of_list_shape(t: &Terms, env: &Environment, of_list: &Decl) -> bool {
    let Kind::Definition { value, .. } = of_list.kind else {
        return false;
    };
    let crate::term::NodeView::Lam(_, body) = t.view_node(value) else {
        return false;
    };
    let mut head = body;
    while let crate::term::NodeView::App(f, _) = t.view_node(head) {
        head = f;
    }
    let crate::term::NodeView::Const(c, _) = t.view_node(head) else {
        return false;
    };
    let Some(constructor) = env.decls().get(&c) else {
        return false;
    };
    if !matches!(constructor.kind, Kind::Constructor { .. }) {
        return false;
    }
    let mut budget = SHAPE_BUDGET;
    ground(t, body, &mut budget)
}

/// Built only from bound variable 0, constants at levels without parameters
/// and applications, within `budget` nodes and levels.
fn ground(t: &Terms, e: Expr, budget: &mut u32) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    match t.view_node(e) {
        crate::term::NodeView::Bound(i) => i == 0,
        crate::term::NodeView::Const(_, empty) => {
            if empty {
                return true;
            }
            let ls = t.const_universe_args(e);
            let mut i = 0;
            while i < ls.len() {
                if !closed_level(t, ls[i], budget) {
                    return false;
                }
                i += 1;
            }
            true
        }
        crate::term::NodeView::App(f, a) => ground(t, f, budget) && ground(t, a, budget),
        _ => false,
    }
}

/// A level without universe parameters, within `budget` nodes and levels.
fn closed_level(t: &Terms, l: Level, budget: &mut u32) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    match t.u.levels[l as usize] {
        Univ::Zero => true,
        Univ::Param(_) => false,
        Univ::Succ(a) => closed_level(t, a, budget),
        Univ::Max(a, b) => closed_level(t, a, budget) && closed_level(t, b, budget),
        Univ::IMax(a, b) => closed_level(t, a, budget) && closed_level(t, b, budget),
    }
}

fn byte_shape(t: &Terms, env: &Environment, k: Known) -> Option<()> {
    let nat = safe(env, k.nat)?;
    let zero = safe(env, k.nat_zero)?;
    let succ = safe(env, k.nat_succ)?;
    let list = safe(env, k.list)?;
    let nil = safe(env, k.list_nil)?;
    let cons = safe(env, k.list_cons)?;
    let byte = safe(env, k.uint8)?;
    let of_nat = safe(env, k.uint8_of_nat)?;
    let array = safe(env, k.array)?;
    let mk = safe(env, k.array_mk)?;
    let bytes = safe(env, k.byte_array)?;
    let ctor = structure(env, bytes, 1)?;
    let syntax = Syntax(t);
    let mono = |d: &Decl| d.params.is_empty();
    let type_one = |d: &Decl| mono(d) && syntax.sort(d.ty, |l| syntax.succ(l, |l| syntax.zero(l)));
    let list_type = |e, u, i| {
        syntax.app(
            e,
            |f| {
                syntax.constant(f, list.name, |ls| {
                    ls.len() == 1 && matches!(t.u.levels[ls[0] as usize], Univ::Param(p) if p == u)
                })
            },
            |a| syntax.bound(a, i),
        )
    };
    let poly = |d: &Decl| d.params.first().copied().filter(|_| d.params.len() == 1);
    let domain = |e, u| {
        syntax.sort(e, |l| {
            syntax.succ(l, |l| matches!(t.u.levels[l as usize], Univ::Param(p) if p == u))
        })
    };
    [
        type_one(nat),
        mono(zero) && syntax.head(zero.ty, nat.name),
        mono(succ) && syntax.pi(succ.ty, |a| syntax.head(a, nat.name), |b| syntax.head(b, nat.name)),
        type_one(byte),
        mono(of_nat) && syntax.pi(of_nat.ty, |a| syntax.head(a, nat.name), |b| syntax.head(b, byte.name)),
        type_one(bytes),
        Some(ctor.name) == k.byte_array_mk
            && syntax.pi(
                ctor.ty,
                |a| syntax.applied(a, array.name, byte.name),
                |b| syntax.head(b, bytes.name),
            ),
        poly(array).is_some_and(|u| syntax.pi(array.ty, |a| domain(a, u), |b| domain(b, u))),
        poly(mk).is_some_and(|u| {
            syntax.pi(
                mk.ty,
                |a| domain(a, u),
                |b| {
                    syntax.pi(
                        b,
                        |a| list_type(a, u, 0),
                        |b| {
                            syntax.app(
                                b,
                                |f| {
                                    syntax.constant(f, array.name, |ls| {
                                        ls.len() == 1 && matches!(t.u.levels[ls[0] as usize], Univ::Param(p) if p == u)
                                    })
                                },
                                |x| syntax.bound(x, 1),
                            )
                        },
                    )
                },
            )
        }),
        poly(list).is_some_and(|u| syntax.pi(list.ty, |a| domain(a, u), |b| domain(b, u))),
        poly(nil).is_some_and(|u| syntax.pi(nil.ty, |a| domain(a, u), |b| list_type(b, u, 0))),
        poly(cons).is_some_and(|u| {
            syntax.pi(
                cons.ty,
                |a| domain(a, u),
                |b| {
                    syntax.pi(
                        b,
                        |a| syntax.bound(a, 0),
                        |b| syntax.pi(b, |a| list_type(a, u, 1), |b| list_type(b, u, 2)),
                    )
                },
            )
        }),
    ]
    .into_iter()
    .all(|ok| ok)
    .then_some(())
}

struct Syntax<'a>(&'a Terms);
impl Syntax<'_> {
    fn type_one(&self, d: &Decl) -> bool {
        d.params.is_empty() && self.sort(d.ty, |l| self.succ(l, |l| self.zero(l)))
    }
    fn head(&self, e: Expr, n: Name) -> bool {
        self.constant(e, n, |ls| ls.is_empty())
    }
    fn applied(&self, e: Expr, n: Name, arg: Name) -> bool {
        self.app(
            e,
            |f| self.constant(f, n, |ls| ls.len() == 1 && self.zero(ls[0])),
            |a| self.head(a, arg),
        )
    }
    fn zero(&self, l: Level) -> bool {
        matches!(self.0.u.levels[l as usize], Univ::Zero)
    }
    fn succ(&self, l: Level, f: impl FnOnce(Level) -> bool) -> bool {
        matches!(self.0.u.levels[l as usize], Univ::Succ(a) if f(a))
    }
    fn sort(&self, e: Expr, f: impl FnOnce(Level) -> bool) -> bool {
        matches!(self.0.view_node(e), crate::term::NodeView::Sort(l) if f(l))
    }
    fn bound(&self, e: Expr, i: u32) -> bool {
        matches!(self.0.view_node(e), crate::term::NodeView::Bound(j) if i == j)
    }
    fn constant(&self, e: Expr, n: Name, f: impl FnOnce(&[Level]) -> bool) -> bool {
        match self.0.view_node(e) {
            crate::term::NodeView::Const(m, true) if m == n => f(&[]),
            crate::term::NodeView::Const(m, false) if m == n => f(&self.0.const_universe_args(e)),
            _ => false,
        }
    }
    fn pi(&self, e: Expr, a: impl FnOnce(Expr) -> bool, b: impl FnOnce(Expr) -> bool) -> bool {
        matches!(self.0.view_node(e), crate::term::NodeView::Pi(x, y) if a(x) && b(y))
    }
    fn app(&self, e: Expr, f: impl FnOnce(Expr) -> bool, a: impl FnOnce(Expr) -> bool) -> bool {
        matches!(self.0.view_node(e), crate::term::NodeView::App(x, y) if f(x) && a(y))
    }
}

#[cfg(test)]
include!("../../tests/unit/nbe/string_schema.rs");
