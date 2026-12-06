use super::Known;
use crate::{
    env::{Decl, Environment, Kind},
    term::*,
};
use std::sync::Arc;

const BINDINGS: usize = 10;
/// The nodes and levels a `String.ofList` body may span. Lean's spans a few
/// dozen; the bound keeps a shared body from being walked as a large tree.
const SHAPE_BUDGET: u32 = 4096;

pub(super) fn supported(t: &Terms, env: &Environment, known: Known) -> bool {
    let bindings = [
        known.string,
        known.string_of_list,
        known.char_,
        known.char_of_nat,
        known.list,
        known.list_nil,
        known.list_cons,
        known.nat,
        known.nat_zero,
        known.nat_succ,
    ]
    .map(|name| name.and_then(|n| env.decls().get(&n)));
    let decls = bindings.map(|d| d.map(Arc::as_ref));
    if !matches_schema(t, decls) {
        return false;
    }
    let of_list = decls[1];
    match of_list {
        Some(of_list) => of_list_shape(t, env, of_list),
        None => false,
    }
}

/// `String.ofList` is `fun data => C a₁ … aₖ` for a constructor `C`, its body
/// built only from `data`, constants at levels without parameters and
/// applications: one unfolding of an application stops at `C`.
fn of_list_shape(t: &Terms, env: &Environment, of_list: &Decl) -> bool {
    let Kind::Definition { value, .. } = of_list.kind else {
        return false;
    };
    let Node::Lam(_, body) = t.nodes[value as usize] else {
        return false;
    };
    let mut head = body;
    while let Node::App(f, _) = t.nodes[head as usize] {
        head = f;
    }
    let Node::Const(c, _) = &t.nodes[head as usize] else {
        return false;
    };
    let Some(constructor) = env.decls().get(c) else {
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
    match &t.nodes[e as usize] {
        Node::Bound(i) => *i == 0,
        Node::Const(_, ls) => {
            let ls: &[Level] = ls.as_ref();
            let mut i = 0;
            while i < ls.len() {
                if !closed_level(t, ls[i], budget) {
                    return false;
                }
                i += 1;
            }
            true
        }
        Node::App(f, a) => {
            let (f, a) = (*f, *a);
            ground(t, f, budget) && ground(t, a, budget)
        }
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

fn matches_schema(t: &Terms, bindings: [Option<&Decl>; BINDINGS]) -> bool {
    let [string, of_list, char_, of_nat, list, nil, cons, nat, zero, succ] = bindings;
    let Some(string) = string else {
        return false;
    };
    let Some(of_list) = of_list else {
        return false;
    };
    let Some(char_) = char_ else {
        return false;
    };
    let Some(of_nat) = of_nat else {
        return false;
    };
    let Some(list) = list else {
        return false;
    };
    let Some(nil) = nil else {
        return false;
    };
    let Some(cons) = cons else {
        return false;
    };
    let Some(nat) = nat else {
        return false;
    };
    let Some(zero) = zero else {
        return false;
    };
    let Some(succ) = succ else {
        return false;
    };
    // A safe declaration's literal depends on these through its expansion.
    let safe = [string, of_list, char_, of_nat, list, nil, cons, nat, zero, succ]
        .into_iter()
        .all(|d| !d.unsafe_ && !d.partial);
    if !safe {
        return false;
    }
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
            syntax.succ(
                l,
                |l| matches!(t.u.levels[l as usize], Univ::Param(p) if p == u),
            )
        })
    };
    [
        type_one(string),
        mono(of_list)
            && syntax.pi(
                of_list.ty,
                |a| {
                    syntax.app(
                        a,
                        |f| syntax.constant(f, list.name, |ls| ls.len() == 1 && syntax.zero(ls[0])),
                        |a| syntax.constant(a, char_.name, |ls| ls.is_empty()),
                    )
                },
                |b| syntax.constant(b, string.name, |ls| ls.is_empty()),
            ),
        type_one(char_),
        mono(of_nat)
            && syntax.pi(
                of_nat.ty,
                |a| syntax.constant(a, nat.name, |ls| ls.is_empty()),
                |b| syntax.constant(b, char_.name, |ls| ls.is_empty()),
            ),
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
}

struct Syntax<'a>(&'a Terms);
impl Syntax<'_> {
    fn zero(&self, l: Level) -> bool {
        matches!(self.0.u.levels[l as usize], Univ::Zero)
    }
    fn succ(&self, l: Level, f: impl FnOnce(Level) -> bool) -> bool {
        matches!(self.0.u.levels[l as usize], Univ::Succ(a) if f(a))
    }
    fn sort(&self, e: Expr, f: impl FnOnce(Level) -> bool) -> bool {
        matches!(self.0.nodes[e as usize], Node::Sort(l) if f(l))
    }
    fn bound(&self, e: Expr, i: u32) -> bool {
        matches!(self.0.nodes[e as usize], Node::Bound(j) if i == j)
    }
    fn constant(&self, e: Expr, n: Name, f: impl FnOnce(&[Level]) -> bool) -> bool {
        matches!(&self.0.nodes[e as usize], Node::Const(m, ls) if *m == n && f(ls.as_ref()))
    }
    fn pi(&self, e: Expr, a: impl FnOnce(Expr) -> bool, b: impl FnOnce(Expr) -> bool) -> bool {
        matches!(self.0.nodes[e as usize], Node::Pi(x, y) if a(x) && b(y))
    }
    fn app(&self, e: Expr, f: impl FnOnce(Expr) -> bool, a: impl FnOnce(Expr) -> bool) -> bool {
        matches!(self.0.nodes[e as usize], Node::App(x, y) if f(x) && a(y))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        env::Hints,
        parse::Input,
    };
    use std::num::NonZeroUsize;

    fn input() -> Input {
        let mut i = Input::new(NonZeroUsize::new(2).unwrap());
        i.read(
            include_str!("../../verification/counterexamples/string-ordinary.ndjson").as_bytes(),
            None,
        )
        .unwrap();
        i
    }

    #[test]
    fn checked_and_unchecked_literal_types() {
        for canonical in [true, false] {
            let mut i = input();
            if !canonical {
                // The constructor application still typechecks at this signature.
                let name = i.env.name("String.ofList");
                let mut decl = i.env.get(name).unwrap().clone();
                decl.kind = Kind::Opaque;
                i.env.decls_mut().insert(name, Arc::new(decl));
            }
            let literal = i.t.node(Node::Str(Arc::new("λ".to_owned())));
            let t = std::mem::replace(&mut i.t, Terms::new());
            let mut ck = crate::check::Checker::new(
                t, &i.env, &crate::synthetic::Context::LIVE, Default::default(), vec![],
            );
            let value = ck.en.eval_term(literal).unwrap();
            for result in [ck.en.checked_type(value), ck.en.value_type(value)] {
                if canonical {
                    assert!(result.is_ok());
                } else {
                    assert!(matches!(result, Err(crate::nbe::Failure::Error(e))
                        if e.to_string() == "string literal requires the canonical String package"));
                }
            }
        }
    }

    fn declines_signature(name: &str) {
        let mut i = input();
        let n = i.env.name(name);
        let original = i.env.get(n).unwrap().ty;
        let one = i.t.succ(0);
        let type_ = i.t.node(Node::Sort(one));
        let prop = i.t.node(Node::Sort(0));
        let wrapped = i.t.node(Node::Let(type_, prop, original));
        let mut d = i.env.get(n).unwrap().clone();
        d.ty = wrapped;
        i.env.decls_mut().insert(n, Arc::new(d));
        assert!(!supported(&i.t, &i.env, Known::new(&i.env, &crate::synthetic::Context::LIVE)), "{name}");
    }

    #[test]
    fn string_requires_its_stored_type() {
        declines_signature("String");
    }
    #[test]
    fn char_requires_its_stored_type() {
        declines_signature("Char");
    }
    #[test]
    fn list_requires_its_stored_type() {
        declines_signature("List");
    }
    #[test]
    fn nil_requires_its_stored_type() {
        declines_signature("List.nil");
    }
    #[test]
    fn cons_requires_its_stored_type() {
        declines_signature("List.cons");
    }
    #[test]
    fn of_nat_requires_its_stored_type() {
        declines_signature("Char.ofNat");
    }
    #[test]
    fn of_list_requires_its_stored_type() {
        declines_signature("String.ofList");
    }

    /// Replace `String.ofList`'s value by `fun data => body`, with `body`
    /// built from the `List Char` domain.
    fn of_list_with(i: &mut Input, body: impl FnOnce(&mut Input) -> Expr) {
        let n = i.env.name("String.ofList");
        let mut d = i.env.get(n).unwrap().clone();
        let Node::Pi(list_ty, _) = i.t.nodes[d.ty as usize] else {
            unreachable!()
        };
        let body = body(i);
        let value = i.t.node(Node::Lam(list_ty, body));
        d.kind = Kind::Definition {
            value,
            hints: Hints::Abbrev,
        };
        i.env.decls_mut().insert(n, Arc::new(d));
    }

    #[test]
    fn of_list_requires_a_constructor_headed_ground_body() {
        let i = input();
        assert!(supported(&i.t, &i.env, Known::new(&i.env, &crate::synthetic::Context::LIVE)));
        let mut i = input();
        let zero = i.t.constant(i.env.name("Nat.zero"), &[]);
        let cons = i.t.constant(i.env.name("List.cons"), &[0]);
        let char_ = i.t.constant(i.env.name("Char"), &[]);
        let of_nat = i.t.constant(i.env.name("Char.ofNat"), &[]);
        of_list_with(&mut i, |i| {
            let data = i.t.node(Node::Bound(0));
            let c = i.t.app(of_nat, zero);
            i.t.apps(cons, &[char_, c, data])
        });
        assert!(supported(&i.t, &i.env, Known::new(&i.env, &crate::synthetic::Context::LIVE)), "a ground constructor spine over the list");
        let shapeless: [fn(&mut Input) -> Expr; 6] = [
            // A literal, as before the shape check.
            |i| i.t.node(Node::Nat(Arc::new(num_bigint::BigUint::from(0u32)))),
            // Headed by an inductive type rather than a constructor.
            |i| i.t.constant(i.env.name("Nat"), &[]),
            // Headed by a definition.
            |i| {
                let of_nat = i.t.constant(i.env.name("Char.ofNat"), &[]);
                let zero = i.t.constant(i.env.name("Nat.zero"), &[]);
                i.t.app(of_nat, zero)
            },
            // An argument reading a variable other than the bound list.
            |i| {
                let succ = i.t.constant(i.env.name("Nat.succ"), &[]);
                let outer = i.t.node(Node::Bound(1));
                i.t.app(succ, outer)
            },
            // An argument that is not an application of constants.
            |i| {
                let succ = i.t.constant(i.env.name("Nat.succ"), &[]);
                let sort = i.t.node(Node::Sort(0));
                i.t.app(succ, sort)
            },
            // A constant at a universe parameter.
            |i| {
                let u = i.env.name("u");
                let param = i.t.level(Univ::Param(u));
                let nil = i.t.constant(i.env.name("List.nil"), &[param]);
                let char_ = i.t.constant(i.env.name("Char"), &[]);
                i.t.app(nil, char_)
            },
        ];
        for (k, body) in shapeless.into_iter().enumerate() {
            let mut i = input();
            of_list_with(&mut i, body);
            assert!(!supported(&i.t, &i.env, Known::new(&i.env, &crate::synthetic::Context::LIVE)), "shapeless body {k}");
        }
        let mut i = input();
        let n = i.env.name("String.ofList");
        let mut d = i.env.get(n).unwrap().clone();
        d.kind = Kind::Opaque;
        i.env.decls_mut().insert(n, Arc::new(d));
        assert!(!supported(&i.t, &i.env, Known::new(&i.env, &crate::synthetic::Context::LIVE)), "an opaque String.ofList");
    }

    #[test]
    fn declarations_are_safe() {
        for name in [
            "String",
            "Char",
            "List",
            "List.nil",
            "List.cons",
            "Char.ofNat",
            "String.ofList",
            "Nat",
            "Nat.zero",
            "Nat.succ",
        ] {
            for partial in [false, true] {
                let mut i = input();
                let n = i.env.name(name);
                let mut d = i.env.get(n).unwrap().clone();
                if partial {
                    d.partial = true;
                } else {
                    d.unsafe_ = true;
                }
                i.env.decls_mut().insert(n, Arc::new(d));
                assert!(!supported(&i.t, &i.env, Known::new(&i.env, &crate::synthetic::Context::LIVE)), "{name}");
            }
        }
    }

    #[test]
    fn universe_arities_are_exact() {
        for name in [
            "String",
            "Char",
            "List",
            "List.nil",
            "List.cons",
            "Char.ofNat",
            "String.ofList",
        ] {
            let mut i = input();
            let n = i.env.name(name);
            let mut d = i.env.get(n).unwrap().clone();
            d.params.push(i.env.name("extra"));
            i.env.decls_mut().insert(n, Arc::new(d));
            assert!(!supported(&i.t, &i.env, Known::new(&i.env, &crate::synthetic::Context::LIVE)), "{name}");
        }
    }

    #[test]
    fn cons_checks_bound_indices_constant_names_and_universe_arguments() {
        for variant in 0..6 {
            let mut i = input();
            let cons = i.env.name("List.cons");
            let list = i.env.name("List");
            let mut d = i.env.get(cons).unwrap().clone();
            let Node::Pi(domain, body) = i.t.nodes[d.ty as usize] else {
                unreachable!()
            };
            let Node::Pi(head, body) = i.t.nodes[body as usize] else {
                unreachable!()
            };
            let Node::Pi(tail, result) = i.t.nodes[body as usize] else {
                unreachable!()
            };
            let Node::App(former, _) = i.t.nodes[result as usize] else {
                unreachable!()
            };
            let (mut domain, mut head, mut tail, mut result) = (domain, head, tail, result);
            match variant {
                0 => {
                    let b = i.t.node(Node::Bound(1));
                    result = i.t.app(former, b);
                }
                1 => {
                    let b = i.t.node(Node::Bound(0));
                    tail = i.t.app(former, b);
                }
                2 => head = i.t.node(Node::Bound(1)),
                3 => {
                    let u = i.t.level(Univ::Param(d.params[0]));
                    domain = i.t.node(Node::Sort(u));
                }
                4 => {
                    let former = i.t.constant(list, &[0]);
                    let b = i.t.node(Node::Bound(2));
                    result = i.t.app(former, b);
                }
                5 => {
                    let other = i.env.name("OtherList");
                    let u = i.t.level(Univ::Param(d.params[0]));
                    let former = i.t.constant(other, &[u]);
                    let b = i.t.node(Node::Bound(2));
                    result = i.t.app(former, b);
                }
                _ => unreachable!(),
            }
            let body = i.t.node(Node::Pi(tail, result));
            let body = i.t.node(Node::Pi(head, body));
            d.ty = i.t.node(Node::Pi(domain, body));
            i.env.decls_mut().insert(cons, Arc::new(d));
            assert!(
                !supported(&i.t, &i.env, Known::new(&i.env, &crate::synthetic::Context::LIVE)),
                "variant {variant}"
            );
        }
    }

    #[test]
    fn verdict_follows_bindings_across_snapshots() {
        let mut i = input();
        let (snapshot, snapshot_lease) = i.env.snapshot_for_checking();
        assert!(supported(&i.t, &snapshot, Known::new(&snapshot, &crate::synthetic::Context::LIVE)));
        let list = i.env.name("List");
        let saved = Arc::clone(i.env.decls().get(&list).unwrap());
        assert!(i.env.decls_mut().remove(&list));
        assert!(!supported(&i.t, &i.env, Known::new(&i.env, &crate::synthetic::Context::LIVE)));
        assert!(supported(&i.t, &snapshot, Known::new(&snapshot, &crate::synthetic::Context::LIVE)));
        drop(snapshot);
        i.env.retire_snapshot(snapshot_lease);

        i.env.decls_mut().insert(list, saved);
        assert!(supported(&i.t, &i.env, Known::new(&i.env, &crate::synthetic::Context::LIVE)));
        let char_ = i.env.name("Char");
        i.env.name_map_mut().insert(Arc::from("String"), char_);
        assert!(!supported(&i.t, &i.env, Known::new(&i.env, &crate::synthetic::Context::LIVE)));
    }

    /// A literal checks in constant space under the supported schema, and
    /// through its own constructor form otherwise.
    #[test]
    fn literal_type_check_expands_only_outside_the_schema() {
        for schema_supported in [true, false] {
            let mut i = input();
            if !schema_supported {
                let of_nat = i.env.name("Char.ofNat");
                let mut d = i.env.get(of_nat).unwrap().clone();
                d.params.push(i.env.name("extra"));
                i.env.decls_mut().insert(of_nat, Arc::new(d));
            }
            let length = 100_000;
            let literal = i.t.node(Node::Str(Arc::new("a".repeat(length))));
            let string = i.t.constant(i.env.name("String"), &[]);
            let mut checker = crate::check::Checker::new(
                std::mem::take(&mut i.t),
                &i.env,
                &crate::synthetic::Context::LIVE,
                super::super::Store::default(),
                vec![],
            );
            if schema_supported {
                assert!(checker.check_type(literal, string).unwrap());
                assert!(checker.en.s.vals.len() < 1_000, "{}", checker.en.s.vals.len());
            } else {
                // The literal's characters need the declined `Char.ofNat`.
                assert!(checker.check_type(literal, string).is_err());
            }
        }
    }

    #[test]
    fn string_projection_typing_and_reduction_follow_the_schema() {
        use crate::{
            declaration::{Constructor, Declaration, Inductive, InductiveBlock, Signature},
            env::{Hints, Kind},
        };

        for schema_supported in [true, false] {
            let mut i = input();
            let sort = i.t.succ(0);
            let type_ = i.t.node(Node::Sort(sort));
            let box_name = i.env.name("Box");
            let mk_name = i.env.name("Box.mk");
            let box_ty = i.t.constant(box_name, &[]);
            let nat = i.t.constant(i.env.name("Nat"), &[]);
            let mk_ty = i.t.node(Node::Pi(nat, box_ty));
            i.declare(Declaration::Inductive(InductiveBlock {
                params: 0,
                types: vec![Inductive {
                    signature: Signature {
                        name: box_name,
                        params: vec![],
                        ty: type_,
                    },
                    indices: 0,
                    constructors: vec![Constructor {
                        signature: Signature {
                            name: mk_name,
                            params: vec![],
                            ty: mk_ty,
                        },
                        fields: 1,
                        unsafe_: false,
                    }],
                    unsafe_: false,
                }],
            }))
            .unwrap();
            i.flush().unwrap();

            let string = i.env.name("String");
            let mut d = i.env.get(string).unwrap().clone();
            d.kind = Kind::Definition {
                value: box_ty,
                hints: Hints::Abbrev,
            };
            i.env.decls_mut().insert(string, Arc::new(d));
            let of_list = i.env.name("String.ofList");
            let mut d = i.env.get(of_list).unwrap().clone();
            let Node::Pi(list_ty, _) = i.t.nodes[d.ty as usize] else {
                unreachable!()
            };
            let zero = i.t.constant(i.env.name("Nat.zero"), &[]);
            let mk = i.t.constant(mk_name, &[]);
            let body = i.t.app(mk, zero);
            let value = i.t.node(Node::Lam(list_ty, body));
            d.kind = Kind::Definition {
                value,
                hints: Hints::Abbrev,
            };
            i.env.decls_mut().insert(of_list, Arc::new(d));
            if !schema_supported {
                let of_nat = i.env.name("Char.ofNat");
                let mut d = i.env.get(of_nat).unwrap().clone();
                d.params.push(i.env.name("extra"));
                i.env.decls_mut().insert(of_nat, Arc::new(d));
            }

            let literal = i.t.node(Node::Str(Arc::new(String::new())));
            let projection = i.t.node(Node::Proj(box_name, 0, literal));
            let mut checker = crate::check::Checker::new(
                std::mem::take(&mut i.t),
                &i.env,
                &crate::synthetic::Context::LIVE,
                super::super::Store::default(),
                vec![],
            );
            let reduced = checker.reduce(projection).unwrap();
            let value = checker.en.eval_term(projection).unwrap();
            if schema_supported {
                assert!(checker.check_type(projection, nat).unwrap());
                let value_type = checker.en.checked_type(value).ok().unwrap();
                let expected_type = checker.en.eval_term(nat).unwrap();
                assert!(checker.en.types_agree(value_type, expected_type).unwrap());
                assert!(checker.en.t.same_structure(reduced, zero));
                assert!(checker.defeq(projection, zero).unwrap());
            } else {
                assert!(checker.en.t.same_structure(reduced, projection));
                let error = checker.check_type(projection, nat).unwrap_err();
                assert_eq!(error.to_string(), "string literal requires the canonical String package");
                assert!(matches!(checker.en.checked_type(value), Err(crate::nbe::Failure::Error(e))
                    if e.to_string() == "string literal requires the canonical String package"));
                let error = checker.defeq(projection, zero).unwrap_err();
                assert_eq!(error.to_string(), "string literal requires the canonical String package");
            }
        }
    }
}
