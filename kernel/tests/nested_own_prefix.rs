//! Proper-prefix fixtures for nested inductive groups, submitted through the declaration API.
mod rules;

use leap_kernel::limits::Rules;
use leap_kernel::{
    declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature},
    env::{Hints, Kind},
    parse::Input,
    term::{Expr, Node, Univ, universe_args},
};
use std::num::NonZeroUsize;

#[derive(Clone)]
enum E {
    Sort(u32),
    C(&'static str),
    V(&'static str),
    App(Box<E>, Box<E>),
    Pi(&'static str, Box<E>, Box<E>),
    Lam(&'static str, Box<E>, Box<E>),
}
fn c(n: &'static str) -> E {
    E::C(n)
}
fn v(n: &'static str) -> E {
    E::V(n)
}
fn app(f: E, xs: &[E]) -> E {
    xs.iter()
        .fold(f, |f, x| E::App(Box::new(f), Box::new(x.clone())))
}
fn pi(n: &'static str, a: E, b: E) -> E {
    E::Pi(n, Box::new(a), Box::new(b))
}
fn arrow(a: E, b: E) -> E {
    pi("_", a, b)
}
fn lam(n: &'static str, a: E, b: E) -> E {
    E::Lam(n, Box::new(a), Box::new(b))
}
const PROP: E = E::Sort(0);
const TYPE: E = E::Sort(1);
const TYPE1: E = E::Sort(2);

struct World {
    input: Input,
}
impl World {
    fn new() -> Self {
        Self {
            input: Input::new(NonZeroUsize::MIN),
        }
    }
    fn name(&mut self, text: &str) -> u32 {
        text.split('.').fold(0, |p, part| self.input.str_name(p, part))
    }
    fn tm(&mut self, e: &E, ctx: &mut Vec<&'static str>) -> Expr {
        match e {
            E::Sort(k) => {
                let mut l = 0;
                for _ in 0..*k {
                    l = self.input.level(Univ::Succ(l));
                }
                self.input.node(Node::Sort(l))
            }
            E::C(n) => {
                let n = self.name(n);
                self.input.node(Node::Const(n, universe_args(&[])))
            }
            E::V(x) => {
                let at = ctx
                    .iter()
                    .rposition(|y| y == x)
                    .unwrap_or_else(|| panic!("unbound {x}"));
                self.input.node(Node::Bound((ctx.len() - 1 - at) as u32))
            }
            E::App(f, a) => {
                let f = self.tm(f, ctx);
                let a = self.tm(a, ctx);
                self.input.node(Node::App(f, a))
            }
            E::Pi(x, a, b) | E::Lam(x, a, b) => {
                let ta = self.tm(a, ctx);
                ctx.push(x);
                let tb = self.tm(b, ctx);
                ctx.pop();
                self.input.node(if matches!(e, E::Pi(..)) {
                    Node::Pi(ta, tb)
                } else {
                    Node::Lam(ta, tb)
                })
            }
        }
    }
    fn def(&mut self, name: &'static str, ty: E, value: E) {
        let name = self.name(name);
        let ty = self.tm(&ty, &mut Vec::new());
        let value = self.tm(&value, &mut Vec::new());
        self.input
            .declare(Declaration::Definition {
                signature: Signature {
                    name,
                    params: vec![],
                    ty,
                },
                value,
                hints: Hints::Abbrev,
                safety: Safety::Safe,
            })
            .unwrap();
        self.input.flush().unwrap();
    }
    /// `name params : sort` with one constructor `mk : fields -> name params`.
    fn ind(
        &mut self,
        name: &'static str,
        params: &[(&'static str, E)],
        sort: E,
        fields: &[E],
    ) -> Result<usize, String> {
        let n = self.name(name);
        let mk = self.input.str_name(n, "mk");
        let result = app(
            c(name),
            &params.iter().map(|(x, _)| v(x)).collect::<Vec<_>>(),
        );
        let mut cty = fields.iter().rev().fold(result, |b, f| arrow(f.clone(), b));
        let mut ity = sort;
        for (x, a) in params.iter().rev() {
            cty = pi(x, a.clone(), cty);
            ity = pi(x, a.clone(), ity);
        }
        let cty = self.tm(&cty, &mut Vec::new());
        let ity = self.tm(&ity, &mut Vec::new());
        let r = self.input.declare(Declaration::Inductive(InductiveBlock {
            params: params.len() as u32,
            types: vec![Inductive {
                signature: Signature {
                    name: n,
                    params: vec![],
                    ty: ity,
                },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature {
                        name: mk,
                        params: vec![],
                        ty: cty,
                    },
                    fields: fields.len() as u32,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        }));
        r.and_then(|()| self.input.flush())
            .map_err(|e| e.to_string())?;
        let Kind::Inductive { nested, .. } = self.input.get_decl(n).unwrap().kind else {
            unreachable!()
        };
        Ok(nested)
    }

    fn r1_container(&mut self) {
        self.ind("C", &r1_params(), TYPE, &[app(v("f"), &[v("x"), v("x")])])
            .unwrap();
    }

    fn rejects_block(&mut self, field: E, diagnostic: &str) {
        let error = self.ind("T", &[], TYPE, &[field]).unwrap_err();
        assert!(error.contains(diagnostic), "{error}");
    }
}

fn r1_params() -> [(&'static str, E); 3] {
    [
        ("α", TYPE1),
        ("x", v("α")),
        ("f", arrow(v("α"), arrow(v("α"), TYPE))),
    ]
}

fn r1_key() -> E {
    let a = arrow(c("T"), TYPE);
    let ca = app(c("C"), &[a.clone()]);
    app(c("C"), &[a, ca.clone(), ca])
}

const PREFIX: &str = "applies a mutual member to its own parameter prefix";

#[test]
fn r1_applied_prefix() {
    rules::configure(Rules::LEAN_4_37);
    let mut w = World::new();
    w.r1_container();
    w.rejects_block(r1_key(), PREFIX);
}

#[test]
fn r2_empty_prefix() {
    rules::configure(Rules::LEAN_4_37);
    let mut w = World::new();
    w.ind(
        "C",
        &[
            ("α", TYPE1),
            ("x", v("α")),
            ("f", pi("a", TYPE1, arrow(v("a"), arrow(v("a"), TYPE)))),
        ],
        TYPE,
        &[app(v("f"), &[v("α"), v("x"), v("x")])],
    )
    .unwrap();
    let a = arrow(c("T"), TYPE);
    w.rejects_block(app(c("C"), &[a, c("C"), c("C")]), PREFIX);
}

#[test]
fn r3_phantom_container() {
    rules::configure(Rules::LEAN_4_37);
    let mut w = World::new();
    w.r1_container();
    w.ind("P", &[("X", TYPE)], TYPE, &[]).unwrap();
    w.rejects_block(app(c("P"), &[r1_key()]), "application type mismatch");
}

#[test]
fn r4_ill_typed_self_application_in_container() {
    rules::configure(Rules::LEAN_4_37);
    let mut w = World::new();
    let error = w
        .ind(
            "C",
            &[("α", TYPE1), ("f", arrow(v("α"), TYPE))],
            TYPE,
            &[app(v("f"), &[v("f")])],
        )
        .unwrap_err();
    assert!(error.contains("application type mismatch"), "{error}");
}

#[test]
fn r5_unsaturated_recursive_occurrence_in_container() {
    rules::configure(Rules::LEAN_4_37);
    let mut w = World::new();
    let error = w
        .ind(
            "C",
            &r1_params(),
            TYPE,
            &[app(v("f"), &[v("x"), app(c("C"), &[v("α")])])],
        )
        .unwrap_err();
    assert!(
        error.contains("invalid occurrence of datatype 'C'"),
        "{error}"
    );
}

#[test]
fn r6_prefix_under_false_premise() {
    rules::configure(Rules::LEAN_4_37);
    let mut w = World::new();
    w.r1_container();
    w.ind("False0", &[], PROP, &[c("False0")]).unwrap();
    w.rejects_block(arrow(c("False0"), r1_key()), PREFIX);
}

#[test]
fn s0_container_erasing_a_nested_occurrence() {
    rules::configure(Rules::LEAN_4_37);
    let mut w = World::new();
    w.ind("True0", &[], PROP, &[]).unwrap();
    w.def("Skip", arrow(PROP, PROP), lam("p", PROP, c("True0")));
    w.ind(
        "C",
        &[("F", arrow(PROP, PROP))],
        PROP,
        &[app(c("Skip"), &[app(v("F"), &[app(c("C"), &[v("F")])])])],
    )
    .unwrap();
    w.ind("D", &[("a", PROP), ("b", PROP)], PROP, &[]).unwrap();
    let field = app(c("C"), &[app(c("D"), &[c("T")])]);
    assert_eq!(w.ind("T", &[], PROP, &[field]).unwrap(), 2);
}
