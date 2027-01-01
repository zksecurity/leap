//! Strict positivity is checked on the projected field, including when
//! another field of the same constructor mentions the inductive negatively.
use leap_kernel::{
    declaration::{Constructor, Declaration, Inductive, InductiveBlock, Signature},
    parse::Input,
    term::{Expr, Name, Node, Univ, universe_args},
};
use std::num::NonZeroUsize;

fn block(name: Name, ty: Expr, mk: Name, ctor_ty: Expr, fields: u32) -> Declaration {
    Declaration::Inductive(InductiveBlock {
        params: 0,
        types: vec![Inductive {
            signature: Signature { name, params: vec![], ty },
            indices: 0,
            constructors: vec![Constructor {
                signature: Signature { name: mk, params: vec![], ty: ctor_ty },
                fields,
                unsafe_: false,
            }],
            unsafe_: false,
        }],
    })
}

fn pair_env() -> (Input, Expr, Name, Name) {
    let mut input = Input::new(NonZeroUsize::MIN, false);
    let one = input.level(Univ::Succ(0));
    let prop = input.node(Node::Sort(0));
    let ty = input.node(Node::Sort(one));
    let pair = input.str_name(0, "Pair");
    let mk = input.str_name(pair, "mk");
    let target = input.node(Node::Const(pair, universe_args(&[])));
    let tail = input.node(Node::Pi(prop, target));
    let ctor = input.node(Node::Pi(prop, tail));
    input.declare(block(pair, ty, mk, ctor, 2)).unwrap();
    input.flush().unwrap();
    (input, prop, pair, mk)
}

#[test]
fn only_the_selected_field_determines_positivity() {
    for index in [0, 1] {
        let (mut input, prop, pair, mk) = pair_env();

        // T.step : (Pair.mk (T → T) T).<index> → T
        let t = input.str_name(0, "T");
        let step = input.str_name(t, "step");
        let head = input.node(Node::Const(t, universe_args(&[])));
        let negative = input.node(Node::Pi(head, head));
        let con = input.node(Node::Const(mk, universe_args(&[])));
        let first = input.node(Node::App(con, negative));
        let receiver = input.node(Node::App(first, head));
        let field = input.node(Node::Proj(pair, index, receiver));
        let ctor = input.node(Node::Pi(field, head));
        let result = input.declare(block(t, prop, step, ctor, 1)).and_then(|_| input.flush());
        if index == 0 {
            let error = result.unwrap_err();
            assert!(error.to_string().contains("non positive occurrence"), "{error}");
        } else {
            result.unwrap();
        }
    }
}

// Distinguish invalid parameter and index occurrences even after selecting
// the first field of a constructor. T : Prop → Prop uses its argument as a
// parameter in the first case and an index in the second.
#[test]
fn projection_keeps_parameter_and_index_restrictions() {
    for parameter in [true, false] {
        let (mut input, prop, pair, mk) = pair_env();

        let t = input.str_name(0, "T");
        let step = input.str_name(t, "step");
        let head = input.node(Node::Const(t, universe_args(&[])));
        let p = input.node(Node::Bound(0));
        let p1 = input.node(Node::Bound(1));
        let t_ty = input.node(Node::Pi(prop, prop));
        let arg = if parameter {
            input.node(Node::Pi(p, p1))
        } else {
            input.node(Node::App(head, p))
        };
        let bad = input.node(Node::App(head, arg));
        let con = input.node(Node::Const(mk, universe_args(&[])));
        let first = input.node(Node::App(con, bad));
        let receiver = input.node(Node::App(first, p));
        let field = input.node(Node::Proj(pair, 0, receiver));
        let result = input.node(Node::App(head, p1));
        let arrow = input.node(Node::Pi(field, result));
        let ctor = input.node(Node::Pi(prop, arrow));
        let Declaration::Inductive(mut b) = block(t, t_ty, step, ctor, if parameter { 1 } else { 2 }) else { unreachable!() };
        b.params = u32::from(parameter);
        b.types[0].indices = u32::from(!parameter);
        let result = input.declare(Declaration::Inductive(b)).and_then(|_| input.flush());
        let error = result.unwrap_err();
        let reason = if parameter { "invalid occurrence of datatype" } else { "non valid occurrence" };
        assert!(error.to_string().contains(reason), "{error}");
    }
}
