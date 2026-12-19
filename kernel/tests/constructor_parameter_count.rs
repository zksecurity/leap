//! A constructor type that does not start with the block's parameter binders
//! is rejected with Lean's parameter count error, as Lean's nested elimination
//! consumes each constructor's parameters before it looks for nested occurrences.
mod rules;

use leap_kernel::limits::Rules;
use leap_kernel::{
    declaration::{Constructor, Declaration, Inductive, InductiveBlock, Signature},
    parse::Input,
    term::{Node, Univ, universe_args},
};
use std::num::NonZeroUsize;

/// `axiom N : Type` and `inductive C : Type → Type | mk : let x := N; Type → C x`
/// with one parameter: the constructor type starts with a `let`.
#[test]
fn let_before_a_parameter_binder_is_a_parameter_count_error() {
    rules::configure(Rules::LEAN_4_37);
    let mut input = Input::new(NonZeroUsize::MIN);
    let zero = input.level(Univ::Zero);
    let one = input.level(Univ::Succ(zero));
    let type0 = input.node(Node::Sort(one));
    let n = input.str_name(0, "N");
    input
        .declare(Declaration::Axiom {
            signature: Signature { name: n, params: vec![], ty: type0 },
            unsafe_: false,
        })
        .unwrap();
    let nc = input.node(Node::Const(n, universe_args(&[])));

    let family = input.str_name(0, "C");
    let constructor = input.str_name(family, "mk");
    let head = input.node(Node::Const(family, universe_args(&[])));
    let family_type = input.node(Node::Pi(type0, type0));
    let x = input.node(Node::Bound(1));
    let result = input.node(Node::App(head, x));
    let field = input.node(Node::Pi(type0, result));
    let constructor_type = input.node(Node::Let(type0, nc, field));
    let error = input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 1,
            types: vec![Inductive {
                signature: Signature { name: family, params: vec![], ty: family_type },
                indices: 0,
                unsafe_: false,
                constructors: vec![Constructor {
                    signature: Signature { name: constructor, params: vec![], ty: constructor_type },
                    fields: 0,
                    unsafe_: false,
                }],
            }],
        }))
        .and_then(|()| input.flush())
        .unwrap_err();
    assert!(
        error.to_string().contains("invalid inductive datatype declaration, incorrect number of parameters"),
        "{error}"
    );
    assert!(input.get_decl(family).is_err());
}
