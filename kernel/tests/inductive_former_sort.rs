//! A type former's terminal is read as Lean's `ensure_sort` does: its certified
//! weak head normal form must be a literal sort.
use leap_kernel::{
    declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature},
    env::Hints,
    error::KernelException,
    parse::Input,
    term::{Expr, Name, Node, Univ, universe_args},
};
use std::num::NonZeroUsize;

fn signature(name: Name, ty: Expr) -> Signature {
    Signature {
        name,
        params: vec![],
        ty,
    }
}
/// The block `A : former` with the single constructor `A.mk : A`.
fn block(input: &mut Input, former: Expr) -> Declaration {
    let a = input.str_name(0, "A");
    let mk = input.str_name(a, "mk");
    let at = input.node(Node::Const(a, universe_args(&[])));
    Declaration::Inductive(InductiveBlock {
        params: 0,
        types: vec![Inductive {
            signature: signature(a, former),
            indices: 0,
            constructors: vec![Constructor {
                signature: signature(mk, at),
                fields: 0,
                unsafe_: false,
            }],
            unsafe_: false,
            is_impredicative: false,
            is_k: false,
            has_projections: true,
            has_eta: true,
            has_large_elim: true,
        }],
    })
}
fn sort(input: &mut Input, level: u32) -> Expr {
    let mut l = 0;
    for _ in 0..level {
        l = input.level(Univ::Succ(l));
    }
    input.node(Node::Sort(l))
}

/// `T : Type 1 := Type` and `A : T`: the terminal unfolds to `Type`.
#[test]
fn former_ending_in_an_alias_of_type_is_accepted() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let ty = sort(&mut input, 1);
    let ty1 = sort(&mut input, 2);
    let t = input.str_name(0, "T");
    input
        .declare(Declaration::Definition {
            signature: signature(t, ty1),
            value: ty,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .unwrap();
    let former = input.node(Node::Const(t, universe_args(&[])));
    let block = block(&mut input, former);
    input.declare(block).unwrap();
    input.flush().unwrap();
    let a = input.str_name(0, "A");
    let rec = input.str_name(a, "rec");
    input.get_decl(rec).unwrap();
}

/// `X : Type` and `A : X`: the terminal is a type but not a sort.
#[test]
fn former_ending_in_a_non_sort_is_rejected() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let ty = sort(&mut input, 1);
    let x = input.str_name(0, "X");
    input
        .declare(Declaration::Axiom {
            signature: signature(x, ty),
            unsafe_: false,
        })
        .unwrap();
    let former = input.node(Node::Const(x, universe_args(&[])));
    let block = block(&mut input, former);
    let error = input.declare(block).unwrap_err();
    assert!(
        matches!(error.exception(), KernelException::TypeExpected { expr, .. } if *expr == former),
        "{error:?}"
    );
    let a = input.str_name(0, "A");
    assert!(input.get_decl(a).is_err());
}
