//! A projection out of a single-constructor inductive with an index has no
//! projection table in the specification, which installs one only at
//! single-constructor members without indices, so the kernel rejects it.
use leap_kernel::{
    declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature},
    env::Hints,
    parse::Input,
    term::{Node, Univ, universe_args},
};
use std::num::NonZeroUsize;

#[test]
fn projection_out_of_an_indexed_family_is_rejected() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let zero = input.level(Univ::Zero);
    let one = input.level(Univ::Succ(zero));
    let two = input.level(Univ::Succ(one));
    let prop = input.node(Node::Sort(zero));
    let type0 = input.node(Node::Sort(one));
    let type1 = input.node(Node::Sort(two));

    // inductive Indexed : Type → Type 1 | mk : (α : Type) → α → Indexed α
    let family = input.str_name(0, "Indexed");
    let constructor = input.str_name(family, "mk");
    let head = input.node(Node::Const(family, universe_args(&[])));
    let family_type = input.node(Node::Pi(type0, type1));
    let alpha = input.node(Node::Bound(0));
    let alpha_under_value = input.node(Node::Bound(1));
    let result = input.node(Node::App(head, alpha_under_value));
    let value_field = input.node(Node::Pi(alpha, result));
    let constructor_type = input.node(Node::Pi(type0, value_field));
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature { name: family, params: vec![], ty: family_type },
                indices: 1,
                unsafe_: false,
                constructors: vec![Constructor {
                    signature: Signature { name: constructor, params: vec![], ty: constructor_type },
                    fields: 2,
                    unsafe_: false,
                }],
                is_impredicative: false,
                is_k: false,
                has_projections: false,
                has_eta: false,
                has_large_elim: true,
            }],
        }))
        .unwrap();
    input.flush().unwrap();

    // def first : Indexed Prop → Type := fun x => x.1
    let subject_type = input.node(Node::App(head, prop));
    let subject = input.node(Node::Bound(0));
    let projection = input.node(Node::Proj(family, 0, subject));
    let value = input.node(Node::Lam(subject_type, projection));
    let ty = input.node(Node::Pi(subject_type, type0));
    let name = input.str_name(0, "first");
    let error = input
        .declare(Declaration::Definition {
            signature: Signature { name, params: vec![], ty },
            value,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .and_then(|_| input.flush())
        .expect_err("a projection out of an indexed family is accepted");
    assert!(error.to_string().contains("projection from an indexed family"), "{error}");
}
