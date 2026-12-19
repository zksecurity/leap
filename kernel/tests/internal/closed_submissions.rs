//! Submitted declarations must be closed: a free local in any submitted root
//! expression is rejected at declaration entry, as Lean's `add_decl` does.
use crate::{
    declaration::{
        Constructor, Declaration, Inductive, InductiveBlock, MutualDefinition, QuotientKind, Safety,
        Signature,
    },
    env::Hints,
    error::{Error, KernelException},
    parse::Input,
    term::{Expr, Name, Node},
};
use std::num::NonZeroUsize;

fn signature(name: Name, ty: Expr) -> Signature {
    Signature {
        name,
        params: vec![],
        ty,
    }
}
fn inductive(name: Name, ty: Expr, indices: u32, constructors: Vec<Constructor>) -> Inductive {
    Inductive {
        signature: signature(name, ty),
        indices,
        constructors,
        unsafe_: false,
    }
}
fn constructor(name: Name, ty: Expr, fields: u32) -> Constructor {
    Constructor {
        signature: signature(name, ty),
        fields,
        unsafe_: false,
    }
}
fn type0(input: &mut Input) -> Expr {
    let one = input.t.succ(0);
    input.t.node(Node::Sort(one))
}
/// The rejection names `name` and the open root `expr`, and nothing is installed.
fn rejected(input: &Input, result: Result<(), Error>, name: &str, expr: Expr) {
    let error = result.unwrap_err();
    let n = input.env.name_map()[name];
    assert!(
        matches!(error.exception(), KernelException::DeclHasFVars { name: m, expr: e } if *m == n && *e == expr),
        "{error:?}"
    );
    assert_eq!(error.to_string(), format!("declaration has free variables '{name}'"));
    assert_eq!(error.exit_code(), 1);
    assert_eq!(input.count, 0);
    assert!(!input.env.decls().contains_key(&n));
}

/// `A : Type → Type` with `A.mk : (α : Type) → x → A α`, where `x` is `α'` (the
/// local the type-former check introduces for `α`) or, canonically, `α` itself.
fn parameter_field_block(input: &mut Input, open: bool) -> (InductiveBlock, Expr) {
    let ty = type0(input);
    let former = input.t.node(Node::Pi(ty, ty));
    let a = input.env.name("A");
    let mk = input.env.name("A.mk");
    let at = input.t.constant(a, &[]);
    let alpha = input.t.node(Node::Bound(1));
    let target = input.t.app(at, alpha);
    let field = input.t.node(if open { Node::Free(0) } else { Node::Bound(0) });
    let field = input.t.node(Node::Pi(field, target));
    let ctor = input.t.node(Node::Pi(ty, field));
    let block = InductiveBlock {
        params: 1,
        types: vec![inductive(a, former, 0, vec![constructor(mk, ctor, 1)])],
    };
    (block, ctor)
}

/// A mutual block `A, B` where `B : (α : Type) → x → Type` and `x` is the local
/// introduced for `A`'s parameter or, canonically, `α` itself.
fn later_former_block(input: &mut Input, open: bool) -> (InductiveBlock, Expr) {
    let ty = type0(input);
    let a_ty = input.t.node(Node::Pi(ty, ty));
    let a = input.env.name("A");
    let b = input.env.name("B");
    let mk = input.env.name("A.mk");
    let at = input.t.constant(a, &[]);
    let alpha = input.t.node(Node::Bound(0));
    let target = input.t.app(at, alpha);
    let ctor = input.t.node(Node::Pi(ty, target));
    let index = input.t.node(if open { Node::Free(0) } else { Node::Bound(0) });
    let index = input.t.node(Node::Pi(index, ty));
    let b_ty = input.t.node(Node::Pi(ty, index));
    let block = InductiveBlock {
        params: 1,
        types: vec![
            inductive(a, a_ty, 0, vec![constructor(mk, ctor, 0)]),
            inductive(b, b_ty, 1, vec![]),
        ],
    };
    (block, b_ty)
}

#[test]
fn constructor_mentioning_a_former_parameter_local_is_rejected() {
    crate::limits::configure(crate::limits::Rules::LEAN_4_37).unwrap();
    let mut input = Input::new(NonZeroUsize::MIN);
    let (block, ctor) = parameter_field_block(&mut input, true);
    let result = input.declare(Declaration::Inductive(block));
    rejected(&input, result, "A.mk", ctor);
    assert!(!input.env.decls().contains_key(&input.env.name_map()["A"]));
}

#[test]
fn later_former_mentioning_an_earlier_former_local_is_rejected() {
    crate::limits::configure(crate::limits::Rules::LEAN_4_37).unwrap();
    let mut input = Input::new(NonZeroUsize::MIN);
    let (block, b_ty) = later_former_block(&mut input, true);
    let result = input.declare(Declaration::Inductive(block));
    rejected(&input, result, "B", b_ty);
    assert!(!input.env.decls().contains_key(&input.env.name_map()["A"]));
}

#[test]
fn canonical_blocks_are_accepted() {
    crate::limits::configure(crate::limits::Rules::LEAN_4_37).unwrap();
    for block in [parameter_field_block, later_former_block] {
        let mut input = Input::new(NonZeroUsize::MIN);
        let (block, _) = block(&mut input, false);
        input.declare(Declaration::Inductive(block)).unwrap();
        input.flush().unwrap();
        let rec = input.env.name("A.rec");
        let rec = input.env.get(rec).unwrap().ty;
        assert_eq!(input.t.free_at(rec), 0);
    }
}

#[test]
fn inductive_former_with_a_free_local_is_rejected() {
    crate::limits::configure(crate::limits::Rules::LEAN_4_37).unwrap();
    let mut input = Input::new(NonZeroUsize::MIN);
    let ty = type0(&mut input);
    let free = input.t.node(Node::Free(0));
    let former = input.t.node(Node::Pi(free, ty));
    let a = input.env.name("A");
    let result = input.declare(Declaration::Inductive(InductiveBlock {
        params: 0,
        types: vec![inductive(a, former, 1, vec![])],
    }));
    rejected(&input, result, "A", former);
}

/// Axiom, definition, theorem and opaque types and values, safe and not, and
/// unsafe or partial mutual blocks.
#[test]
fn plain_declarations_with_a_free_local_are_rejected() {
    for case in 0..10 {
        let mut input = Input::new(NonZeroUsize::MIN);
        let ty = type0(&mut input);
        let prop = input.t.node(Node::Sort(0));
        let free = input.t.node(Node::Free(0));
        let name = input.env.name("bad");
        let sig = |ty| signature(name, ty);
        let (declaration, expr) = match case {
            0 => (Declaration::Axiom { signature: sig(free), unsafe_: false }, free),
            1 => (Declaration::Axiom { signature: sig(free), unsafe_: true }, free),
            2 | 3 | 4 => {
                let safety = [Safety::Safe, Safety::Unsafe, Safety::Partial][case - 2];
                let value = Declaration::Definition {
                    signature: sig(ty),
                    value: free,
                    hints: Hints::Abbrev,
                    safety,
                };
                (value, free)
            }
            5 => {
                let declaration = Declaration::Definition {
                    signature: sig(free),
                    value: prop,
                    hints: Hints::Abbrev,
                    safety: Safety::Safe,
                };
                (declaration, free)
            }
            6 => (Declaration::Theorem { signature: sig(free), value: prop }, free),
            7 => {
                let value = input.t.node(Node::Pi(prop, free));
                (Declaration::Theorem { signature: sig(prop), value }, value)
            }
            8 => (Declaration::Opaque { signature: sig(ty), value: free, unsafe_: false }, free),
            _ => {
                let defs = vec![MutualDefinition { signature: sig(ty), value: free, hints: Hints::Opaque }];
                (Declaration::MutualDefinitions { defs, safety: Safety::Partial }, free)
            }
        };
        let result = input.declare(declaration);
        rejected(&input, result, "bad", expr);
    }
}

#[test]
fn quotient_type_with_a_free_local_is_rejected() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let free = input.t.node(Node::Free(0));
    let quot = input.env.name("Quot");
    let u = input.env.name("u");
    let result = input.declare(Declaration::Quotient {
        signature: Signature {
            name: quot,
            params: vec![u],
            ty: free,
        },
        kind: QuotientKind::Type,
    });
    rejected(&input, result, "Quot", free);
}
