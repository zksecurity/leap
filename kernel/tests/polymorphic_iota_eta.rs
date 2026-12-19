mod rules;

use leap_kernel::limits::Rules;
use leap_kernel::{
    declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature},
    env::Hints,
    parse::Input,
    term::{Expr, Name, Node, Univ, universe_args},
};
use std::num::NonZeroUsize;

fn constant(input: &mut Input, name: Name, levels: &[u32]) -> Expr {
    input.node(Node::Const(name, universe_args(levels)))
}

/// Declares `Poly.{u} : Sort u` with one fieldless constructor and an axiom `t0 : T`, then the
/// definition `fun (h : Poly.{v}) (P : T → Type) (p : P t0) => p` at type
/// `(h : Poly.{v}) → (P : T → Type) → P t0 → P (Poly.rec.{1, v} (fun _ => T) t0 h)`, which
/// holds by conversion only if ι reduces the recursor at the variable `h` by η-expanding it.
/// `v` is the level that `instance` builds from the parameter `u` and `1`.
fn recursor_at_variable(instance: fn(&mut Input, u32, u32) -> u32) -> Result<(), leap_kernel::error::Error> {
    let mut input = Input::new(NonZeroUsize::MIN);
    let u = input.str_name(0, "u");
    let parameter = input.level(Univ::Param(u));
    let zero = input.level(Univ::Zero);
    let one = input.level(Univ::Succ(zero));
    let instance = instance(&mut input, parameter, one);
    let sort = input.node(Node::Sort(parameter));
    let type0 = input.node(Node::Sort(one));
    let name = input.str_name(0, "Poly");
    let ctor = input.str_name(name, "mk");
    let poly = constant(&mut input, name, &[parameter]);
    input.declare(Declaration::Inductive(InductiveBlock {
        params: 0,
        types: vec![Inductive {
            signature: Signature { name, params: vec![u], ty: sort },
            indices: 0,
            constructors: vec![Constructor {
                signature: Signature { name: ctor, params: vec![u], ty: poly },
                fields: 0,
                unsafe_: false,
            }],
            unsafe_: false,
        }],
    }))?;
    let carrier = input.str_name(0, "T");
    input.declare(Declaration::Axiom {
        signature: Signature { name: carrier, params: vec![], ty: type0 },
        unsafe_: false,
    })?;
    let carrier = constant(&mut input, carrier, &[]);
    let point = input.str_name(0, "t0");
    input.declare(Declaration::Axiom {
        signature: Signature { name: point, params: vec![], ty: carrier },
        unsafe_: false,
    })?;
    let point = constant(&mut input, point, &[]);
    input.flush()?;
    let poly = constant(&mut input, name, &[instance]);
    let recursor = input.str_name(name, "rec");
    let recursor = constant(&mut input, recursor, &[one, instance]);
    let motive = input.node(Node::Lam(poly, carrier));
    let applied = input.node(Node::App(recursor, motive));
    let applied = input.node(Node::App(applied, point));
    let major = input.node(Node::Bound(2));
    let result = input.node(Node::App(applied, major));
    let family = input.node(Node::Bound(1));
    let open_type = input.node(Node::App(family, result));
    let bound = input.node(Node::Bound(0));
    let domain = input.node(Node::App(bound, point));
    let predicate = input.node(Node::Pi(carrier, type0));
    let ty = input.node(Node::Pi(domain, open_type));
    let ty = input.node(Node::Pi(predicate, ty));
    let ty = input.node(Node::Pi(poly, ty));
    let value = input.node(Node::Lam(domain, bound));
    let value = input.node(Node::Lam(predicate, value));
    let value = input.node(Node::Lam(poly, value));
    let name = input.str_name(0, "polyRecursorAtVariable");
    input.declare(Declaration::Definition {
        signature: Signature { name, params: vec![u], ty },
        value,
        hints: Hints::Abbrev,
        safety: Safety::Safe,
    })?;
    input.flush()
}

/// `Poly.{u}` can be a proposition, so its variable is not η-expanded, as in con-leche, and
/// the recursor stays stuck. Stock Lean expands it and accepts the definition.
#[test]
fn recursor_at_a_variable_major_needs_a_never_zero_instance() {
    rules::configure(Rules::LEAN_4_37);
    let error = recursor_at_variable(|_, parameter, _| parameter).unwrap_err();
    assert!(
        matches!(error.exception(), leap_kernel::error::KernelException::DeclTypeMismatch { .. }),
        "{error}"
    );
}

/// `Poly.{1}` is data, so its variable is η-expanded and the recursor reduces.
#[test]
fn recursor_at_a_variable_major_of_a_data_instance_reduces() {
    rules::configure(Rules::LEAN_4_37);
    recursor_at_variable(|_, _, one| one).unwrap();
}

/// `Poly.{u+1}` is data at every instance, so its variable is η-expanded and the recursor reduces.
#[test]
fn recursor_at_a_variable_major_of_a_successor_instance_reduces() {
    rules::configure(Rules::LEAN_4_37);
    recursor_at_variable(|input, parameter, _| input.level(Univ::Succ(parameter))).unwrap();
}
