//! In Lean 4.38, a non-recursive Prop structure with `has_eta = true` (and
//! `has_projections = true`, `has_large_elim = true`) DOES eta-expand at a
//! variable major during iota reduction, while the same structure with
//! `has_eta = false` (or an opaque function of the major) stays stuck.
use leap_kernel::{
    declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature},
    env::{Hints, Kind},
    parse::Input,
    term::{Expr, Name, Node, Univ, universe_args},
};
use std::num::NonZeroUsize;

fn constant(input: &mut Input, name: Name, levels: &[u32]) -> Expr {
    input.node(Node::Const(name, universe_args(levels)))
}

fn apps(input: &mut Input, head: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(head, |f, &a| input.node(Node::App(f, a)))
}

fn plain(name: Name, ty: Expr) -> Signature {
    Signature { name, params: vec![], ty }
}

#[test]
fn proof_structure_with_has_eta_reduces_at_a_variable_major() {
    assert!(accepts(false, true), "a has_eta=true Prop structure recursor must reduce at a variable major in 4.38");
}

#[test]
fn proof_structure_without_has_eta_stays_stuck_at_a_variable_major() {
    assert!(!accepts(false, false), "a has_eta=false Prop structure recursor must stay stuck at a variable major");
}

/// The same definition at an opaque function of the major, which never reduces.
#[test]
fn opaque_function_of_the_major_stays_stuck() {
    assert!(!accepts(true, true));
}

fn accepts(stuck_control: bool, has_eta: bool) -> bool {
    let mut input = Input::new(NonZeroUsize::MIN);
    let zero = input.level(Univ::Zero);
    let one = input.level(Univ::Succ(zero));
    let prop = input.node(Node::Sort(zero));
    let type0 = input.node(Node::Sort(one));

    // structure Both (a b : Prop) : Prop where l : a; r : b
    let both = input.str_name(0, "Both");
    let mk = input.str_name(both, "mk");
    let head = constant(&mut input, both, &[]);
    let both_type = {
        let inner = input.node(Node::Pi(prop, prop));
        input.node(Node::Pi(prop, inner))
    };
    let mk_type = {
        let a3 = input.node(Node::Bound(3));
        let b2 = input.node(Node::Bound(2));
        let result = apps(&mut input, head, &[a3, b2]);
        let b1 = input.node(Node::Bound(1));
        let r = input.node(Node::Pi(b1, result));
        let l = input.node(Node::Pi(b1, r));
        let b = input.node(Node::Pi(prop, l));
        input.node(Node::Pi(prop, b))
    };
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 2,
            types: vec![Inductive {
                signature: plain(both, both_type),
                indices: 0,
                unsafe_: false,
                constructors: vec![Constructor { signature: plain(mk, mk_type), fields: 2, unsafe_: false }],
                is_impredicative: false,
                is_k: false,
                has_projections: true,
                has_eta,
                has_large_elim: has_eta,
            }],
        }))
        .unwrap();

    // axiom T : Type, axiom t0 : T
    let t_name = input.str_name(0, "T");
    let t0_name = input.str_name(0, "t0");
    input.declare(Declaration::Axiom { signature: plain(t_name, type0), unsafe_: false }).unwrap();
    let t = constant(&mut input, t_name, &[]);
    input.declare(Declaration::Axiom { signature: plain(t0_name, t), unsafe_: false }).unwrap();
    let t0 = constant(&mut input, t0_name, &[]);
    input.flush().unwrap();

    let rec_name = input.str_name(both, "rec");
    let recursor = input.get_decl(rec_name).unwrap();
    assert!(matches!(recursor.kind, Kind::Recursor { .. }));
    if !has_eta {
        // Without has_eta, Both : Prop cannot have has_large_elim, so Both.rec has 0 universe params and 0 rules.
        let Kind::Recursor { ref rules, .. } = recursor.kind else { unreachable!() };
        assert!(rules.is_empty());
        return false;
    }
    let rec = constant(&mut input, rec_name, &[one]);
    // axiom g (a b : Prop) : Both a b → T
    let g_name = input.str_name(0, "g");
    let g_type = {
        let a1 = input.node(Node::Bound(1));
        let a0 = input.node(Node::Bound(0));
        let subject = apps(&mut input, head, &[a1, a0]);
        let arrow = input.node(Node::Pi(subject, t));
        let b = input.node(Node::Pi(prop, arrow));
        input.node(Node::Pi(prop, b))
    };
    input.declare(Declaration::Axiom { signature: plain(g_name, g_type), unsafe_: false }).unwrap();
    let opaque = constant(&mut input, g_name, &[]);
    input.flush().unwrap();

    // def k (a b : Prop) (h : Both a b) (P : T → Type) (x : P t0) :
    //     P (Both.rec (motive := fun _ => T) (fun _ _ => t0) h) := x
    let b0 = input.node(Node::Bound(0));
    let b1 = input.node(Node::Bound(1));
    let b2 = input.node(Node::Bound(2));
    let b3 = input.node(Node::Bound(3));
    let b4 = input.node(Node::Bound(4));
    let h_type = apps(&mut input, head, &[b1, b0]);
    let p_type = input.node(Node::Pi(t, type0));
    let x_type = input.node(Node::App(b0, t0));
    let subject = apps(&mut input, head, &[b4, b3]);
    let motive = input.node(Node::Lam(subject, t));
    let minor = {
        let r = input.node(Node::Lam(b4, t0));
        input.node(Node::Lam(b4, r))
    };
    let reduced = if stuck_control {
        apps(&mut input, opaque, &[b4, b3, b2])
    } else {
        apps(&mut input, rec, &[b4, b3, motive, minor, b2])
    };
    let result = input.node(Node::App(b1, reduced));
    let ty = {
        let x = input.node(Node::Pi(x_type, result));
        let p = input.node(Node::Pi(p_type, x));
        let h = input.node(Node::Pi(h_type, p));
        let b = input.node(Node::Pi(prop, h));
        input.node(Node::Pi(prop, b))
    };
    let value = {
        let x = input.node(Node::Lam(x_type, b0));
        let p = input.node(Node::Lam(p_type, x));
        let h = input.node(Node::Lam(h_type, p));
        let b = input.node(Node::Lam(prop, h));
        input.node(Node::Lam(prop, b))
    };
    let name = input.str_name(0, "k");
    input
        .declare(Declaration::Definition { signature: plain(name, ty), value, hints: Hints::Abbrev, safety: Safety::Safe })
        .is_ok()
        && input.flush().is_ok()
}
