//! Differential & soundness tests for generalized dependent unit-like conversion
//! (`#16896`, stock `type_checker::is_unit_like` / `is_def_eq_unit_like`).

use leap_kernel::{
    declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature},
    env::Hints,
    parse::Input,
    term::{Expr, Name, Node, Univ, universe_args},
};
use std::num::NonZeroUsize;

fn sig(name: Name, params: Vec<Name>, ty: Expr) -> Signature {
    Signature { name, params, ty }
}

fn c(input: &mut Input, name: Name, ls: &[u32]) -> Expr {
    input.node(Node::Const(name, universe_args(ls)))
}

fn app(input: &mut Input, f: Expr, a: Expr) -> Expr {
    input.node(Node::App(f, a))
}

fn apps(input: &mut Input, f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |acc, &a| app(input, acc, a))
}

fn pi(input: &mut Input, dom: Expr, body: Expr) -> Expr {
    input.node(Node::Pi(dom, body))
}

fn bvar(input: &mut Input, i: u32) -> Expr {
    input.node(Node::Bound(i))
}

fn declare_eq(input: &mut Input) -> (Name, Name) {
    let u = input.str_name(0, "u");
    let lu = input.level(Univ::Param(u));
    let prop = input.node(Node::Sort(0));
    let sort_u = input.node(Node::Sort(lu));
    let eq = input.str_name(0, "Eq");
    let refl = input.str_name(eq, "refl");
    let b0 = bvar(input, 0);
    let b1 = bvar(input, 1);
    let eq_c = c(input, eq, &[lu]);
    let eq_ty_2 = pi(input, b1, prop);
    let eq_ty_1 = pi(input, b0, eq_ty_2);
    let eq_ty = pi(input, sort_u, eq_ty_1);
    let refl_ret = apps(input, eq_c, &[b1, b0, b0]);
    let refl_ty_1 = pi(input, b0, refl_ret);
    let refl_ty = pi(input, sort_u, refl_ty_1);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 2,
            types: vec![Inductive {
                signature: sig(eq, vec![u], eq_ty),
                indices: 1,
                constructors: vec![Constructor {
                    signature: sig(refl, vec![u], refl_ty),
                    fields: 0,
                    unsafe_: false,
                }],
                unsafe_: false,
                is_impredicative: false,
                is_k: true,
                has_projections: false,
                has_eta: false,
                has_large_elim: true,
            }],
        }))
        .unwrap();
    (eq, refl)
}

fn assert_defeq_on_both_paths(input: &mut Input, eq: Name, refl: Name, ty_u: u32, ty: Expr, a: Expr, b: Expr, expected: bool, label: &str) {
    // 1. Direct query API (`decl_meta.is_empty()` / on-demand path)
    assert_eq!(
        input.is_def_eq_under(vec![], a, b, 0).unwrap(),
        expected,
        "{label}: query is_def_eq_under mismatch"
    );
    assert_eq!(
        input.is_def_eq_under(vec![], b, a, 0).unwrap(),
        expected,
        "{label}: symmetric query is_def_eq_under mismatch"
    );
    // 2. Checked theorem via `Eq.refl` through worker path
    let cp = input.checkpoint().unwrap();
    let eq_c = c(input, eq, &[ty_u]);
    let refl_c = c(input, refl, &[ty_u]);
    let thm_ty = apps(input, eq_c, &[ty, a, b]);
    let thm_val = apps(input, refl_c, &[ty, a]);
    let name = input.str_name(0, &format!("check_{label}"));
    let res = input
        .declare(Declaration::Theorem {
            signature: sig(name, vec![], thm_ty),
            value: thm_val,
        })
        .and_then(|()| input.flush());
    assert_eq!(res.is_ok(), expected, "{label}: theorem Eq.refl verdict mismatch: {res:?}");
    input.rollback(cp).unwrap();
}

/// Dependent unit-like structures:
/// - `PUnit : Type` (0 fields, `has_eta = true`)
/// - `SubU : Type` with dependent fields `(val : PUnit) (h : Pred val)` where `Pred : PUnit → Prop`
/// - `PiU := ∀ (n : Data), SubU` (dependent arrow into a unit-like type)
/// - `NestedU : Type` with fields `(f : PiU) (p : P) (u : PUnit)`
/// All four are unit-like in Lean 4.38: any two locals of the same type are definitionally equal,
/// while terms of distinct unit-like types are not.
#[test]
fn dependent_structures_and_arrows_into_unit_like_are_convertible() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let (eq, refl) = declare_eq(&mut input);
    let one = input.level(Univ::Succ(0));
    let prop = input.node(Node::Sort(0));
    let type0 = input.node(Node::Sort(one));
    let b0 = bvar(&mut input, 0);

    // Axioms `Data : Type`, `P : Prop`.
    let data = input.str_name(0, "Data");
    let p_ax = input.str_name(0, "P");
    input.declare(Declaration::Axiom { signature: sig(data, vec![], type0), unsafe_: false }).unwrap();
    input.declare(Declaration::Axiom { signature: sig(p_ax, vec![], prop), unsafe_: false }).unwrap();
    let data_c = c(&mut input, data, &[]);
    let p_c = c(&mut input, p_ax, &[]);

    // `PUnit : Type | mk : PUnit` (`has_projections = true, has_eta = true`)
    let punit = input.str_name(0, "PUnit");
    let punit_mk = input.str_name(punit, "mk");
    let punit_c = c(&mut input, punit, &[]);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: sig(punit, vec![], type0),
                indices: 0,
                constructors: vec![Constructor {
                    signature: sig(punit_mk, vec![], punit_c),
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
        }))
        .unwrap();

    // `Pred : PUnit → Prop`
    let pred = input.str_name(0, "Pred");
    let pred_ty = pi(&mut input, punit_c, prop);
    input.declare(Declaration::Axiom { signature: sig(pred, vec![], pred_ty), unsafe_: false }).unwrap();
    let pred_c = c(&mut input, pred, &[]);

    // `SubU : Type | mk : (val : PUnit) → Pred val → SubU` (dependent Prop field!)
    let subu = input.str_name(0, "SubU");
    let subu_mk = input.str_name(subu, "mk");
    let subu_c = c(&mut input, subu, &[]);
    let pred_b0 = app(&mut input, pred_c, b0);
    let subu_mk_ty_1 = pi(&mut input, pred_b0, subu_c);
    let subu_mk_ty = pi(&mut input, punit_c, subu_mk_ty_1);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: sig(subu, vec![], type0),
                indices: 0,
                constructors: vec![Constructor {
                    signature: sig(subu_mk, vec![], subu_mk_ty),
                    fields: 2,
                    unsafe_: false,
                }],
                unsafe_: false,
                is_impredicative: false,
                is_k: false,
                has_projections: true,
                has_eta: true,
                has_large_elim: true,
            }],
        }))
        .unwrap();

    // `PiU : Type := Data → SubU` (arrow whose codomain is unit-like)
    let piu = input.str_name(0, "PiU");
    let piu_val = pi(&mut input, data_c, subu_c);
    input
        .declare(Declaration::Definition {
            signature: sig(piu, vec![], type0),
            value: piu_val,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .unwrap();
    let piu_c = c(&mut input, piu, &[]);

    // `NestedU : Type | mk : PiU → P → PUnit → NestedU`
    let nested = input.str_name(0, "NestedU");
    let nested_mk = input.str_name(nested, "mk");
    let nested_c = c(&mut input, nested, &[]);
    let nested_mk_ty_2 = pi(&mut input, punit_c, nested_c);
    let nested_mk_ty_1 = pi(&mut input, p_c, nested_mk_ty_2);
    let nested_mk_ty = pi(&mut input, piu_c, nested_mk_ty_1);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: sig(nested, vec![], type0),
                indices: 0,
                constructors: vec![Constructor {
                    signature: sig(nested_mk, vec![], nested_mk_ty),
                    fields: 3,
                    unsafe_: false,
                }],
                unsafe_: false,
                is_impredicative: false,
                is_k: false,
                has_projections: true,
                has_eta: true,
                has_large_elim: true,
            }],
        }))
        .unwrap();

    // Generic parameterized structure `Box (α : Type) | mk : α → Box α` (`params = 1, has_eta = true`):
    // `Box PUnit` is unit-like while `Box Data` is not (exercises `is_unit_like_core`'s parameter loop for both results).
    let b1 = bvar(&mut input, 1);
    let gbox = input.str_name(0, "Box");
    let gbox_mk = input.str_name(gbox, "mk");
    let gbox_c = c(&mut input, gbox, &[]);
    let gbox_ty = pi(&mut input, type0, type0);
    let gbox_b1 = app(&mut input, gbox_c, b1);
    let gbox_mk_inner = pi(&mut input, b0, gbox_b1);
    let gbox_mk_ty = pi(&mut input, type0, gbox_mk_inner);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 1,
            types: vec![Inductive {
                signature: sig(gbox, vec![], gbox_ty),
                indices: 0,
                constructors: vec![Constructor {
                    signature: sig(gbox_mk, vec![], gbox_mk_ty),
                    fields: 1,
                    unsafe_: false,
                }],
                unsafe_: false,
                is_impredicative: false,
                is_k: false,
                has_projections: true,
                has_eta: true,
                has_large_elim: true,
            }],
        }))
        .unwrap();
    let box_punit = app(&mut input, gbox_c, punit_c);
    let box_data = app(&mut input, gbox_c, data_c);

    // Two distinct axioms for each of `PUnit`, `SubU`, `PiU`, `NestedU`, `Box PUnit`, `Box Data`.
    let mk_pair = |input: &mut Input, prefix: &str, ty: Expr| {
        let a = input.str_name(0, &format!("{prefix}_a"));
        let b = input.str_name(0, &format!("{prefix}_b"));
        input.declare(Declaration::Axiom { signature: sig(a, vec![], ty), unsafe_: false }).unwrap();
        input.declare(Declaration::Axiom { signature: sig(b, vec![], ty), unsafe_: false }).unwrap();
        (c(input, a, &[]), c(input, b, &[]))
    };
    let (u1, u2) = mk_pair(&mut input, "u", punit_c);
    let (s1, s2) = mk_pair(&mut input, "s", subu_c);
    let (f1, f2) = mk_pair(&mut input, "f", piu_c);
    let (n1, n2) = mk_pair(&mut input, "n", nested_c);
    let (bu1, bu2) = mk_pair(&mut input, "bu", box_punit);
    let (bd1, bd2) = mk_pair(&mut input, "bd", box_data);
    input.flush().unwrap();

    assert_defeq_on_both_paths(&mut input, eq, refl, one, punit_c, u1, u2, true, "punit");
    assert_defeq_on_both_paths(&mut input, eq, refl, one, subu_c, s1, s2, true, "subu_dep_prop");
    assert_defeq_on_both_paths(&mut input, eq, refl, one, piu_c, f1, f2, true, "pi_into_subu");
    assert_defeq_on_both_paths(&mut input, eq, refl, one, nested_c, n1, n2, true, "nested_unit_like");
    assert_defeq_on_both_paths(&mut input, eq, refl, one, box_punit, bu1, bu2, true, "box_punit");
    assert_defeq_on_both_paths(&mut input, eq, refl, one, box_data, bd1, bd2, false, "box_data");

    // Repeated query stays true; single-Engine `Store::unit_like` hit/rollback coverage is in `nbe::tests`.
    assert!(input.is_def_eq_under(vec![], n1, n2, 0).unwrap());

    // Distinct unit-like types are NOT convertible with each other, and types themselves are NOT unit-like.
    assert!(!input.is_def_eq_under(vec![], u1, s1, 0).unwrap());
    assert!(!input.is_def_eq_under(vec![], punit_c, subu_c, 0).unwrap());
}

/// Negative controls:
/// - `DataBox` (has a non-Prop, non-unit-like `Data` field) is NOT unit-like;
/// - `NoEtaUnit` (0-field `Type` structure with `has_eta = false`) is NOT unit-like on either path;
/// - `WrapNoEta` (`has_eta = true`, field of type `NoEtaUnit`) is NOT unit-like;
/// - A failing (`false`) probe does not affect subsequent queries.
#[test]
fn non_unit_like_and_disabled_eta_structures_are_not_convertible() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let (eq, refl) = declare_eq(&mut input);
    let one = input.level(Univ::Succ(0));
    let type0 = input.node(Node::Sort(one));

    let data = input.str_name(0, "Data");
    input.declare(Declaration::Axiom { signature: sig(data, vec![], type0), unsafe_: false }).unwrap();
    let data_c = c(&mut input, data, &[]);

    // `DataBox : Type | mk : Data → DataBox` (`has_eta = true`, non-unit-like field)
    let dbox = input.str_name(0, "DataBox");
    let dbox_mk = input.str_name(dbox, "mk");
    let dbox_c = c(&mut input, dbox, &[]);
    let dbox_mk_ty = pi(&mut input, data_c, dbox_c);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: sig(dbox, vec![], type0),
                indices: 0,
                constructors: vec![Constructor { signature: sig(dbox_mk, vec![], dbox_mk_ty), fields: 1, unsafe_: false }],
                unsafe_: false,
                is_impredicative: false,
                is_k: false,
                has_projections: true,
                has_eta: true,
                has_large_elim: true,
            }],
        }))
        .unwrap();

    // `NoEtaUnit : Type | mk : NoEtaUnit` (`has_projections = true, has_eta = false`)
    let no_eta = input.str_name(0, "NoEtaUnit");
    let no_eta_mk = input.str_name(no_eta, "mk");
    let no_eta_c = c(&mut input, no_eta, &[]);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: sig(no_eta, vec![], type0),
                indices: 0,
                constructors: vec![Constructor { signature: sig(no_eta_mk, vec![], no_eta_c), fields: 0, unsafe_: false }],
                unsafe_: false,
                is_impredicative: false,
                is_k: false,
                has_projections: true,
                has_eta: false,
                has_large_elim: true,
            }],
        }))
        .unwrap();

    // `WrapNoEta : Type | mk : NoEtaUnit → WrapNoEta` (`has_eta = true`, field has `has_eta = false`)
    let wrap = input.str_name(0, "WrapNoEta");
    let wrap_mk = input.str_name(wrap, "mk");
    let wrap_c = c(&mut input, wrap, &[]);
    let wrap_mk_ty = pi(&mut input, no_eta_c, wrap_c);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: sig(wrap, vec![], type0),
                indices: 0,
                constructors: vec![Constructor { signature: sig(wrap_mk, vec![], wrap_mk_ty), fields: 1, unsafe_: false }],
                unsafe_: false,
                is_impredicative: false,
                is_k: false,
                has_projections: true,
                has_eta: true,
                has_large_elim: true,
            }],
        }))
        .unwrap();

    // Control unit-like `GoodUnit : Type | mk : GoodUnit` (`has_eta = true`)
    let good = input.str_name(0, "GoodUnit");
    let good_mk = input.str_name(good, "mk");
    let good_c = c(&mut input, good, &[]);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: sig(good, vec![], type0),
                indices: 0,
                constructors: vec![Constructor { signature: sig(good_mk, vec![], good_c), fields: 0, unsafe_: false }],
                unsafe_: false,
                is_impredicative: false,
                is_k: false,
                has_projections: true,
                has_eta: true,
                has_large_elim: true,
            }],
        }))
        .unwrap();

    let mk_pair = |input: &mut Input, prefix: &str, ty: Expr| {
        let a = input.str_name(0, &format!("{prefix}_a"));
        let b = input.str_name(0, &format!("{prefix}_b"));
        input.declare(Declaration::Axiom { signature: sig(a, vec![], ty), unsafe_: false }).unwrap();
        input.declare(Declaration::Axiom { signature: sig(b, vec![], ty), unsafe_: false }).unwrap();
        (c(input, a, &[]), c(input, b, &[]))
    };
    let (d1, d2) = mk_pair(&mut input, "d", dbox_c);
    let (e1, e2) = mk_pair(&mut input, "e", no_eta_c);
    let (w1, w2) = mk_pair(&mut input, "w", wrap_c);
    let (g1, g2) = mk_pair(&mut input, "g", good_c);
    input.flush().unwrap();

    assert_defeq_on_both_paths(&mut input, eq, refl, one, dbox_c, d1, d2, false, "data_box");
    assert_defeq_on_both_paths(&mut input, eq, refl, one, no_eta_c, e1, e2, false, "no_eta_unit");
    assert_defeq_on_both_paths(&mut input, eq, refl, one, wrap_c, w1, w2, false, "wrap_no_eta");
    // Repeated negative query stays false, and good control still passes.
    assert!(!input.is_def_eq_under(vec![], w1, w2, 0).unwrap());
    assert_defeq_on_both_paths(&mut input, eq, refl, one, good_c, g1, g2, true, "good_unit");
}
