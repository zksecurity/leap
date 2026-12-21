//! Differential & soundness tests for partial recursor eta-expansion + iota
//! (`#12520`, stock `type_checker::eta_expand_iota_reduce_recursor` / `try_eta_expansion_core`).

use leap_kernel::{
    declaration::{Constructor, Declaration, Inductive, InductiveBlock, Signature},
    error::KernelException,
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

fn lam(input: &mut Input, dom: Expr, body: Expr) -> Expr {
    input.node(Node::Lam(dom, body))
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

/// Positive and negative controls for partial recursor eta-iota in both orientations:
/// 1. 1-binder (`PUnit.rec`) and 2-binder (`Pair.rec`) under-applied recursors against neutral axioms;
/// 2. Structure-eta partial recursor (`Pair.rec`) on non-unit codomain `A` against a neutral axiom;
/// 3. K-like partial recursors (`True2.rec` and `Eq.rec`) on non-unit codomain `A` against neutral
///    axioms, plus stuck-K negative controls (`Eq A a0 a1` with distinct right index and bare `Eq.rec`)
///    where opening succeeds and `iota` returns `None`.
#[test]
fn partial_recursor_eta_iota_structure_and_k_in_both_orientations() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let (eq, refl) = declare_eq(&mut input);
    let one = input.level(Univ::Succ(0));
    let prop = input.node(Node::Sort(0));
    let type0 = input.node(Node::Sort(one));
    let b0 = bvar(&mut input, 0);
    let b1 = bvar(&mut input, 1);

    // `A : Type`, `a0 : A`, `a1 : A`
    let a_ty_n = input.str_name(0, "A");
    let a0_n = input.str_name(0, "a0");
    let a1_n = input.str_name(0, "a1");
    input.declare(Declaration::Axiom { signature: sig(a_ty_n, vec![], type0), unsafe_: false }).unwrap();
    let a_ty = c(&mut input, a_ty_n, &[]);
    input.declare(Declaration::Axiom { signature: sig(a0_n, vec![], a_ty), unsafe_: false }).unwrap();
    let a0 = c(&mut input, a0_n, &[]);
    input.declare(Declaration::Axiom { signature: sig(a1_n, vec![], a_ty), unsafe_: false }).unwrap();
    let a1 = c(&mut input, a1_n, &[]);

    // `PUnit : Type | mk : PUnit` (`has_eta = true`)
    let punit = input.str_name(0, "PUnit");
    let punit_mk = input.str_name(punit, "mk");
    let punit_c = c(&mut input, punit, &[]);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: sig(punit, vec![], type0),
                indices: 0,
                constructors: vec![Constructor { signature: sig(punit_mk, vec![], punit_c), fields: 0, unsafe_: false }],
                unsafe_: false,
                is_impredicative: false,
                is_k: false,
                has_projections: true,
                has_eta: true,
                has_large_elim: true,
            }],
        }))
        .unwrap();
    let punit_mk_c = c(&mut input, punit_mk, &[]);
    let punit_rec_n = input.str_name(punit, "rec");
    let punit_rec = c(&mut input, punit_rec_n, &[one]);

    // `Pair : Type | mk : A → A → Pair` (`has_eta = true`, non-unit)
    let pair = input.str_name(0, "Pair");
    let pair_mk = input.str_name(pair, "mk");
    let pair_c = c(&mut input, pair, &[]);
    let pair_mk_ty_1 = pi(&mut input, a_ty, pair_c);
    let pair_mk_ty = pi(&mut input, a_ty, pair_mk_ty_1);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: sig(pair, vec![], type0),
                indices: 0,
                constructors: vec![Constructor { signature: sig(pair_mk, vec![], pair_mk_ty), fields: 2, unsafe_: false }],
                unsafe_: false,
                is_impredicative: false,
                is_k: false,
                has_projections: true,
                has_eta: true,
                has_large_elim: true,
            }],
        }))
        .unwrap();
    let pair_mk_c = c(&mut input, pair_mk, &[]);
    let pair_rec_n = input.str_name(pair, "rec");
    let pair_rec = c(&mut input, pair_rec_n, &[one]);

    // `True2 : Prop | intro : True2` (`is_k = true, has_eta = false, has_large_elim = true`)
    let true2 = input.str_name(0, "True2");
    let true2_mk = input.str_name(true2, "intro");
    let true2_c = c(&mut input, true2, &[]);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: sig(true2, vec![], prop),
                indices: 0,
                constructors: vec![Constructor { signature: sig(true2_mk, vec![], true2_c), fields: 0, unsafe_: false }],
                unsafe_: false,
                is_impredicative: false,
                is_k: true,
                has_projections: false,
                has_eta: false,
                has_large_elim: true,
            }],
        }))
        .unwrap();
    let true2_mk_c = c(&mut input, true2_mk, &[]);
    let true2_rec_n = input.str_name(true2, "rec");
    let true2_rec = c(&mut input, true2_rec_n, &[one]);

    // Neutral function axioms (NOT lambdas!) for non-lambda orientation testing.
    let f_u_n = input.str_name(0, "f_u");
    let f_u_ty = pi(&mut input, punit_c, punit_c);
    input.declare(Declaration::Axiom { signature: sig(f_u_n, vec![], f_u_ty), unsafe_: false }).unwrap();
    let f_u = c(&mut input, f_u_n, &[]);

    let g_2_n = input.str_name(0, "g_2");
    let minor_ty_1 = pi(&mut input, a_ty, punit_c);
    let minor_ty = pi(&mut input, a_ty, minor_ty_1);
    let g_2_ty_1 = pi(&mut input, pair_c, punit_c);
    let g_2_ty = pi(&mut input, minor_ty, g_2_ty_1);
    input.declare(Declaration::Axiom { signature: sig(g_2_n, vec![], g_2_ty), unsafe_: false }).unwrap();
    let g_2 = c(&mut input, g_2_n, &[]);

    let f_pair_n = input.str_name(0, "f_pair");
    let pair_to_a = pi(&mut input, pair_c, a_ty);
    input.declare(Declaration::Axiom { signature: sig(f_pair_n, vec![], pair_to_a), unsafe_: false }).unwrap();
    let f_pair = c(&mut input, f_pair_n, &[]);

    let f_true2_n = input.str_name(0, "f_true2");
    let true2_to_a = pi(&mut input, true2_c, a_ty);
    input.declare(Declaration::Axiom { signature: sig(f_true2_n, vec![], true2_to_a), unsafe_: false }).unwrap();
    let f_true2 = c(&mut input, f_true2_n, &[]);

    let eq_c = c(&mut input, eq, &[one]);
    let eq_a0_a0 = apps(&mut input, eq_c, &[a_ty, a0, a0]);
    let eq_a0_a1 = apps(&mut input, eq_c, &[a_ty, a0, a1]);
    let f_eq_a_n = input.str_name(0, "f_eq_a");
    let eq_a0_a0_to_a = pi(&mut input, eq_a0_a0, a_ty);
    input.declare(Declaration::Axiom { signature: sig(f_eq_a_n, vec![], eq_a0_a0_to_a), unsafe_: false }).unwrap();
    let f_eq_a = c(&mut input, f_eq_a_n, &[]);

    let g_eq_stuck_n = input.str_name(0, "g_eq_stuck");
    let eq_a0_a1_to_a = pi(&mut input, eq_a0_a1, a_ty);
    input.declare(Declaration::Axiom { signature: sig(g_eq_stuck_n, vec![], eq_a0_a1_to_a), unsafe_: false }).unwrap();
    let g_eq_stuck = c(&mut input, g_eq_stuck_n, &[]);

    let eq_rec_n = input.str_name(eq, "rec");
    let eq_rec = c(&mut input, eq_rec_n, &[one, one]);
    let eq_rec_ty = input.infer_under(vec![], eq_rec, 0).unwrap();
    let g_bare_eq_n = input.str_name(0, "g_bare_eq");
    input.declare(Declaration::Axiom { signature: sig(g_bare_eq_n, vec![], eq_rec_ty), unsafe_: false }).unwrap();
    let g_bare_eq = c(&mut input, g_bare_eq_n, &[]);
    input.flush().unwrap();

    // Case 1: 1-binder partial `PUnit.rec (fun _ => PUnit) PUnit.mk` vs neutral `f_u`, BOTH orientations.
    let punit_motive = lam(&mut input, punit_c, punit_c);
    let rec_punit = apps(&mut input, punit_rec, &[punit_motive, punit_mk_c]);
    assert!(input.is_def_eq_under(vec![], f_u, rec_punit, 0).unwrap());
    assert!(input.is_def_eq_under(vec![], rec_punit, f_u, 0).unwrap());

    // Case 2: 2-binder partial `Pair.rec (fun _ => PUnit)` (missing minor + major) vs neutral `g_2`, BOTH orientations.
    let pair_punit_motive = lam(&mut input, pair_c, punit_c);
    let rec_pair_2 = app(&mut input, pair_rec, pair_punit_motive);
    assert!(input.is_def_eq_under(vec![], g_2, rec_pair_2, 0).unwrap());
    assert!(input.is_def_eq_under(vec![], rec_pair_2, g_2, 0).unwrap());

    // Case 3: Genuine non-unit codomain `A`, non-lambda, distinct heads!
    // Neutral axiom `f_pair : Pair → A` vs partial `Pair.rec (fun _ => A) (fun x y => f_pair (Pair.mk x y))`:
    // `conv_spine` fails (distinct heads `f_pair` vs `Pair.rec`), `conv_unit` fails (`A` not unit-like),
    // `conv_eta` does not fire (neither is `Lam`); ONLY partial recursor eta-iota + structure eta succeeds!
    let pair_a_motive = lam(&mut input, pair_c, a_ty);
    let pair_mk_xy = apps(&mut input, pair_mk_c, &[b1, b0]);
    let f_pair_mk_xy = app(&mut input, f_pair, pair_mk_xy);
    let minor_f_pair_1 = lam(&mut input, a_ty, f_pair_mk_xy);
    let minor_f_pair = lam(&mut input, a_ty, minor_f_pair_1);
    let rec_f_pair = apps(&mut input, pair_rec, &[pair_a_motive, minor_f_pair]);
    assert!(input.is_def_eq_under(vec![], f_pair, rec_f_pair, 0).unwrap());
    assert!(input.is_def_eq_under(vec![], rec_f_pair, f_pair, 0).unwrap());

    // Negative control on same non-unit codomain `A`: `f_pair` vs `Pair.rec (fun _ => A) (fun _ _ => a0)` -> FALSE.
    let minor_const_a0_1 = lam(&mut input, a_ty, a0);
    let minor_const_a0 = lam(&mut input, a_ty, minor_const_a0_1);
    let rec_const_a0 = apps(&mut input, pair_rec, &[pair_a_motive, minor_const_a0]);
    assert!(!input.is_def_eq_under(vec![], f_pair, rec_const_a0, 0).unwrap());
    assert!(!input.is_def_eq_under(vec![], rec_const_a0, f_pair, 0).unwrap());

    // Checked theorem via `Eq.refl` on `f_pair = rec_f_pair` (worker path).
    let refl_c = c(&mut input, refl, &[one]);
    let thm_ty = apps(&mut input, eq_c, &[pair_to_a, f_pair, rec_f_pair]);
    let thm_val = apps(&mut input, refl_c, &[pair_to_a, f_pair]);
    let thm_name = input.str_name(0, "pair_rec_partial_eq");
    input
        .declare(Declaration::Theorem { signature: sig(thm_name, vec![], thm_ty), value: thm_val })
        .and_then(|()| input.flush())
        .unwrap();

    // Case 4: K-like partial recursor (`True2.rec`, `is_k = true, has_eta = false`) on non-unit `A`,
    // distinct heads, non-lambda! Neutral axiom `f_true2 : True2 → A` vs
    // `True2.rec (fun _ => A) (f_true2 True2.intro)`: opens `t : True2`, iota reduces to
    // `f_true2 True2.intro`, and `f_true2 t =?= f_true2 True2.intro` succeeds by proof irrelevance on `True2`!
    let true2_motive = lam(&mut input, true2_c, a_ty);
    let f_true2_intro = app(&mut input, f_true2, true2_mk_c);
    let k_rec_f = apps(&mut input, true2_rec, &[true2_motive, f_true2_intro]);
    let k_rec_a0 = apps(&mut input, true2_rec, &[true2_motive, a0]);
    assert!(input.is_def_eq_under(vec![], f_true2, k_rec_f, 0).unwrap());
    assert!(input.is_def_eq_under(vec![], k_rec_f, f_true2, 0).unwrap());
    assert!(!input.is_def_eq_under(vec![], f_true2, k_rec_a0, 0).unwrap());
    assert!(!input.is_def_eq_under(vec![], k_rec_a0, f_true2, 0).unwrap());

    // Case 5: K-like `Eq.rec` on non-unit codomain `A` (matches stock `tests/elab/12520_2.lean`):
    // - Positive: `f_eq_a : Eq A a0 a0 → A` vs `@Eq.rec A a0 (fun _ _ => A) (f_eq_a (Eq.refl A a0)) a0`
    //   in both orientations and via checked `Eq.refl` theorem.
    // - Stuck K negative controls (`iota` returns `None` after opening all binders):
    //   1. Distinct right index `a1`: `g_eq_stuck : Eq A a0 a1 → A` vs `@Eq.rec A a0 (fun _ _ => A) a0 a1`
    //      returns `false` in both orientations and rejects `Eq.refl` with `DeclTypeMismatch`.
    //   2. Bare `Eq.rec.{1, 1}` vs neutral `g_bare_eq` of the same type returns `false` in both orientations.
    let eq_a0_b0 = apps(&mut input, eq_c, &[a_ty, a0, b0]);
    let eq_motive_inner = lam(&mut input, eq_a0_b0, a_ty);
    let eq_motive = lam(&mut input, a_ty, eq_motive_inner);
    let refl_a0 = apps(&mut input, refl_c, &[a_ty, a0]);
    let minor_f_eq = app(&mut input, f_eq_a, refl_a0);
    let eq_rec_partial = apps(&mut input, eq_rec, &[a_ty, a0, eq_motive, minor_f_eq, a0]);
    assert!(input.is_def_eq_under(vec![], f_eq_a, eq_rec_partial, 0).unwrap());
    assert!(input.is_def_eq_under(vec![], eq_rec_partial, f_eq_a, 0).unwrap());

    let eq_thm_ty = apps(&mut input, eq_c, &[eq_a0_a0_to_a, f_eq_a, eq_rec_partial]);
    let eq_thm_val = apps(&mut input, refl_c, &[eq_a0_a0_to_a, f_eq_a]);
    let eq_thm_name = input.str_name(0, "eq_rec_k_partial_ok");
    input
        .declare(Declaration::Theorem { signature: sig(eq_thm_name, vec![], eq_thm_ty), value: eq_thm_val })
        .and_then(|()| input.flush())
        .unwrap();

    let eq_rec_stuck = apps(&mut input, eq_rec, &[a_ty, a0, eq_motive, a0, a1]);
    assert!(!input.is_def_eq_under(vec![], g_eq_stuck, eq_rec_stuck, 0).unwrap());
    assert!(!input.is_def_eq_under(vec![], eq_rec_stuck, g_eq_stuck, 0).unwrap());

    let cp = input.checkpoint().unwrap();
    let bad_thm_ty = apps(&mut input, eq_c, &[eq_a0_a1_to_a, g_eq_stuck, eq_rec_stuck]);
    let bad_thm_val = apps(&mut input, refl_c, &[eq_a0_a1_to_a, g_eq_stuck]);
    let bad_thm_name = input.str_name(0, "eq_rec_k_stuck_reject");
    let err = input
        .declare(Declaration::Theorem { signature: sig(bad_thm_name, vec![], bad_thm_ty), value: bad_thm_val })
        .and_then(|()| input.flush())
        .unwrap_err();
    assert!(matches!(err.exception(), KernelException::DeclTypeMismatch { .. }), "unexpected error: {err}");
    input.rollback(cp).unwrap();

    assert!(!input.is_def_eq_under(vec![], g_bare_eq, eq_rec, 0).unwrap());
    assert!(!input.is_def_eq_under(vec![], eq_rec, g_bare_eq, 0).unwrap());
}

/// Negative & guard controls:
/// 1. Mismatched domain (`t : Bool → PUnit` vs `PUnit.rec (fun _ => PUnit) PUnit.mk : PUnit → PUnit`)
///    rejected cleanly in BOTH orientations (never applies `t` to a `PUnit` variable!).
/// 2. Stock `else-if` control: `fun (_ : Bool) => PUnit.mk` vs `PUnit.rec ...` rejects cleanly in
///    BOTH orientations without retrying partial recursor expansion.
/// 3. Disabled `has_eta = false` (non-K) and rule-less `has_large_elim = false` recursors do NOT
///    trigger partial recursor eta-iota.
#[test]
fn partial_recursor_rejects_mismatched_domains_else_if_and_disabled_flags() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let one = input.level(Univ::Succ(0));
    let type0 = input.node(Node::Sort(one));

    // `Bool : Type | false | true`
    let bool_n = input.str_name(0, "Bool");
    let b_false = input.str_name(bool_n, "false");
    let b_true = input.str_name(bool_n, "true");
    let bool_c = c(&mut input, bool_n, &[]);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: sig(bool_n, vec![], type0),
                indices: 0,
                constructors: vec![
                    Constructor { signature: sig(b_false, vec![], bool_c), fields: 0, unsafe_: false },
                    Constructor { signature: sig(b_true, vec![], bool_c), fields: 0, unsafe_: false },
                ],
                unsafe_: false,
                is_impredicative: false,
                is_k: false,
                has_projections: false,
                has_eta: false,
                has_large_elim: true,
            }],
        }))
        .unwrap();

    // `PUnit : Type | mk : PUnit` (`has_eta = true`)
    let punit = input.str_name(0, "PUnit");
    let punit_mk = input.str_name(punit, "mk");
    let punit_c = c(&mut input, punit, &[]);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: sig(punit, vec![], type0),
                indices: 0,
                constructors: vec![Constructor { signature: sig(punit_mk, vec![], punit_c), fields: 0, unsafe_: false }],
                unsafe_: false,
                is_impredicative: false,
                is_k: false,
                has_projections: true,
                has_eta: true,
                has_large_elim: true,
            }],
        }))
        .unwrap();
    let punit_mk_c = c(&mut input, punit_mk, &[]);
    let punit_rec_n = input.str_name(punit, "rec");
    let punit_rec = c(&mut input, punit_rec_n, &[one]);

    // `NoEta : Type | mk : NoEta` (`has_projections = true, has_eta = false, has_large_elim = true`)
    let no_eta = input.str_name(0, "NoEta");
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
    let no_eta_rec_n = input.str_name(no_eta, "rec");
    let no_eta_rec = c(&mut input, no_eta_rec_n, &[one]);

    // `NoLarge : Type | mk : NoLarge` (`has_eta = true, has_large_elim = false` -> rule-less rec)
    let no_large = input.str_name(0, "NoLarge");
    let no_large_mk = input.str_name(no_large, "mk");
    let no_large_c = c(&mut input, no_large, &[]);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: sig(no_large, vec![], type0),
                indices: 0,
                constructors: vec![Constructor { signature: sig(no_large_mk, vec![], no_large_c), fields: 0, unsafe_: false }],
                unsafe_: false,
                is_impredicative: false,
                is_k: false,
                has_projections: true,
                has_eta: true,
                has_large_elim: false,
            }],
        }))
        .unwrap();
    let no_large_rec_n = input.str_name(no_large, "rec");
    let no_large_rec = c(&mut input, no_large_rec_n, &[]);

    // Axioms `t_bool : Bool → PUnit`, `A : Type`, `a0 : A`, `P : Prop`, `hp : P`.
    let t_bool_n = input.str_name(0, "t_bool");
    let bool_to_u = pi(&mut input, bool_c, punit_c);
    input.declare(Declaration::Axiom { signature: sig(t_bool_n, vec![], bool_to_u), unsafe_: false }).unwrap();
    let t_bool = c(&mut input, t_bool_n, &[]);

    let a_n = input.str_name(0, "A");
    let a0_n = input.str_name(0, "a0");
    input.declare(Declaration::Axiom { signature: sig(a_n, vec![], type0), unsafe_: false }).unwrap();
    let a_c = c(&mut input, a_n, &[]);
    input.declare(Declaration::Axiom { signature: sig(a0_n, vec![], a_c), unsafe_: false }).unwrap();
    let a0 = c(&mut input, a0_n, &[]);

    let p_n = input.str_name(0, "P");
    let hp_n = input.str_name(0, "hp");
    let prop = input.node(Node::Sort(0));
    input.declare(Declaration::Axiom { signature: sig(p_n, vec![], prop), unsafe_: false }).unwrap();
    let p_c = c(&mut input, p_n, &[]);
    input.declare(Declaration::Axiom { signature: sig(hp_n, vec![], p_c), unsafe_: false }).unwrap();
    let hp = c(&mut input, hp_n, &[]);
    input.flush().unwrap();

    // 1. Mismatched domain (`t_bool : Bool → PUnit` vs `PUnit.rec (fun _ => PUnit) PUnit.mk : PUnit → PUnit`)
    let punit_motive = lam(&mut input, punit_c, punit_c);
    let rec_punit = apps(&mut input, punit_rec, &[punit_motive, punit_mk_c]);
    assert!(!input.is_def_eq_under(vec![], t_bool, rec_punit, 0).unwrap());
    assert!(!input.is_def_eq_under(vec![], rec_punit, t_bool, 0).unwrap());

    // 2. Stock `else-if`: lambda with mismatched domain `fun (_ : Bool) => PUnit.mk` vs `rec_punit`
    let bad_lam = lam(&mut input, bool_c, punit_mk_c);
    assert!(!input.is_def_eq_under(vec![], bad_lam, rec_punit, 0).unwrap());
    assert!(!input.is_def_eq_under(vec![], rec_punit, bad_lam, 0).unwrap());

    // 3. Disabled `has_eta = false`: `NoEta.rec (fun _ => A) a0` does not eta-iota reduce against a lambda or neutral.
    let no_eta_motive = lam(&mut input, no_eta_c, a_c);
    let no_eta_rec_1 = apps(&mut input, no_eta_rec, &[no_eta_motive, a0]);
    let lam_const_a0 = lam(&mut input, no_eta_c, a0);
    assert!(!input.is_def_eq_under(vec![], lam_const_a0, no_eta_rec_1, 0).unwrap());
    assert!(!input.is_def_eq_under(vec![], no_eta_rec_1, lam_const_a0, 0).unwrap());

    // 4. Rule-less `has_large_elim = false`: `NoLarge.rec` has zero rules and stays stuck in WHNF on `NoLarge.mk`.
    let no_large_motive = lam(&mut input, no_large_c, p_c);
    let no_large_mk_c = c(&mut input, no_large_mk, &[]);
    let applied_no_large = apps(&mut input, no_large_rec, &[no_large_motive, hp, no_large_mk_c]);
    assert_eq!(input.whnf_under(vec![], applied_no_large, 0).unwrap(), applied_no_large);

    // Non-unit codomain `A` control: neutral `f_no_eta_a : NoEta → A` vs `NoEta.rec (fun _ => A) a0` is false.
    let f_no_eta_a_n = input.str_name(0, "f_no_eta_a");
    let no_eta_to_a = pi(&mut input, no_eta_c, a_c);
    input.declare(Declaration::Axiom { signature: sig(f_no_eta_a_n, vec![], no_eta_to_a), unsafe_: false }).unwrap();
    let f_no_eta_a = c(&mut input, f_no_eta_a_n, &[]);
    input.flush().unwrap();
    assert!(!input.is_def_eq_under(vec![], f_no_eta_a, no_eta_rec_1, 0).unwrap());
    assert!(!input.is_def_eq_under(vec![], no_eta_rec_1, f_no_eta_a, 0).unwrap());
}

/// Nested auxiliary recursor container gate vs generated rule count:
/// - `BoxNoLarge (α : Type) | mk : α → BoxNoLarge α` has `has_eta = true, has_large_elim = false`;
///   `TreeBad | leaf : TreeBad | node : BoxNoLarge TreeBad → TreeBad` has `has_large_elim = true`,
///   so `TreeBad.rec_1` has NON-EMPTY `rules` (`[BoxNoLarge.mk]`) while its restored container
///   `rec.induct = BoxNoLarge` has `has_large_elim = false`. Partial recursor eta-iota MUST NOT
///   fire on `TreeBad.rec_1` (matching stock `inductive.h:83`).
/// - Contrast `BoxLarge` (`has_eta = true, has_large_elim = true`) with `TreeGood`: `TreeGood.rec_1`
///   has BOTH non-empty `rules` AND `BoxLarge.has_large_elim = true`, so partial recursor eta-iota
///   fires cleanly in both orientations.
#[test]
fn nested_aux_recursor_container_has_large_elim_gate_vs_rules() {
    use leap_kernel::env::Kind;

    let mut input = Input::new(NonZeroUsize::MIN);
    let one = input.level(Univ::Succ(0));
    let type0 = input.node(Node::Sort(one));
    let b0 = bvar(&mut input, 0);
    let b1 = bvar(&mut input, 1);

    // `A : Type`, `a0 : A`
    let a_n = input.str_name(0, "A");
    let a0_n = input.str_name(0, "a0");
    input.declare(Declaration::Axiom { signature: sig(a_n, vec![], type0), unsafe_: false }).unwrap();
    let a_c = c(&mut input, a_n, &[]);
    input.declare(Declaration::Axiom { signature: sig(a0_n, vec![], a_c), unsafe_: false }).unwrap();
    let a0 = c(&mut input, a0_n, &[]);

    let declare_box_and_tree = |input: &mut Input, box_str: &str, tree_str: &str, box_large: bool| {
        let box_n = input.str_name(0, box_str);
        let box_mk = input.str_name(box_n, "mk");
        let box_c = c(input, box_n, &[]);
        let box_ty = pi(input, type0, type0);
        let box_b1 = app(input, box_c, b1);
        let box_mk_inner = pi(input, b0, box_b1);
        let box_mk_ty = pi(input, type0, box_mk_inner);
        input
            .declare(Declaration::Inductive(InductiveBlock {
                params: 1,
                types: vec![Inductive {
                    signature: sig(box_n, vec![], box_ty),
                    indices: 0,
                    constructors: vec![Constructor {
                        signature: sig(box_mk, vec![], box_mk_ty),
                        fields: 1,
                        unsafe_: false,
                    }],
                    unsafe_: false,
                    is_impredicative: false,
                    is_k: false,
                    has_projections: true,
                    has_eta: true,
                    has_large_elim: box_large,
                }],
            }))
            .unwrap();

        let tree_n = input.str_name(0, tree_str);
        let tree_leaf = input.str_name(tree_n, "leaf");
        let tree_node = input.str_name(tree_n, "node");
        let tree_c = c(input, tree_n, &[]);
        let box_tree = app(input, box_c, tree_c);
        let tree_node_ty = pi(input, box_tree, tree_c);
        input
            .declare(Declaration::Inductive(InductiveBlock {
                params: 0,
                types: vec![Inductive {
                    signature: sig(tree_n, vec![], type0),
                    indices: 0,
                    constructors: vec![
                        Constructor { signature: sig(tree_leaf, vec![], tree_c), fields: 0, unsafe_: false },
                        Constructor { signature: sig(tree_node, vec![], tree_node_ty), fields: 1, unsafe_: false },
                    ],
                    unsafe_: false,
                    is_impredicative: false,
                    is_k: false,
                    has_projections: false,
                    has_eta: false,
                    has_large_elim: true,
                }],
            }))
            .unwrap();
        let rec1_n = input.str_name(tree_n, "rec_1");
        (box_n, box_mk, box_tree, tree_c, rec1_n)
    };

    let (box_bad, box_bad_mk, box_bad_tree, tree_bad_c, rec1_bad_n) =
        declare_box_and_tree(&mut input, "BoxNoLarge", "TreeBad", false);
    let (box_good, box_good_mk, box_good_tree, tree_good_c, rec1_good_n) =
        declare_box_and_tree(&mut input, "BoxLarge", "TreeGood", true);
    input.flush().unwrap();

    // Confirm BOTH `TreeBad.rec_1` and `TreeGood.rec_1` have non-empty `rules` and restored `induct = Box*`.
    match &input.get_decl(rec1_bad_n).unwrap().kind {
        Kind::Recursor { rules, induct, .. } => {
            assert!(!rules.is_empty(), "TreeBad.rec_1 must have generated rules");
            assert_eq!(*induct, box_bad);
        }
        other => panic!("expected Recursor for TreeBad.rec_1, got {other:?}"),
    }
    match &input.get_decl(rec1_good_n).unwrap().kind {
        Kind::Recursor { rules, induct, .. } => {
            assert!(!rules.is_empty(), "TreeGood.rec_1 must have generated rules");
            assert_eq!(*induct, box_good);
        }
        other => panic!("expected Recursor for TreeGood.rec_1, got {other:?}"),
    }

    // Build neutral `f : Box Tree → A` and compare against partial `Tree.rec_1 m1 m2 leaf_m node_m mk_m`
    // where `mk_m := fun (t : Tree) (_ : A) => f (Box.mk Tree t)`:
    // - On `TreeGood.rec_1` (`BoxLarge.has_large_elim = true`): expands major `x : BoxLarge TreeGood`,
    //   reduces to `f (BoxLarge.mk TreeGood x.0)`, and `f x =?= f (BoxLarge.mk TreeGood x.0)` -> TRUE!
    // - On `TreeBad.rec_1` (`BoxNoLarge.has_large_elim = false`): container gate blocks partial recursor
    //   eta-iota -> FALSE in both orientations!
    for (label, box_mk, box_tree, tree_c, rec1_n, expected) in [
        ("bad", box_bad_mk, box_bad_tree, tree_bad_c, rec1_bad_n, false),
        ("good", box_good_mk, box_good_tree, tree_good_c, rec1_good_n, true),
    ] {
        let f_n = input.str_name(0, &format!("f_{label}"));
        let f_ty = pi(&mut input, box_tree, a_c);
        input.declare(Declaration::Axiom { signature: sig(f_n, vec![], f_ty), unsafe_: false }).unwrap();
        let f_c = c(&mut input, f_n, &[]);
        input.flush().unwrap();

        let rec1_c = c(&mut input, rec1_n, &[one]);
        let m1 = lam(&mut input, tree_c, a_c);
        let m2 = lam(&mut input, box_tree, a_c);
        let leaf_m = a0;
        let node_m_inner = lam(&mut input, a_c, a0);
        let node_m = lam(&mut input, box_tree, node_m_inner);
        let box_mk_c = c(&mut input, box_mk, &[]);
        let mk_arg = apps(&mut input, box_mk_c, &[tree_c, b1]);
        let f_mk_arg = app(&mut input, f_c, mk_arg);
        let mk_m_inner = lam(&mut input, a_c, f_mk_arg);
        let mk_m = lam(&mut input, tree_c, mk_m_inner);
        let partial_rec1 = apps(&mut input, rec1_c, &[m1, m2, leaf_m, node_m, mk_m]);

        assert_eq!(
            input.is_def_eq_under(vec![], f_c, partial_rec1, 0).unwrap(),
            expected,
            "{label}: forward orientation mismatch"
        );
        assert_eq!(
            input.is_def_eq_under(vec![], partial_rec1, f_c, 0).unwrap(),
            expected,
            "{label}: reverse orientation mismatch"
        );
    }
}
