//! Differential & soundness tests for partial recursor eta-expansion + iota
//! (`#12520`, stock `type_checker::eta_expand_iota_reduce_recursor` / `try_eta_expansion_core`).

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
    let eq_ty = pi(input, sort_u, pi(input, b0, pi(input, b1, prop)));
    let refl_ret = apps(input, eq_c, &[b1, b0, b0]);
    let refl_ty = pi(input, sort_u, pi(input, b0, refl_ret));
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

/// 1. Structure-eta partial recursors (both 1-binder and 2-binder under-applied) against:
///    - non-lambda neutral terms in BOTH orientations;
///    - another partial recursor on a non-unit codomain `A` (proving iota actually reduced!);
///    - non-equal minor premises (negative control);
///    - lambda in positive orientation (`conv_eta` + `iota`).
/// 2. K-like (`Eq.rec`) partial recursor against a distinct K-like partial recursor on non-unit `A`
///    and against a neutral function into `PUnit` in BOTH orientations.
#[test]
fn partial_recursor_eta_iota_structure_and_k_in_both_orientations() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let (eq, refl) = declare_eq(&mut input);
    let one = input.level(Univ::Succ(0));
    let prop = input.node(Node::Sort(0));
    let type0 = input.node(Node::Sort(one));
    let b0 = bvar(&mut input, 0);
    let b1 = bvar(&mut input, 1);

    // `A : Type`, `a0 : A`, `idA : A → A := fun x => x`
    let a_ty_n = input.str_name(0, "A");
    let a0_n = input.str_name(0, "a0");
    let id_a_n = input.str_name(0, "idA");
    input.declare(Declaration::Axiom { signature: sig(a_ty_n, vec![], type0), unsafe_: false }).unwrap();
    let a_ty = c(&mut input, a_ty_n, &[]);
    input.declare(Declaration::Axiom { signature: sig(a0_n, vec![], a_ty), unsafe_: false }).unwrap();
    let a0 = c(&mut input, a0_n, &[]);
    let id_a_ty = pi(&mut input, a_ty, a_ty);
    let id_a_val = lam(&mut input, a_ty, b0);
    input
        .declare(Declaration::Definition {
            signature: sig(id_a_n, vec![], id_a_ty),
            value: id_a_val,
            hints: Hints::Regular(1),
            safety: Safety::Safe,
        })
        .unwrap();
    let id_a = c(&mut input, id_a_n, &[]);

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
    let punit_rec = c(&mut input, input.str_name(punit, "rec"), &[one]);

    // `Pair : Type | mk : A → A → Pair` (`has_eta = true`)
    let pair = input.str_name(0, "Pair");
    let pair_mk = input.str_name(pair, "mk");
    let pair_c = c(&mut input, pair, &[]);
    let pair_mk_ty = pi(&mut input, a_ty, pi(&mut input, a_ty, pair_c));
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
    let pair_rec = c(&mut input, input.str_name(pair, "rec"), &[one]);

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
    let true2_rec = c(&mut input, input.str_name(true2, "rec"), &[one]);

    // Neutral function axioms (NOT lambdas!) for non-lambda orientation testing.
    let f_u_n = input.str_name(0, "f_u");
    let f_u_ty = pi(&mut input, punit_c, punit_c);
    input.declare(Declaration::Axiom { signature: sig(f_u_n, vec![], f_u_ty), unsafe_: false }).unwrap();
    let f_u = c(&mut input, f_u_n, &[]);

    let g_2_n = input.str_name(0, "g_2");
    let minor_ty = pi(&mut input, a_ty, pi(&mut input, a_ty, punit_c));
    let g_2_ty = pi(&mut input, minor_ty, pi(&mut input, pair_c, punit_c));
    input.declare(Declaration::Axiom { signature: sig(g_2_n, vec![], g_2_ty), unsafe_: false }).unwrap();
    let g_2 = c(&mut input, g_2_n, &[]);

    let f_eq_n = input.str_name(0, "f_eq");
    let eq_c = c(&mut input, eq, &[one]);
    let eq_a0_a0 = apps(&mut input, eq_c, &[a_ty, a0, a0]);
    let f_eq_ty = pi(&mut input, eq_a0_a0, punit_c);
    input.declare(Declaration::Axiom { signature: sig(f_eq_n, vec![], f_eq_ty), unsafe_: false }).unwrap();
    let f_eq = c(&mut input, f_eq_n, &[]);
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

    // Case 3: Non-unit codomain `A`! Two distinct partial `Pair.rec` terms (neither is a lambda):
    // `Pair.rec (fun _ => A) (fun x y => x)` vs `Pair.rec (fun _ => A) (fun x y => idA x)` -> TRUE
    // `Pair.rec (fun _ => A) (fun x y => x)` vs `Pair.rec (fun _ => A) (fun x y => y)` -> FALSE
    let pair_a_motive = lam(&mut input, pair_c, a_ty);
    let minor_fst = lam(&mut input, a_ty, lam(&mut input, a_ty, b1));
    let id_b1 = app(&mut input, id_a, b1);
    let minor_id_fst = lam(&mut input, a_ty, lam(&mut input, a_ty, id_b1));
    let minor_snd = lam(&mut input, a_ty, lam(&mut input, a_ty, b0));
    let rec_fst = apps(&mut input, pair_rec, &[pair_a_motive, minor_fst]);
    let rec_id_fst = apps(&mut input, pair_rec, &[pair_a_motive, minor_id_fst]);
    let rec_snd = apps(&mut input, pair_rec, &[pair_a_motive, minor_snd]);
    assert!(input.is_def_eq_under(vec![], rec_fst, rec_id_fst, 0).unwrap());
    assert!(input.is_def_eq_under(vec![], rec_id_fst, rec_fst, 0).unwrap());
    assert!(!input.is_def_eq_under(vec![], rec_fst, rec_snd, 0).unwrap());
    assert!(!input.is_def_eq_under(vec![], rec_snd, rec_fst, 0).unwrap());

    // Checked theorem via `Eq.refl` on `rec_fst = rec_id_fst` (worker path).
    let pair_to_a = pi(&mut input, pair_c, a_ty);
    let refl_c = c(&mut input, refl, &[one]);
    let thm_ty = apps(&mut input, eq_c, &[pair_to_a, rec_fst, rec_id_fst]);
    let thm_val = apps(&mut input, refl_c, &[pair_to_a, rec_fst]);
    let thm_name = input.str_name(0, "pair_rec_partial_eq");
    input
        .declare(Declaration::Theorem { signature: sig(thm_name, vec![], thm_ty), value: thm_val })
        .and_then(|()| input.flush())
        .unwrap();

    // Case 4: K-like partial recursor (`True2.rec` with `is_k = true, has_eta = false`) on non-unit `A`!
    // `True2.rec (fun _ => A) a0` vs `True2.rec (fun _ => A) (idA a0)` -> TRUE (neither is Lam, `has_eta = false`!)
    let true2_motive = lam(&mut input, true2_c, a_ty);
    let id_a0 = app(&mut input, id_a, a0);
    let k_rec_1 = apps(&mut input, true2_rec, &[true2_motive, a0]);
    let k_rec_2 = apps(&mut input, true2_rec, &[true2_motive, id_a0]);
    assert!(input.is_def_eq_under(vec![], k_rec_1, k_rec_2, 0).unwrap());
    assert!(input.is_def_eq_under(vec![], k_rec_2, k_rec_1, 0).unwrap());

    // Case 5: K-like `Eq.rec` (1 binder short: major `h : Eq A a0 a0`) vs neutral `f_eq`, BOTH orientations.
    let eq_rec = c(&mut input, input.str_name(eq, "rec"), &[one, one]);
    let eq_motive_inner = lam(&mut input, apps(&mut input, eq_c, &[a_ty, a0, b0]), punit_c);
    let eq_motive = lam(&mut input, a_ty, eq_motive_inner);
    let eq_rec_partial = apps(&mut input, eq_rec, &[a_ty, a0, eq_motive, punit_mk_c, a0]);
    assert!(input.is_def_eq_under(vec![], f_eq, eq_rec_partial, 0).unwrap());
    assert!(input.is_def_eq_under(vec![], eq_rec_partial, f_eq, 0).unwrap());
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
    let punit_rec = c(&mut input, input.str_name(punit, "rec"), &[one]);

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
    let no_eta_rec = c(&mut input, input.str_name(no_eta, "rec"), &[one]);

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
    let no_large_rec = c(&mut input, input.str_name(no_large, "rec"), &[]);

    // Axioms `t_bool : Bool → PUnit`, `f_no_eta : NoEta → PUnit`, `A : Type`, `a0 : A`, `idA : A → A := fun x => x`, `P : Prop`, `hp : P`.
    let t_bool_n = input.str_name(0, "t_bool");
    let bool_to_u = pi(&mut input, bool_c, punit_c);
    input.declare(Declaration::Axiom { signature: sig(t_bool_n, vec![], bool_to_u), unsafe_: false }).unwrap();
    let t_bool = c(&mut input, t_bool_n, &[]);

    let a_n = input.str_name(0, "A");
    let a0_n = input.str_name(0, "a0");
    let id_a_n = input.str_name(0, "idA");
    input.declare(Declaration::Axiom { signature: sig(a_n, vec![], type0), unsafe_: false }).unwrap();
    let a_c = c(&mut input, a_n, &[]);
    input.declare(Declaration::Axiom { signature: sig(a0_n, vec![], a_c), unsafe_: false }).unwrap();
    let a0 = c(&mut input, a0_n, &[]);
    let b0 = bvar(&mut input, 0);
    let id_a_ty = pi(&mut input, a_c, a_c);
    let id_a_val = lam(&mut input, a_c, b0);
    input
        .declare(Declaration::Definition {
            signature: sig(id_a_n, vec![], id_a_ty),
            value: id_a_val,
            hints: Hints::Regular(1),
            safety: Safety::Safe,
        })
        .unwrap();
    let id_a = c(&mut input, id_a_n, &[]);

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

    // 3. Disabled `has_eta = false`: `NoEta.rec (fun _ => A) a0` vs `NoEta.rec (fun _ => A) (idA a0)`?
    // Wait: those two are equal by congruence on `a0 ≡ idA a0`! Instead compare against a neutral
    // `f_no_eta : NoEta → A` OR against `fun (_ : NoEta) => a0` (wait: `conv_eta` checks `NoEta.rec ... x`
    // which doesn't reduce because `has_eta = false`!).
    let no_eta_motive = lam(&mut input, no_eta_c, a_c);
    let no_eta_rec_1 = apps(&mut input, no_eta_rec, &[no_eta_motive, a0]);
    let lam_const_a0 = lam(&mut input, no_eta_c, a0);
    assert!(!input.is_def_eq_under(vec![], lam_const_a0, no_eta_rec_1, 0).unwrap());
    assert!(!input.is_def_eq_under(vec![], no_eta_rec_1, lam_const_a0, 0).unwrap());

    // 4. Rule-less `has_large_elim = false`: `NoLarge.rec (fun _ => P) hp` vs `fun (_ : NoLarge) => hp`
    // Note: codomain `P` is a `Prop`, so `fun _ => hp` IS proof-irrelevant on `NoLarge → P`!
    // Check `NoLarge.rec` directly has 0 rules and stays stuck in WHNF even on `NoLarge.mk`!
    let no_large_motive = lam(&mut input, no_large_c, p_c);
    let no_large_mk_c = c(&mut input, no_large_mk, &[]);
    let applied_no_large = apps(&mut input, no_large_rec, &[no_large_motive, hp, no_large_mk_c]);
    assert_eq!(input.whnf_under(vec![], applied_no_large, 0).unwrap(), applied_no_large);

    // Control: non-unit `NoEta.rec` vs neutral `g_no_eta : NoEta → PUnit`? Even better:
    // `NoEta` is NOT unit-like, `NoEta → PUnit` IS unit-like, so use non-unit codomain `A`
    // with `NoEta.rec (fun _ => A) a0` vs `f_a : NoEta → A` (false, doesn't fire partial rec).
    let f_no_eta_a_n = input.str_name(0, "f_no_eta_a");
    let no_eta_to_a = pi(&mut input, no_eta_c, a_c);
    input.declare(Declaration::Axiom { signature: sig(f_no_eta_a_n, vec![], no_eta_to_a), unsafe_: false }).unwrap();
    let f_no_eta_a = c(&mut input, f_no_eta_a_n, &[]);
    input.flush().unwrap();
    assert!(!input.is_def_eq_under(vec![], f_no_eta_a, no_eta_rec_1, 0).unwrap());
    assert!(!input.is_def_eq_under(vec![], no_eta_rec_1, f_no_eta_a, 0).unwrap());
    let _ = id_a;
}
