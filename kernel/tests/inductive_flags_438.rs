//! Lean 4.38 explicit inductive flags differential tests: five explicit inductive flags, admission matrix,
//! `#16649` temporary-axiom constructor checking & cache reset, `#13851` large-elim rules,
//! rule-less `!has_large_elim` recursors, disabled-flag preservation (duplicates, query & worker
//! paths, `DeclMeta` mask 2 and `decl_meta.is_empty()` fallback), and `#16742` nested aux flags.
use leap_kernel::{
    declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature},
    env::{Hints, Kind},
    parse::Input,
    term::{Expr, Level, Name, Node, Univ, universe_args},
};
use std::num::NonZeroUsize;

#[derive(Clone, Copy, Debug)]
struct Flags {
    is_impredicative: bool,
    is_k: bool,
    has_projections: bool,
    has_eta: bool,
    has_large_elim: bool,
}

impl Flags {
    fn from_bits(bits: u8) -> Self {
        Self {
            is_impredicative: (bits & 1) != 0,
            is_k: (bits & 2) != 0,
            has_projections: (bits & 4) != 0,
            has_eta: (bits & 8) != 0,
            has_large_elim: (bits & 16) != 0,
        }
    }
}

fn pi(input: &mut Input, domains: &[Expr], mut body: Expr) -> Expr {
    for &dom in domains.iter().rev() {
        body = input.node(Node::Pi(dom, body));
    }
    body
}

fn lam(input: &mut Input, domains: &[Expr], mut body: Expr) -> Expr {
    for &dom in domains.iter().rev() {
        body = input.node(Node::Lam(dom, body));
    }
    body
}

fn apps(input: &mut Input, head: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(head, |f, &a| input.node(Node::App(f, a)))
}

fn c(input: &mut Input, name: Name, ls: &[Level]) -> Expr {
    input.node(Node::Const(name, universe_args(ls)))
}

fn make_ind(
    signature: Signature,
    indices: u32,
    constructors: Vec<Constructor>,
    f: Flags,
) -> Inductive {
    Inductive {
        signature,
        indices,
        constructors,
        unsafe_: false,
        is_impredicative: f.is_impredicative,
        is_k: f.is_k,
        has_projections: f.has_projections,
        has_eta: f.has_eta,
        has_large_elim: f.has_large_elim,
    }
}

/// Complete 64-row `FlagProbe` activation matrix over all 32 flag combinations on both
/// `Prop` (`UnitProp : Prop | mk : UnitProp`) and `Type 0` (`UnitType : Type 0 | mk : UnitType`).
/// Matches stock Lean 4.38 `init_projs_eta` / `init_K_target` / `check_large_elim` exactly:
/// - On `UnitProp`: 12 accepted / 20 rejected
///   - `is_impredicative=true` requires `!is_k`? No! `is_k` does NOT check `!is_impredicative` in
///     stock `inductive.cpp:544-566`, while `has_projections` requires `!is_impredicative` and
///     `has_large_elim` requires `!is_impredicative`.
///   - Specifically for `UnitProp`:
///     - `has_eta => has_projections`
///     - `has_projections => !is_impredicative`
///     - `has_large_elim => !is_impredicative && (has_eta || is_k)`
///   - Let's check: when `is_impredicative=true`: `has_projections=false, has_eta=false, has_large_elim=false`,
///     `is_k ∈ {false, true}` => 2 accepted!
///   - When `is_impredicative=false`: `(has_projections, has_eta) ∈ {(F,F),(T,F),(T,T)}` (3 choices):
///     - `(F,F)`: if `is_k=F` then `has_large_elim=F` (1); if `is_k=T` then `has_large_elim ∈ {F,T}` (2) => 3
///     - `(T,F)`: if `is_k=F` then `has_large_elim=F` (1); if `is_k=T` then `has_large_elim ∈ {F,T}` (2) => 3
///     - `(T,T)`: `is_k ∈ {F,T}` and `has_large_elim ∈ {F,T}` => 4
///     Total on `UnitProp` = 2 + 3 + 3 + 4 = 12 accepted, 20 rejected!
/// - On `UnitType` (`Sort 1`):
///   - `is_impredicative=false`, `is_k=false`, `(has_projections, has_eta) ∈ {(F,F),(T,F),(T,T)}`,
///     `has_large_elim ∈ {F,T}` => 6 accepted, 26 rejected!
#[test]
fn flag_probe_64_row_activation_matrix() {
    let mut prop_accepts = 0usize;
    let mut type_accepts = 0usize;
    for is_type in [false, true] {
        for bits in 0u8..32 {
            let f = Flags::from_bits(bits);
            let mut input = Input::new(NonZeroUsize::MIN);
            let zero = input.level(Univ::Zero);
            let one = input.level(Univ::Succ(zero));
            let sort = input.node(Node::Sort(if is_type { one } else { zero }));
            let name = input.str_name(0, "Probe");
            let mk = input.str_name(name, "mk");
            let head = c(&mut input, name, &[]);
            let res = input
                .declare(Declaration::Inductive(InductiveBlock {
                    params: 0,
                    types: vec![make_ind(
                        Signature { name, params: vec![], ty: sort },
                        0,
                        vec![Constructor {
                            signature: Signature { name: mk, params: vec![], ty: head },
                            fields: 0,
                            unsafe_: false,
                        }],
                        f,
                    )],
                }))
                .and_then(|()| input.flush());

            let expected_ok = if is_type {
                !f.is_impredicative && !f.is_k && (!f.has_eta || f.has_projections)
            } else {
                (!f.has_eta || f.has_projections)
                    && (!f.has_projections || !f.is_impredicative)
                    && (!f.has_large_elim || (!f.is_impredicative && (f.has_eta || f.is_k)))
            };
            assert_eq!(
                res.is_ok(),
                expected_ok,
                "is_type={is_type} flags={f:?} result={res:?}"
            );
            if expected_ok {
                if is_type {
                    type_accepts += 1;
                } else {
                    prop_accepts += 1;
                }
                // Verify all 5 installed flags and recursor rule count / k / universe params.
                let decl = input.get_decl(name).unwrap();
                let Kind::Inductive {
                    is_impredicative,
                    is_k,
                    has_projections,
                    has_eta,
                    has_large_elim,
                    ..
                } = decl.kind
                else {
                    panic!("expected Kind::Inductive");
                };
                assert_eq!(
                    (is_impredicative, is_k, has_projections, has_eta, has_large_elim),
                    (f.is_impredicative, f.is_k, f.has_projections, f.has_eta, f.has_large_elim),
                );
                let rec_name = input.str_name(name, "rec");
                let rec = input.get_decl(rec_name).unwrap();
                let Kind::Recursor { ref rules, k, .. } = rec.kind else {
                    panic!("expected Kind::Recursor");
                };
                assert_eq!(k, f.is_k, "rec.k must bind to block is_k");
                if f.has_large_elim {
                    assert_eq!(rec.params.len(), 1, "large elim adds motive universe param");
                    assert_eq!(rules.len(), 1, "large elim generates 1 rule");
                } else {
                    assert_eq!(rec.params.len(), 0, "small elim adds no motive universe param");
                    assert!(rules.is_empty(), "small elim generates 0 rules");
                }
            }
        }
    }
    assert_eq!(prop_accepts, 12);
    assert_eq!(type_accepts, 6);
}

/// Predicative `Prop` rejects `Type 0` constructor fields; impredicative `Prop` accepts them
/// (with `has_projections = false`, `has_eta = false`, `has_large_elim = false`).
/// Also checks `#13851`: recursive `Prop` and legacy non-uniform-param `Prop` large-elim rejected.
#[test]
fn predicative_prop_field_bound_and_13851_large_elim_rejections() {
    // 1. `inductive ExistsBox : Prop | mk : Type 0 → ExistsBox`
    for impredicative in [false, true] {
        let mut input = Input::new(NonZeroUsize::MIN);
        let zero = input.level(Univ::Zero);
        let one = input.level(Univ::Succ(zero));
        let prop = input.node(Node::Sort(zero));
        let type0 = input.node(Node::Sort(one));
        let name = input.str_name(0, "ExistsBox");
        let mk = input.str_name(name, "mk");
        let head = c(&mut input, name, &[]);
        let mk_ty = pi(&mut input, &[type0], head);
        let res = input
            .declare(Declaration::Inductive(InductiveBlock {
                params: 0,
                types: vec![make_ind(
                    Signature { name, params: vec![], ty: prop },
                    0,
                    vec![Constructor {
                        signature: Signature { name: mk, params: vec![], ty: mk_ty },
                        fields: 1,
                        unsafe_: false,
                    }],
                    Flags {
                        is_impredicative: impredicative,
                        is_k: false,
                        has_projections: false,
                        has_eta: false,
                        has_large_elim: false,
                    },
                )],
            }))
            .and_then(|()| input.flush());
        assert_eq!(res.is_ok(), impredicative, "impredicative={impredicative}: {res:?}");
    }

    // 2. `#13851`: recursive Prop with 1 ctor cannot have `has_eta = true` OR `has_large_elim = true`.
    {
        let mut input = Input::new(NonZeroUsize::MIN);
        let zero = input.level(Univ::Zero);
        let prop = input.node(Node::Sort(zero));
        let name = input.str_name(0, "RecProp");
        let mk = input.str_name(name, "mk");
        let head = c(&mut input, name, &[]);
        let mk_ty = pi(&mut input, &[head], head);

        // With `has_eta = true`: rejected because recursive.
        let cp = input.checkpoint().unwrap();
        let err = input
            .declare(Declaration::Inductive(InductiveBlock {
                params: 0,
                types: vec![make_ind(
                    Signature { name, params: vec![], ty: prop },
                    0,
                    vec![Constructor {
                        signature: Signature { name: mk, params: vec![], ty: mk_ty },
                        fields: 1,
                        unsafe_: false,
                    }],
                    Flags {
                        is_impredicative: false,
                        is_k: false,
                        has_projections: true,
                        has_eta: true,
                        has_large_elim: true,
                    },
                )],
            }))
            .unwrap_err()
            .to_string();
        assert!(err.contains("recursive types cannot be eta-expandable"), "{err}");
        input.rollback(cp).unwrap();

        // With `has_eta = false, has_large_elim = true`: rejected (not K, not eta).
        let cp = input.checkpoint().unwrap();
        let err = input
            .declare(Declaration::Inductive(InductiveBlock {
                params: 0,
                types: vec![make_ind(
                    Signature { name, params: vec![], ty: prop },
                    0,
                    vec![Constructor {
                        signature: Signature { name: mk, params: vec![], ty: mk_ty },
                        fields: 1,
                        unsafe_: false,
                    }],
                    Flags {
                        is_impredicative: false,
                        is_k: false,
                        has_projections: true,
                        has_eta: false,
                        has_large_elim: true,
                    },
                )],
            }))
            .unwrap_err()
            .to_string();
        assert!(err.contains("large elimination"), "{err}");
        input.rollback(cp).unwrap();

        // With `has_projections = true, has_eta = false, has_large_elim = false`: accepted!
        input
            .declare(Declaration::Inductive(InductiveBlock {
                params: 0,
                types: vec![make_ind(
                    Signature { name, params: vec![], ty: prop },
                    0,
                    vec![Constructor {
                        signature: Signature { name: mk, params: vec![], ty: mk_ty },
                        fields: 1,
                        unsafe_: false,
                    }],
                    Flags {
                        is_impredicative: false,
                        is_k: false,
                        has_projections: true,
                        has_eta: false,
                        has_large_elim: false,
                    },
                )],
            }))
            .and_then(|()| input.flush())
            .expect("recursive Prop with has_projections=true, has_eta=false, has_large_elim=false");
    }

    // 3. `#13851`: legacy indexed single-constructor Prop with a fixed data field
    // (`inductive Fixed : Type → Prop | mk (a : Type) : Fixed a`) used to get large elim in 4.37;
    // in 4.38 it has `indices = 1` (so no eta) and `fields = 1` (so not K), so `has_large_elim = true` MUST FAIL.
    {
        let mut input = Input::new(NonZeroUsize::MIN);
        let zero = input.level(Univ::Zero);
        let one = input.level(Univ::Succ(zero));
        let prop = input.node(Node::Sort(zero));
        let type0 = input.node(Node::Sort(one));
        let b0 = input.node(Node::Bound(0));
        let name = input.str_name(0, "FixedIdx");
        let mk = input.str_name(name, "mk");
        let head = c(&mut input, name, &[]);
        let ty = pi(&mut input, &[type0], prop);
        let ret = apps(&mut input, head, &[b0]);
        let mk_ty = pi(&mut input, &[type0], ret);
        let err = input
            .declare(Declaration::Inductive(InductiveBlock {
                params: 0,
                types: vec![make_ind(
                    Signature { name, params: vec![], ty },
                    1,
                    vec![Constructor {
                        signature: Signature { name: mk, params: vec![], ty: mk_ty },
                        fields: 1,
                        unsafe_: false,
                    }],
                    Flags {
                        is_impredicative: false,
                        is_k: false,
                        has_projections: false,
                        has_eta: false,
                        has_large_elim: true,
                    },
                )],
            }))
            .unwrap_err()
            .to_string();
        assert!(err.contains("large elimination"), "{err}");
    }
}

/// `#16649` / `#16655`: during constructor checking, formers are installed only as temporary
/// `Kind::Axiom` entries (not `Kind::Inductive`).
/// 1. A direct self-projection `Bad.0` is rejected (`inductive occurrence in projection owner`).
/// 2. A constructor whose return `let`-expression relies on `Bad` being a 0-field `has_eta`
///    unit-like inductive (`let _ : ∀ x y : Bad, Eq Bad x y := fun x y => Eq.refl Bad x; Bad`)
///    passes `has_recursive_ctor` and `uniform`, reaches `check_ctors`, and MUST BE REJECTED
///    because `Bad` is only `Kind::Axiom` (not `Kind::Inductive`) during `check_ctors`!
#[test]
fn issue_16649_constructor_sees_former_only_as_axiom() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let zero = input.level(Univ::Zero);
    let one = input.level(Univ::Succ(zero));
    let prop = input.node(Node::Sort(zero));
    let type0 = input.node(Node::Sort(one));
    let b0 = input.node(Node::Bound(0));
    let b1 = input.node(Node::Bound(1));

    // Declare Eq.{u}
    let eq = input.str_name(0, "Eq");
    let refl = input.str_name(eq, "refl");
    let u = input.str_name(0, "u");
    let lu = input.level(Univ::Param(u));
    let su = input.node(Node::Sort(lu));
    let eq_u = c(&mut input, eq, &[lu]);
    let eq_ty = pi(&mut input, &[su, b0, b1], prop);
    let refl_ret = apps(&mut input, eq_u, &[b1, b0, b0]);
    let refl_ty = pi(&mut input, &[su, b0], refl_ret);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 2,
            types: vec![make_ind(
                Signature { name: eq, params: vec![u], ty: eq_ty },
                1,
                vec![Constructor {
                    signature: Signature { name: refl, params: vec![u], ty: refl_ty },
                    fields: 0,
                    unsafe_: false,
                }],
                Flags {
                    is_impredicative: false,
                    is_k: true,
                    has_projections: false,
                    has_eta: false,
                    has_large_elim: true,
                },
            )],
        }))
        .unwrap();
    input.flush().unwrap();

    // `structure Bad : Type 0 | mk :
    //    (let _ : (∀ (x y : Bad) (Q : Bad → Prop), Q x → Q y) := fun x y Q h => h; Bad)`
    // Pure Leibniz equality avoids any inductive container (`may_have_nested == false`),
    // has 0 Pi binders (`has_recursive_ctor == false`, `has_eta == true` valid), and
    // directly reaches `check_ctors`!
    // If `Bad` were `Kind::Inductive` during `check_ctors`, `conv_unit` would convert `x ≡ y : Bad`,
    // making `Q x ≡ Q y`! With `#16649`, `Bad` is `Kind::Axiom`, so `h : Q x` fails against `Q y`!
    let bad = input.str_name(0, "Bad");
    let mk = input.str_name(bad, "mk");
    let bad_c = c(&mut input, bad, &[]);
    let q_ty = pi(&mut input, &[bad_c], prop);
    // Under `(x : Bad) (y : Bad) (Q : Bad → Prop)`: x=#2, y=#1, Q=#0.
    let b2 = input.node(Node::Bound(2));
    let q_x = apps(&mut input, b0, &[b2]);
    // Under `(x : Bad) (y : Bad) (Q : Bad → Prop) (h : Q x)`: x=#3, y=#2, Q=#1, h=#0.
    let q_y = apps(&mut input, b1, &[b2]);
    let let_ty = pi(&mut input, &[bad_c, bad_c, q_ty, q_x], q_y);
    let let_val = lam(&mut input, &[bad_c, bad_c, q_ty, q_x], b0);
    let mk_ty = input.node(Node::Let(let_ty, let_val, bad_c));

    let cp = input.checkpoint().unwrap();
    let err = input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![make_ind(
                Signature { name: bad, params: vec![], ty: type0 },
                0,
                vec![Constructor {
                    signature: Signature { name: mk, params: vec![], ty: mk_ty },
                    fields: 0,
                    unsafe_: false,
                }],
                Flags {
                    is_impredicative: false,
                    is_k: false,
                    has_projections: true,
                    has_eta: true,
                    has_large_elim: true,
                },
            )],
        }))
        .unwrap_err();
    // Require the precise Let type mismatch (not an UnknownConstant on a missing ctor) and exact Bad signature.
    assert!(
        matches!(err.exception(), leap_kernel::error::KernelException::LetTypeMismatch { .. }),
        "expected LetTypeMismatch against temporary axiom Bad, got: {err:?}: {err}"
    );
    let provisional = err.provisional_constants();
    assert_eq!(provisional.len(), 1, "expected only temporary axiom Bad in provisional: {provisional:?}");
    assert_eq!(provisional[0].name, bad);
    assert!(provisional[0].params.is_empty());
    assert_eq!(provisional[0].ty, type0);
    input.rollback(cp).unwrap();
    assert!(!input.declared(bad), "failed inductive must not leave temporary axiom Bad");

    // 2. Direct self-projection `BadProj.0` inside constructor return `let` is rejected
    //    because `BadProj` is not a `Kind::Inductive` (and projection owner cannot occur inductively).
    let bad_proj = input.str_name(0, "BadProj");
    let bad_proj_mk = input.str_name(bad_proj, "mk");
    let bad_proj_c = c(&mut input, bad_proj, &[]);
    let proj_expr = input.node(Node::Proj(bad_proj, 0, b0));
    let lam_proj_ty = pi(&mut input, &[bad_proj_c], type0);
    let lam_proj_val = lam(&mut input, &[bad_proj_c], proj_expr);
    let bad_proj_mk_ty = input.node(Node::Let(lam_proj_ty, lam_proj_val, bad_proj_c));
    let cp2 = input.checkpoint().unwrap();
    let err2 = input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![make_ind(
                Signature { name: bad_proj, params: vec![], ty: type0 },
                0,
                vec![Constructor {
                    signature: Signature { name: bad_proj_mk, params: vec![], ty: bad_proj_mk_ty },
                    fields: 0,
                    unsafe_: false,
                }],
                Flags {
                    is_impredicative: false,
                    is_k: false,
                    has_projections: true,
                    has_eta: true,
                    has_large_elim: true,
                },
            )],
        }))
        .unwrap_err();
    assert!(
        matches!(err2.exception(), leap_kernel::error::KernelException::InvalidProj { .. })
            || err2.to_string().contains("projection"),
        "expected projection rejection on BadProj.0, got: {err2:?}: {err2}"
    );
    input.rollback(cp2).unwrap();
    assert!(!input.declared(bad_proj), "failed inductive must not leave temporary axiom BadProj");
}

/// Non-spelling `Foo` cache-reset regression: `Foo` is NOT in `SPELLINGS`, so transitioning
/// temporary `Kind::Axiom` → final `Kind::Inductive` leaves `context.generation` UNCHANGED.
/// During `check_ctors`, `Foo` is evaluated/typed as `Kind::Axiom`; immediately afterwards,
/// recursor & computation-rule checks and a subsequent definition require `Foo` as
/// `Kind::Inductive` (`has_eta = true`, `has_projections = true`).
#[test]
fn non_spelling_foo_cache_reset_across_temp_axiom_boundary() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let zero = input.level(Univ::Zero);
    let one = input.level(Univ::Succ(zero));
    let type0 = input.node(Node::Sort(one));
    let b0 = input.node(Node::Bound(0));
    let b1 = input.node(Node::Bound(1));

    // def idT (A : Type 0) : Type 0 := A
    let id_t = input.str_name(0, "idT");
    let id_ty = pi(&mut input, &[type0], type0);
    let id_val = lam(&mut input, &[type0], b0);
    input
        .declare(Declaration::Definition {
            signature: Signature { name: id_t, params: vec![], ty: id_ty },
            value: id_val,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .unwrap();
    let id_c = c(&mut input, id_t, &[]);

    // axiom A : Type 0
    let a_name = input.str_name(0, "A");
    input
        .declare(Declaration::Axiom {
            signature: Signature { name: a_name, params: vec![], ty: type0 },
            unsafe_: false,
        })
        .unwrap();
    input.flush().unwrap();
    let a_c = c(&mut input, a_name, &[]);

    // structure Foo : Type 0 | mk (x : idT A) : Foo
    // During `check_ctors`, `ck.infer_sort(c.d.ty, true)` evaluates `Foo` as `Kind::Axiom`
    // (`Class::Opaque`) and caches it in `checks` while `context.generation` is UNCHANGED!
    let foo = input.str_name(0, "Foo");
    let mk = input.str_name(foo, "mk");
    let foo_c = c(&mut input, foo, &[]);
    let id_a = apps(&mut input, id_c, &[a_c]);
    let mk_ty = pi(&mut input, &[id_a], foo_c);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![make_ind(
                Signature { name: foo, params: vec![], ty: type0 },
                0,
                vec![Constructor {
                    signature: Signature { name: mk, params: vec![], ty: mk_ty },
                    fields: 1,
                    unsafe_: false,
                }],
                Flags {
                    is_impredicative: false,
                    is_k: false,
                    has_projections: true,
                    has_eta: true,
                    has_large_elim: true,
                },
            )],
        }))
        .unwrap();
    input.flush().unwrap();

    // Now verify BOTH via a checked Theorem in the SAME single-threaded `Input` (reusing its
    // same-generation checking `Store`) AND via `is_def_eq_under` that `Foo.rec` eta-expands `z : Foo`!
    let prop = input.node(Node::Sort(zero));
    let eq = input.str_name(0, "Eq");
    let refl = input.str_name(eq, "refl");
    let u = input.str_name(0, "u");
    let lu = input.level(Univ::Param(u));
    let su = input.node(Node::Sort(lu));
    let eq_u = c(&mut input, eq, &[lu]);
    let eq_ty = pi(&mut input, &[su, b0, b1], prop);
    let refl_ret = apps(&mut input, eq_u, &[b1, b0, b0]);
    let refl_ty = pi(&mut input, &[su, b0], refl_ret);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 2,
            types: vec![make_ind(
                Signature { name: eq, params: vec![u], ty: eq_ty },
                1,
                vec![Constructor {
                    signature: Signature { name: refl, params: vec![u], ty: refl_ty },
                    fields: 0,
                    unsafe_: false,
                }],
                Flags {
                    is_impredicative: false,
                    is_k: true,
                    has_projections: false,
                    has_eta: false,
                    has_large_elim: true,
                },
            )],
        }))
        .unwrap();
    input.flush().unwrap();

    // Declare a second non-spelling 0-field unit structure `FooUnit` AFTER `Eq` so no spelling
    // declaration intervenes between `FooUnit`'s `check_ctors` and the `Eq.refl` theorem check!
    let foo_unit = input.str_name(0, "FooUnit");
    let foo_unit_mk = input.str_name(foo_unit, "mk");
    let foo_unit_c = c(&mut input, foo_unit, &[]);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![make_ind(
                Signature { name: foo_unit, params: vec![], ty: type0 },
                0,
                vec![Constructor {
                    signature: Signature { name: foo_unit_mk, params: vec![], ty: foo_unit_c },
                    fields: 0,
                    unsafe_: false,
                }],
                Flags {
                    is_impredicative: false,
                    is_k: false,
                    has_projections: true,
                    has_eta: true,
                    has_large_elim: true,
                },
            )],
        }))
        .unwrap();
    let eq1 = c(&mut input, eq, &[one]);
    let refl1 = c(&mut input, refl, &[one]);
    let u_lhs = lam(&mut input, &[foo_unit_c, foo_unit_c], b1);
    let u_rhs = lam(&mut input, &[foo_unit_c, foo_unit_c], b0);
    let u_fn_ty = pi(&mut input, &[foo_unit_c, foo_unit_c], foo_unit_c);
    let u_thm_ty = apps(&mut input, eq1, &[u_fn_ty, u_lhs, u_rhs]);
    let u_thm_val = apps(&mut input, refl1, &[u_fn_ty, u_lhs]);
    let u_thm_name = input.str_name(0, "fooUnitSameGenConv");
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: u_thm_name, params: vec![], ty: u_thm_ty },
            value: u_thm_val,
        })
        .and_then(|()| input.flush())
        .unwrap();

    let rec = input.str_name(foo, "rec");
    let rec_c = c(&mut input, rec, &[one]);
    let motive = lam(&mut input, &[foo_c], a_c);
    let minor = lam(&mut input, &[a_c], b0);
    // `Foo.rec motive minor z` vs `z.0` at `z : Foo`:
    let z_proj = input.node(Node::Proj(foo, 0, b0));
    let rec_z = apps(&mut input, rec_c, &[motive, minor, b0]);
    let lhs = lam(&mut input, &[foo_c], rec_z);
    let rhs = lam(&mut input, &[foo_c], z_proj);
    let fn_ty = pi(&mut input, &[foo_c], a_c);
    let thm_ty = apps(&mut input, eq1, &[fn_ty, lhs, rhs]);
    let thm_val = apps(&mut input, refl1, &[fn_ty, lhs]);
    let thm_name = input.str_name(0, "fooRecEtaSameGen");
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: thm_name, params: vec![], ty: thm_ty },
            value: thm_val,
        })
        .and_then(|()| input.flush())
        .unwrap();
    let eq_check = input.is_def_eq_under(vec![], lhs, rhs, 0).unwrap();
    assert!(eq_check, "Foo.rec on variable z must eta-reduce to z.0 after temp-axiom reset");
}

/// Disabled-flag preservation & independence:
/// - Duplicate redeclaration checks ALL 5 bits (including `false` vs `true`).
/// - A valid 1-ctor 0-field `Type` structure with `has_eta = false` must NOT eta-expand
///   in BOTH query (`decl_meta.is_empty()` fallback!) and cached worker paths (`decl_meta` non-empty).
/// - `has_projections = true, has_eta = false` allows projection while keeping eta disabled.
/// - `has_large_elim = false` produces 0 rules and keeps `rec` stuck even on concrete constructors.
#[test]
fn disabled_flags_preserved_across_duplicates_queries_and_workers() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let zero = input.level(Univ::Zero);
    let one = input.level(Univ::Succ(zero));
    let prop = input.node(Node::Sort(zero));
    let type0 = input.node(Node::Sort(one));
    let b0 = input.node(Node::Bound(0));
    let b1 = input.node(Node::Bound(1));

    // Declare Eq for worker defeq theorems.
    let eq = input.str_name(0, "Eq");
    let refl = input.str_name(eq, "refl");
    let u = input.str_name(0, "u");
    let lu = input.level(Univ::Param(u));
    let su = input.node(Node::Sort(lu));
    let eq_u = c(&mut input, eq, &[lu]);
    let eq_ty = pi(&mut input, &[su, b0, b1], prop);
    let refl_ret = apps(&mut input, eq_u, &[b1, b0, b0]);
    let refl_ty = pi(&mut input, &[su, b0], refl_ret);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 2,
            types: vec![make_ind(
                Signature { name: eq, params: vec![u], ty: eq_ty },
                1,
                vec![Constructor {
                    signature: Signature { name: refl, params: vec![u], ty: refl_ty },
                    fields: 0,
                    unsafe_: false,
                }],
                Flags {
                    is_impredicative: false,
                    is_k: true,
                    has_projections: false,
                    has_eta: false,
                    has_large_elim: true,
                },
            )],
        }))
        .unwrap();

    // 1. Valid 1-ctor 0-field Type structure with `has_projections = false, has_eta = false, has_large_elim = true`.
    let no_eta = input.str_name(0, "NoEtaUnit");
    let no_eta_mk = input.str_name(no_eta, "mk");
    let no_eta_c = c(&mut input, no_eta, &[]);
    let no_eta_mk_c = c(&mut input, no_eta_mk, &[]);
    let base_flags = Flags {
        is_impredicative: false,
        is_k: false,
        has_projections: false,
        has_eta: false,
        has_large_elim: true,
    };
    let make_block = |f: Flags| {
        Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![make_ind(
                Signature { name: no_eta, params: vec![], ty: type0 },
                0,
                vec![Constructor {
                    signature: Signature { name: no_eta_mk, params: vec![], ty: no_eta_c },
                    fields: 0,
                    unsafe_: false,
                }],
                f,
            )],
        })
    };
    input.declare(make_block(base_flags)).unwrap();
    input.flush().unwrap();

    // Exact duplicate with same disabled flags is a no-op!
    input.declare(make_block(base_flags)).unwrap();
    // Redeclaration flipping EACH of the 5 bits singly MUST FAIL at the duplicate guard!
    for (label, flipped) in [
        ("is_impredicative", Flags { is_impredicative: true, ..base_flags }),
        ("is_k", Flags { is_k: true, ..base_flags }),
        ("has_projections", Flags { has_projections: true, ..base_flags }),
        ("has_eta", Flags { has_eta: true, ..base_flags }),
        ("has_large_elim", Flags { has_large_elim: false, ..base_flags }),
    ] {
        let cp = input.checkpoint().unwrap();
        let err = input.declare(make_block(flipped)).unwrap_err().to_string();
        assert!(
            err.contains("conflicting duplicate inductive metadata"),
            "single-bit flip {label} ({flipped:?}): {err}"
        );
        input.rollback(cp).unwrap();
    }

    // Query path (`decl_meta.is_empty()`): `(fun x : NoEtaUnit => x) =?= (fun _ : NoEtaUnit => NoEtaUnit.mk)` MUST BE FALSE!
    let lhs_q = lam(&mut input, &[no_eta_c], b0);
    let rhs_q = lam(&mut input, &[no_eta_c], no_eta_mk_c);
    assert!(
        !input.is_def_eq_under(vec![], lhs_q, rhs_q, 0).unwrap(),
        "query path (decl_meta.is_empty) must honor has_eta=false for conv_structure_eta and conv_unit"
    );

    // Cached worker path (`decl_meta` non-empty): theorem asserting `∀ x : NoEtaUnit, x = NoEtaUnit.mk := fun _ => rfl` MUST FAIL!
    let eq1 = c(&mut input, eq, &[one]);
    let refl1 = c(&mut input, refl, &[one]);
    let thm_ret = apps(&mut input, eq1, &[no_eta_c, b0, no_eta_mk_c]);
    let thm_ty = pi(&mut input, &[no_eta_c], thm_ret);
    let thm_body = apps(&mut input, refl1, &[no_eta_c, b0]);
    let thm_val = lam(&mut input, &[no_eta_c], thm_body);
    let thm_name = input.str_name(0, "noEtaUnitWorkerFail");
    let cp = input.checkpoint().unwrap();
    let res = input
        .declare(Declaration::Theorem {
            signature: Signature { name: thm_name, params: vec![], ty: thm_ty },
            value: thm_val,
        })
        .and_then(|()| input.flush());
    assert!(res.is_err(), "worker path (decl_meta non-empty) must honor has_eta=false");
    input.rollback(cp).unwrap();

    // 2. `has_projections = true, has_eta = false, has_large_elim = true`: projection SUCCEEDS, eta STAYS STUCK!
    let proj_only = input.str_name(0, "ProjOnly");
    let po_mk = input.str_name(proj_only, "mk");
    let po_c = c(&mut input, proj_only, &[]);
    let po_mk_c = c(&mut input, po_mk, &[]);
    let a_name = input.str_name(0, "Carrier");
    input
        .declare(Declaration::Axiom {
            signature: Signature { name: a_name, params: vec![], ty: type0 },
            unsafe_: false,
        })
        .unwrap();
    let a_c = c(&mut input, a_name, &[]);
    let po_mk_ty = pi(&mut input, &[a_c], po_c);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![make_ind(
                Signature { name: proj_only, params: vec![], ty: type0 },
                0,
                vec![Constructor {
                    signature: Signature { name: po_mk, params: vec![], ty: po_mk_ty },
                    fields: 1,
                    unsafe_: false,
                }],
                Flags {
                    is_impredicative: false,
                    is_k: false,
                    has_projections: true,
                    has_eta: false,
                    has_large_elim: true,
                },
            )],
        }))
        .unwrap();
    input.flush().unwrap();

    // Projection `fun x : ProjOnly => x.0` typechecks cleanly!
    let proj_def = input.str_name(0, "projOnlyGet");
    let proj_ty = pi(&mut input, &[po_c], a_c);
    let proj_body = input.node(Node::Proj(proj_only, 0, b0));
    let proj_val = lam(&mut input, &[po_c], proj_body);
    input
        .declare(Declaration::Definition {
            signature: Signature { name: proj_def, params: vec![], ty: proj_ty },
            value: proj_val,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .and_then(|()| input.flush())
        .expect("has_projections=true allows projection even when has_eta=false");

    // Eta `fun x : ProjOnly => ProjOnly.mk x.0` vs `fun x : ProjOnly => x` MUST BE FALSE!
    let po_p0 = input.node(Node::Proj(proj_only, 0, b0));
    let eta_body = apps(&mut input, po_mk_c, &[po_p0]);
    let eta_rhs = lam(&mut input, &[po_c], eta_body);
    let eta_lhs = lam(&mut input, &[po_c], b0);
    assert!(
        !input.is_def_eq_under(vec![], eta_lhs, eta_rhs, 0).unwrap(),
        "has_projections=true with has_eta=false must NOT eta-expand"
    );

    // 3. `has_large_elim = false` on a `Type 0` inductive: recursor has 0 rules and stays stuck on `mk`!
    let small_only = input.str_name(0, "SmallOnly");
    let so_mk = input.str_name(small_only, "mk");
    let so_c = c(&mut input, small_only, &[]);
    let so_mk_c = c(&mut input, so_mk, &[]);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![make_ind(
                Signature { name: small_only, params: vec![], ty: type0 },
                0,
                vec![Constructor {
                    signature: Signature { name: so_mk, params: vec![], ty: so_c },
                    fields: 0,
                    unsafe_: false,
                }],
                Flags {
                    is_impredicative: false,
                    is_k: false,
                    has_projections: false,
                    has_eta: false,
                    has_large_elim: false,
                },
            )],
        }))
        .unwrap();
    input.flush().unwrap();
    let so_rec = input.str_name(small_only, "rec");
    let so_rec_decl = input.get_decl(so_rec).unwrap();
    assert!(so_rec_decl.params.is_empty());
    let Kind::Recursor { ref rules, .. } = so_rec_decl.kind else { unreachable!() };
    assert!(rules.is_empty(), "!has_large_elim must generate empty rules");
    // Check that `SmallOnly.rec (fun _ => P) p SmallOnly.mk` does NOT reduce to `p`!
    let p_prop = input.str_name(0, "PProp");
    let p_val = input.str_name(0, "pVal");
    input.declare(Declaration::Axiom { signature: Signature { name: p_prop, params: vec![], ty: prop }, unsafe_: false }).unwrap();
    let p_prop_c = c(&mut input, p_prop, &[]);
    input.declare(Declaration::Axiom { signature: Signature { name: p_val, params: vec![], ty: p_prop_c }, unsafe_: false }).unwrap();
    input.flush().unwrap();
    let p_val_c = c(&mut input, p_val, &[]);
    let so_rec_c = c(&mut input, so_rec, &[]);
    let motive = lam(&mut input, &[so_c], p_prop_c);
    let redex = apps(&mut input, so_rec_c, &[motive, p_val_c, so_mk_c]);
    assert_eq!(
        input.whnf_under(vec![], redex, 0).unwrap(),
        redex,
        "recursor of !has_large_elim inductive must stay stuck even on concrete constructor"
    );
}

/// `#16742` & nested auxiliary flag propagation:
/// 1. Nesting a `Type 0` inductive under a `has_eta = true` structure `Box` succeeds because aux `_nested.Box`
///    gets `has_eta = false`!
/// 2. Nesting a `!has_large_elim` `Prop` inductive under `Box` (`Box.has_large_elim = true`) produces
///    `TreeProp.rec_1` with `rules = []` even though restored container `Box` has `has_large_elim = true`.
/// 3. Nesting under a K-like container (`is_k = true`) is rejected by `init_k_target` (matching stock `inductive.cpp:1123`).
#[test]
fn nested_auxiliary_flag_propagation_and_container_gates() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let zero = input.level(Univ::Zero);
    let one = input.level(Univ::Succ(zero));
    let prop = input.node(Node::Sort(zero));
    let type0 = input.node(Node::Sort(one));
    let u = input.str_name(0, "u");
    let lu = input.level(Univ::Param(u));
    let su = input.node(Node::Sort(lu));
    let b0 = input.node(Node::Bound(0));
    let b1 = input.node(Node::Bound(1));

    // structure Box.{u} (α : Sort u) : Sort u | mk (val : α) : Box α  (has_projections=true, has_eta=true, has_large_elim=true)
    let box_n = input.str_name(0, "Box");
    let box_mk = input.str_name(box_n, "mk");
    let box_u = c(&mut input, box_n, &[lu]);
    let box_ty = pi(&mut input, &[su], su);
    let box_ret = apps(&mut input, box_u, &[b1]);
    let box_mk_ty = pi(&mut input, &[su, b0], box_ret);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 1,
            types: vec![make_ind(
                Signature { name: box_n, params: vec![u], ty: box_ty },
                0,
                vec![Constructor {
                    signature: Signature { name: box_mk, params: vec![u], ty: box_mk_ty },
                    fields: 1,
                    unsafe_: false,
                }],
                Flags {
                    is_impredicative: false,
                    is_k: false,
                    has_projections: true,
                    has_eta: true,
                    has_large_elim: true,
                },
            )],
        }))
        .unwrap();
    input.flush().unwrap();

    // 1. `inductive Tree : Type 0 | node : Box.{1} Tree → Tree` (nested under `has_eta = true` Box!)
    let tree = input.str_name(0, "Tree");
    let node = input.str_name(tree, "node");
    let tree_c = c(&mut input, tree, &[]);
    let box1 = c(&mut input, box_n, &[one]);
    let box_tree = apps(&mut input, box1, &[tree_c]);
    let node_ty = pi(&mut input, &[box_tree], tree_c);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![make_ind(
                Signature { name: tree, params: vec![], ty: type0 },
                0,
                vec![Constructor {
                    signature: Signature { name: node, params: vec![], ty: node_ty },
                    fields: 1,
                    unsafe_: false,
                }],
                Flags {
                    is_impredicative: false,
                    is_k: false,
                    has_projections: false,
                    has_eta: false,
                    has_large_elim: true,
                },
            )],
        }))
        .and_then(|()| input.flush())
        .expect("nesting under has_eta=true Box succeeds because aux disables has_eta");

    // 2. `inductive TreeProp : Prop | node : Box.{0} TreeProp → TreeProp` with `has_large_elim = false`:
    //    restored `TreeProp.rec_1` has `induct = Box` (whose `has_large_elim = true`), yet `rules = []`!
    let tree_p = input.str_name(0, "TreeProp");
    let node_p = input.str_name(tree_p, "node");
    let tree_pc = c(&mut input, tree_p, &[]);
    let box0 = c(&mut input, box_n, &[zero]);
    let box_treep = apps(&mut input, box0, &[tree_pc]);
    let node_pty = pi(&mut input, &[box_treep], tree_pc);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![make_ind(
                Signature { name: tree_p, params: vec![], ty: prop },
                0,
                vec![Constructor {
                    signature: Signature { name: node_p, params: vec![], ty: node_pty },
                    fields: 1,
                    unsafe_: false,
                }],
                Flags {
                    is_impredicative: false,
                    is_k: false,
                    has_projections: false,
                    has_eta: false,
                    has_large_elim: false,
                },
            )],
        }))
        .and_then(|()| input.flush())
        .expect("nested Prop inductive with has_large_elim=false succeeds");
    let rec1 = input.str_name(tree_p, "rec_1");
    let rec1_decl = input.get_decl(rec1).unwrap();
    let Kind::Recursor { ref rules, induct, .. } = rec1_decl.kind else { unreachable!() };
    assert_eq!(induct, box_n, "restored aux recursor points to container Box");
    assert!(rules.is_empty(), "TreeProp.rec_1 has empty rules despite Box.has_large_elim=true");

    // 3. Nesting under a K-like container (`KBox (α : Prop) : Prop | mk : KBox α`, `is_k = true`)
    //    must fail in `init_k_target` (stock `inductive.cpp:1123` propagates `J.is_k()` into mutual aux block).
    let kbox = input.str_name(0, "KBox");
    let kbox_mk = input.str_name(kbox, "mk");
    let kbox_c = c(&mut input, kbox, &[]);
    let kbox_ty = pi(&mut input, &[prop], prop);
    let kbox_ret = apps(&mut input, kbox_c, &[b0]);
    let kbox_mk_ty = pi(&mut input, &[prop], kbox_ret);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 1,
            types: vec![make_ind(
                Signature { name: kbox, params: vec![], ty: kbox_ty },
                0,
                vec![Constructor {
                    signature: Signature { name: kbox_mk, params: vec![], ty: kbox_mk_ty },
                    fields: 0,
                    unsafe_: false,
                }],
                Flags {
                    is_impredicative: false,
                    is_k: true,
                    has_projections: false,
                    has_eta: false,
                    has_large_elim: true,
                },
            )],
        }))
        .and_then(|()| input.flush())
        .unwrap();

    let bad_k_nest = input.str_name(0, "BadKNest");
    let bad_k_mk = input.str_name(bad_k_nest, "mk");
    let bad_k_c = c(&mut input, bad_k_nest, &[]);
    let bad_k_dom = apps(&mut input, kbox_c, &[bad_k_c]);
    let bad_k_mk_ty = pi(&mut input, &[bad_k_dom], bad_k_c);
    let err = input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![make_ind(
                Signature { name: bad_k_nest, params: vec![], ty: prop },
                0,
                vec![Constructor {
                    signature: Signature { name: bad_k_mk, params: vec![], ty: bad_k_mk_ty },
                    fields: 1,
                    unsafe_: false,
                }],
                Flags {
                    is_impredicative: false,
                    is_k: false,
                    has_projections: false,
                    has_eta: false,
                    has_large_elim: false,
                },
            )],
        }))
        .unwrap_err()
        .to_string();
    assert!(err.contains("K-like"), "nesting under K-like container must fail init_k_target: {err}");
}
