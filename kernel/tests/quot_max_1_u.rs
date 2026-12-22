//! Lean 4.38 raised quotient formation (`Quot.{u} ... : Sort (max 1 u)`) and `Quot.sound` at `Eq.{max 1 u}`.
use leap_kernel::{
    declaration::{Constructor, Declaration, Inductive, InductiveBlock, QuotientKind, Safety, Signature},
    env::Hints,
    parse::Input,
    term::{Expr, Level, Name, Node, Univ, universe_args},
};
use std::num::NonZeroUsize;

struct Env {
    input: Input,
    zero: Level,
    one: Level,
    prop: Expr,
    type0: Expr,
    eq: Name,
    eq_refl: Name,
    quot: Name,
    quot_mk: Name,
    quot_lift: Name,
    quot_ind: Name,
}

impl Env {
    fn new_with_eq() -> Self {
        let mut input = Input::new(NonZeroUsize::MIN);
        let zero = input.level(Univ::Zero);
        let one = input.level(Univ::Succ(zero));
        let prop = input.node(Node::Sort(zero));
        let type0 = input.node(Node::Sort(one));

        // inductive Eq.{u} (α : Sort u) (a : α) : α → Prop | refl : Eq α a a
        let eq = input.str_name(0, "Eq");
        let eq_refl = input.str_name(eq, "refl");
        let u = input.str_name(0, "u");
        let lu = input.level(Univ::Param(u));
        let su = input.node(Node::Sort(lu));
        let b0 = input.node(Node::Bound(0));
        let b1 = input.node(Node::Bound(1));
        let eq_c = input.node(Node::Const(eq, universe_args(&[lu])));
        let eq_ty = pi(&mut input, &[su, b0, b1], prop);
        let refl_ret = apps(&mut input, eq_c, &[b1, b0, b0]);
        let refl_ty = pi(&mut input, &[su, b0], refl_ret);
        input
            .declare(Declaration::Inductive(InductiveBlock {
                params: 2,
                types: vec![Inductive {
                    signature: Signature { name: eq, params: vec![u], ty: eq_ty },
                    indices: 1,
                    constructors: vec![Constructor {
                        signature: Signature { name: eq_refl, params: vec![u], ty: refl_ty },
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
            .expect("declare Eq");
        input.flush().expect("flush Eq");

        let quot = input.str_name(0, "Quot");
        let quot_mk = input.str_name(quot, "mk");
        let quot_lift = input.str_name(quot, "lift");
        let quot_ind = input.str_name(quot, "ind");

        Self { input, zero, one, prop, type0, eq, eq_refl, quot, quot_mk, quot_lift, quot_ind }
    }

    fn quot_type_with_result(&mut self, result_level: impl FnOnce(&mut Input, Level, Level) -> Level) -> (Name, Expr) {
        let u = self.input.str_name(0, "u");
        let lu = self.input.level(Univ::Param(u));
        let su = self.input.node(Node::Sort(lu));
        let res = result_level(&mut self.input, self.one, lu);
        let sres = self.input.node(Node::Sort(res));
        let b0 = self.input.node(Node::Bound(0));
        let b1 = self.input.node(Node::Bound(1));
        let rel = pi(&mut self.input, &[b0, b1], self.prop);
        let ty = pi(&mut self.input, &[su, rel], sres);
        (u, ty)
    }

    fn declare_raised_quot_package(&mut self) {
        let (u, quot_ty) = self.quot_type_with_result(|inp, one, lu| inp.level(Univ::Max(one, lu)));
        let v = self.input.str_name(0, "v");
        let lu = self.input.level(Univ::Param(u));
        let lv = self.input.level(Univ::Param(v));
        let su = self.input.node(Node::Sort(lu));
        let sv = self.input.node(Node::Sort(lv));
        let b0 = self.input.node(Node::Bound(0));
        let b1 = self.input.node(Node::Bound(1));
        let b2 = self.input.node(Node::Bound(2));
        let b3 = self.input.node(Node::Bound(3));
        let b4 = self.input.node(Node::Bound(4));
        let rel = pi(&mut self.input, &[b0, b1], self.prop);

        self.input
            .declare(Declaration::Quotient {
                signature: Signature { name: self.quot, params: vec![u], ty: quot_ty },
                kind: QuotientKind::Type,
            })
            .expect("declare Quot");

        // Quot.mk.{u} : (α : Sort u) → (r : α → α → Prop) → (a : α) → Quot.{u} α r
        let q = self.input.node(Node::Const(self.quot, universe_args(&[lu])));
        let q_mk_ret = apps(&mut self.input, q, &[b2, b1]);
        let mk_ty = pi(&mut self.input, &[su, rel, b1], q_mk_ret);
        self.input
            .declare(Declaration::Quotient {
                signature: Signature { name: self.quot_mk, params: vec![u], ty: mk_ty },
                kind: QuotientKind::Constructor,
            })
            .expect("declare Quot.mk");

        // Quot.lift.{u, v} : (α : Sort u) → (r : α → α → Prop) → (β : Sort v) → (f : α → β) →
        //   ((a b : α) → r a b → Eq.{v} β (f a) (f b)) → Quot.{u} α r → β
        let f_ty = pi(&mut self.input, &[b2], b1);
        let r_ab = apps(&mut self.input, b4, &[b1, b0]);
        let eq_v = self.input.node(Node::Const(self.eq, universe_args(&[lv])));
        let fa = apps(&mut self.input, b3, &[b2]);
        let fb = apps(&mut self.input, b3, &[b1]);
        let eq_fa_fb = apps(&mut self.input, eq_v, &[b4, fa, fb]);
        let h_ty = pi(&mut self.input, &[b3, b4, r_ab], eq_fa_fb);
        let q_lift_dom = apps(&mut self.input, q, &[b4, b3]);
        let lift_ty = pi(&mut self.input, &[su, rel, sv, f_ty, h_ty, q_lift_dom], b3);
        self.input
            .declare(Declaration::Quotient {
                signature: Signature { name: self.quot_lift, params: vec![u, v], ty: lift_ty },
                kind: QuotientKind::Lift,
            })
            .expect("declare Quot.lift");

        // Quot.ind.{u} : (α : Sort u) → (r : α → α → Prop) → (β : Quot.{u} α r → Prop) →
        //   ((a : α) → β (Quot.mk.{u} α r a)) → (x : Quot.{u} α r) → β x
        let q_ind_dom = apps(&mut self.input, q, &[b1, b0]);
        let beta_ty = pi(&mut self.input, &[q_ind_dom], self.prop);
        let mk_c = self.input.node(Node::Const(self.quot_mk, universe_args(&[lu])));
        let mk_a = apps(&mut self.input, mk_c, &[b3, b2, b0]);
        let beta_mk_a = apps(&mut self.input, b1, &[mk_a]);
        let ind_h_ty = pi(&mut self.input, &[b2], beta_mk_a);
        let q_x_dom = apps(&mut self.input, q, &[b3, b2]);
        let beta_x = apps(&mut self.input, b2, &[b0]);
        let ind_ty = pi(&mut self.input, &[su, rel, beta_ty, ind_h_ty, q_x_dom], beta_x);
        self.input
            .declare(Declaration::Quotient {
                signature: Signature { name: self.quot_ind, params: vec![u], ty: ind_ty },
                kind: QuotientKind::Induction,
            })
            .expect("declare Quot.ind");

        self.input.flush().expect("flush Quot package");
    }

    fn quot_sound_type_with_eq_level(
        &mut self,
        eq_level: impl FnOnce(&mut Input, Level, Level) -> Level,
    ) -> (Name, Expr) {
        let u = self.input.str_name(0, "u");
        let lu = self.input.level(Univ::Param(u));
        let su = self.input.node(Node::Sort(lu));
        let b0 = self.input.node(Node::Bound(0));
        let b1 = self.input.node(Node::Bound(1));
        let b2 = self.input.node(Node::Bound(2));
        let b3 = self.input.node(Node::Bound(3));
        let b4 = self.input.node(Node::Bound(4));
        let rel = pi(&mut self.input, &[b0, b1], self.prop);
        let rxy = apps(&mut self.input, b2, &[b1, b0]);
        let q_c = self.input.node(Node::Const(self.quot, universe_args(&[lu])));
        let mk_c = self.input.node(Node::Const(self.quot_mk, universe_args(&[lu])));
        let q = apps(&mut self.input, q_c, &[b4, b3]);
        let qx = apps(&mut self.input, mk_c, &[b4, b3, b2]);
        let qy = apps(&mut self.input, mk_c, &[b4, b3, b1]);
        let el = eq_level(&mut self.input, self.one, lu);
        let eq_c = self.input.node(Node::Const(self.eq, universe_args(&[el])));
        let eq_app = apps(&mut self.input, eq_c, &[q, qx, qy]);
        let ty = pi(&mut self.input, &[su, rel, b1, b2, rxy], eq_app);
        (u, ty)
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

#[test]
fn quot_rejects_legacy_sort_u_and_reversed_max_and_accepts_max_1_u() {
    // Legacy Sort u must be rejected.
    let mut legacy = Env::new_with_eq();
    let (u, ty) = legacy.quot_type_with_result(|_, _, lu| lu);
    let err = legacy
        .input
        .declare(Declaration::Quotient {
            signature: Signature { name: legacy.quot, params: vec![u], ty },
            kind: QuotientKind::Type,
        })
        .unwrap_err()
        .to_string();
    assert!(err.contains("quotient declaration type mismatch"), "{err}");

    // Reversed Sort (max u 1) must also be rejected under exact structural comparison.
    let mut rev = Env::new_with_eq();
    let (u, ty) = rev.quot_type_with_result(|inp, one, lu| inp.level(Univ::Max(lu, one)));
    let err = rev
        .input
        .declare(Declaration::Quotient {
            signature: Signature { name: rev.quot, params: vec![u], ty },
            kind: QuotientKind::Type,
        })
        .unwrap_err()
        .to_string();
    assert!(err.contains("quotient declaration type mismatch"), "{err}");

    // Raised Sort (max 1 u) succeeds for the full quotient package.
    let mut raised = Env::new_with_eq();
    raised.declare_raised_quot_package();
}

#[test]
fn quot_sound_rejects_legacy_eq_u_and_reversed_max_and_accepts_eq_max_1_u() {
    let mut env = Env::new_with_eq();
    env.declare_raised_quot_package();
    let sound = env.input.str_name(env.quot, "sound");

    // Legacy Eq.{u} rejected.
    let cp = env.input.checkpoint().expect("checkpoint legacy");
    let (u, legacy_ty) = env.quot_sound_type_with_eq_level(|_, _, lu| lu);
    let err = env
        .input
        .declare(Declaration::Axiom {
            signature: Signature { name: sound, params: vec![u], ty: legacy_ty },
            unsafe_: false,
        })
        .unwrap_err()
        .to_string();
    assert!(err.contains("reserved declaration signature mismatch: Quot.sound"), "{err}");
    env.input.rollback(cp).expect("rollback legacy");

    // Reversed Eq.{max u 1} rejected.
    let cp = env.input.checkpoint().expect("checkpoint rev");
    let (u, rev_ty) = env.quot_sound_type_with_eq_level(|inp, one, lu| inp.level(Univ::Max(lu, one)));
    let err = env
        .input
        .declare(Declaration::Axiom {
            signature: Signature { name: sound, params: vec![u], ty: rev_ty },
            unsafe_: false,
        })
        .unwrap_err()
        .to_string();
    assert!(err.contains("reserved declaration signature mismatch: Quot.sound"), "{err}");
    env.input.rollback(cp).expect("rollback rev");

    // Raised Eq.{max 1 u} accepted and flushes cleanly.
    let (u, raised_ty) = env.quot_sound_type_with_eq_level(|inp, one, lu| inp.level(Univ::Max(one, lu)));
    env.input
        .declare(Declaration::Axiom {
            signature: Signature { name: sound, params: vec![u], ty: raised_ty },
            unsafe_: false,
        })
        .expect("declare Quot.sound");
    env.input.flush().expect("flush Quot.sound");
}

#[test]
fn quot_of_prop_is_type_zero_and_not_prop() {
    let mut env = Env::new_with_eq();
    env.declare_raised_quot_package();

    let b0 = env.input.node(Node::Bound(0));
    let b1 = env.input.node(Node::Bound(1));
    let rel = pi(&mut env.input, &[b0, b1], env.prop);
    let q0 = env.input.node(Node::Const(env.quot, universe_args(&[env.zero])));
    let q_pr = apps(&mut env.input, q0, &[b1, b0]);

    // `(P : Prop) → (r : P → P → Prop) → Type 0 := fun P r => Quot.{0} P r` succeeds.
    let ok_name = env.input.str_name(0, "quotOfPropIsType");
    let ok_ty = pi(&mut env.input, &[env.prop, rel], env.type0);
    let ok_val = lam(&mut env.input, &[env.prop, rel], q_pr);
    env.input
        .declare(Declaration::Definition {
            signature: Signature { name: ok_name, params: vec![], ty: ok_ty },
            value: ok_val,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .expect("enqueue quotOfPropIsType");
    env.input.flush().expect("Quot.{0} P r has type Type 0");

    // Claiming `: Prop` must fail on flush.
    let cp = env.input.checkpoint().expect("checkpoint");
    let bad_name = env.input.str_name(0, "quotOfPropNotProp");
    let bad_ty = pi(&mut env.input, &[env.prop, rel], env.prop);
    let bad_val = lam(&mut env.input, &[env.prop, rel], q_pr);
    let res = env
        .input
        .declare(Declaration::Definition {
            signature: Signature { name: bad_name, params: vec![], ty: bad_ty },
            value: bad_val,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .and_then(|()| env.input.flush());
    assert!(res.is_err(), "Quot.{{0}} P r must not have type Prop");
    env.input.rollback(cp).expect("rollback");
}

#[test]
fn quot_of_prop_no_proof_irrel_but_mk_inherits_carrier_proof_irrel() {
    let mut env = Env::new_with_eq();
    env.declare_raised_quot_package();

    let b0 = env.input.node(Node::Bound(0));
    let b1 = env.input.node(Node::Bound(1));
    let b2 = env.input.node(Node::Bound(2));
    let b3 = env.input.node(Node::Bound(3));
    let rel = pi(&mut env.input, &[b0, b1], env.prop);
    let q0 = env.input.node(Node::Const(env.quot, universe_args(&[env.zero])));
    let mk0 = env.input.node(Node::Const(env.quot_mk, universe_args(&[env.zero])));
    let eq1 = env.input.node(Node::Const(env.eq, universe_args(&[env.one])));
    let refl1 = env.input.node(Node::Const(env.eq_refl, universe_args(&[env.one])));

    // `∀ (P : Prop) (r : P → P → Prop) (x y : Quot.{0} P r), Eq.{1} (Quot.{0} P r) x y` via `Eq.refl` must FAIL.
    let q_ret = apps(&mut env.input, q0, &[b3, b2]);
    let cp = env.input.checkpoint().expect("checkpoint");
    let q_x = apps(&mut env.input, q0, &[b1, b0]);
    let q_y = apps(&mut env.input, q0, &[b2, b1]);
    let bad_ret = apps(&mut env.input, eq1, &[q_ret, b1, b0]);
    let bad_ty = pi(&mut env.input, &[env.prop, rel, q_x, q_y], bad_ret);
    let bad_body = apps(&mut env.input, refl1, &[q_ret, b1]);
    let bad_val = lam(&mut env.input, &[env.prop, rel, q_x, q_y], bad_body);
    let bad_name = env.input.str_name(0, "quotOfPropNoProofIrrel");
    let res = env
        .input
        .declare(Declaration::Theorem {
            signature: Signature { name: bad_name, params: vec![], ty: bad_ty },
            value: bad_val,
        })
        .and_then(|()| env.input.flush());
    assert!(res.is_err(), "two arbitrary inhabitants of Quot.{{0}} P r must not convert by proof irrelevance");
    env.input.rollback(cp).expect("rollback");

    // `∀ (P : Prop) (r : P → P → Prop) (a b : P), Eq.{1} (Quot.{0} P r) (Quot.mk a) (Quot.mk b)` via `Eq.refl` SUCCEEDS.
    let mk_a = apps(&mut env.input, mk0, &[b3, b2, b1]);
    let mk_b = apps(&mut env.input, mk0, &[b3, b2, b0]);
    let ok_ret = apps(&mut env.input, eq1, &[q_ret, mk_a, mk_b]);
    let ok_ty = pi(&mut env.input, &[env.prop, rel, b1, b2], ok_ret);
    let ok_body = apps(&mut env.input, refl1, &[q_ret, mk_a]);
    let ok_val = lam(&mut env.input, &[env.prop, rel, b1, b2], ok_body);
    let ok_name = env.input.str_name(0, "quotMkPropProofIrrel");
    env.input
        .declare(Declaration::Theorem {
            signature: Signature { name: ok_name, params: vec![], ty: ok_ty },
            value: ok_val,
        })
        .expect("declare quotMkPropProofIrrel");
    env.input.flush().expect("Quot.mk a ≡ Quot.mk b by proof irrelevance at carrier P : Prop");
}

#[test]
fn quot_lift_and_ind_reduce_on_mk_and_lift_stays_stuck_on_neutral_prop_quot() {
    let mut env = Env::new_with_eq();
    env.declare_raised_quot_package();

    let b0 = env.input.node(Node::Bound(0));
    let b1 = env.input.node(Node::Bound(1));
    let b2 = env.input.node(Node::Bound(2));
    let b3 = env.input.node(Node::Bound(3));
    let b4 = env.input.node(Node::Bound(4));
    let b5 = env.input.node(Node::Bound(5));
    let b6 = env.input.node(Node::Bound(6));
    let rel = pi(&mut env.input, &[b0, b1], env.prop);
    let q0 = env.input.node(Node::Const(env.quot, universe_args(&[env.zero])));
    let mk0 = env.input.node(Node::Const(env.quot_mk, universe_args(&[env.zero])));
    let lift01 = env.input.node(Node::Const(env.quot_lift, universe_args(&[env.zero, env.one])));
    let ind0 = env.input.node(Node::Const(env.quot_ind, universe_args(&[env.zero])));
    let eq1 = env.input.node(Node::Const(env.eq, universe_args(&[env.one])));
    let refl1 = env.input.node(Node::Const(env.eq_refl, universe_args(&[env.one])));

    // Context: (P : Prop) (r : P → P → Prop) (B : Type 0) (f : P → B) (h : ∀ a b : P, r a b → Eq.{1} B (f a) (f b))
    let f_ty = pi(&mut env.input, &[b2], b1);
    let r_ab = apps(&mut env.input, b4, &[b1, b0]);
    let fa = apps(&mut env.input, b3, &[b2]);
    let fb = apps(&mut env.input, b3, &[b1]);
    let eq_fa_fb = apps(&mut env.input, eq1, &[b4, fa, fb]);
    let h_ty = pi(&mut env.input, &[b3, b4, r_ab], eq_fa_fb);

    // 1. `Quot.lift.{0, 1} P r B f h (Quot.mk.{0} P r a) = f a` by `Eq.refl` SUCCEEDS.
    // Under `(a : P)`: P=#5, r=#4, B=#3, f=#2, h=#1, a=#0.
    let mk_a = apps(&mut env.input, mk0, &[b5, b4, b0]);
    let lift_mk = apps(&mut env.input, lift01, &[b5, b4, b3, b2, b1, mk_a]);
    let f_a = apps(&mut env.input, b2, &[b0]);
    let lift_ok_ret = apps(&mut env.input, eq1, &[b3, lift_mk, f_a]);
    let lift_ok_ty = pi(&mut env.input, &[env.prop, rel, env.type0, f_ty, h_ty, b4], lift_ok_ret);
    let lift_ok_body = apps(&mut env.input, refl1, &[b3, f_a]);
    let lift_ok_val = lam(&mut env.input, &[env.prop, rel, env.type0, f_ty, h_ty, b4], lift_ok_body);
    let lift_ok_name = env.input.str_name(0, "quotLiftMkPropCarrier");
    env.input
        .declare(Declaration::Theorem {
            signature: Signature { name: lift_ok_name, params: vec![], ty: lift_ok_ty },
            value: lift_ok_val,
        })
        .expect("declare quotLiftMkPropCarrier");
    env.input.flush().expect("Quot.lift reduces on Quot.mk at u = 0");

    // 2. `Quot.lift.{0, 1} P r B f h x = f z` (for rigid `x : Quot.{0} P r`, `z : P`) by `Eq.refl` MUST FAIL.
    // Under `(z : P) (x : Quot.{0} P r)`: P=#6, r=#5, B=#4, f=#3, h=#2, z=#1, x=#0.
    let cp = env.input.checkpoint().expect("checkpoint");
    let q_dom = apps(&mut env.input, q0, &[b5, b4]);
    let lift_x = apps(&mut env.input, lift01, &[b6, b5, b4, b3, b2, b0]);
    let f_z = apps(&mut env.input, b3, &[b1]);
    let lift_bad_ret = apps(&mut env.input, eq1, &[b4, lift_x, f_z]);
    let lift_bad_ty = pi(&mut env.input, &[env.prop, rel, env.type0, f_ty, h_ty, b4, q_dom], lift_bad_ret);
    let lift_bad_body = apps(&mut env.input, refl1, &[b4, f_z]);
    let lift_bad_val = lam(&mut env.input, &[env.prop, rel, env.type0, f_ty, h_ty, b4, q_dom], lift_bad_body);
    let lift_bad_name = env.input.str_name(0, "quotLiftNoProofIrrel");
    let res = env
        .input
        .declare(Declaration::Theorem {
            signature: Signature { name: lift_bad_name, params: vec![], ty: lift_bad_ty },
            value: lift_bad_val,
        })
        .and_then(|()| env.input.flush());
    assert!(res.is_err(), "Quot.lift on rigid Quot.{{0}} P r must stay stuck");
    env.input.rollback(cp).expect("rollback");

    // 3. `Quot.ind.{0} P r B g (Quot.mk.{0} P r a) : B (Quot.mk.{0} P r a)` converts to `g a`.
    // Context: (P : Prop) (r : P → P → Prop) (B : Quot.{0} P r → Prop) (g : ∀ a : P, B (Quot.mk a)) (a : P).
    // Under `(a : P)`: P=#4, r=#3, B=#2, g=#1, a=#0.
    let q_ind_dom = apps(&mut env.input, q0, &[b1, b0]);
    let beta_ty = pi(&mut env.input, &[q_ind_dom], env.prop);
    let mk_g = apps(&mut env.input, mk0, &[b3, b2, b0]);
    let g_ret = apps(&mut env.input, b1, &[mk_g]);
    let g_ty = pi(&mut env.input, &[b2], g_ret);
    let mk_a4 = apps(&mut env.input, mk0, &[b4, b3, b0]);
    let ind_mk = apps(&mut env.input, ind0, &[b4, b3, b2, b1, mk_a4]);
    let b_mk_a4 = apps(&mut env.input, b2, &[mk_a4]);
    let eq0 = env.input.node(Node::Const(env.eq, universe_args(&[env.zero])));
    let refl0 = env.input.node(Node::Const(env.eq_refl, universe_args(&[env.zero])));
    let g_a = apps(&mut env.input, b1, &[b0]);
    let ind_ok_ret = apps(&mut env.input, eq0, &[b_mk_a4, ind_mk, g_a]);
    let ind_ok_ty = pi(&mut env.input, &[env.prop, rel, beta_ty, g_ty, b3], ind_ok_ret);
    let ind_ok_body = apps(&mut env.input, refl0, &[b_mk_a4, g_a]);
    let ind_ok_val = lam(&mut env.input, &[env.prop, rel, beta_ty, g_ty, b3], ind_ok_body);
    let ind_ok_name = env.input.str_name(0, "quotIndMkPropCarrier");
    env.input
        .declare(Declaration::Theorem {
            signature: Signature { name: ind_ok_name, params: vec![], ty: ind_ok_ty },
            value: ind_ok_val,
        })
        .expect("declare quotIndMkPropCarrier");
    env.input.flush().expect("Quot.ind reduces on Quot.mk at u = 0");
}

/// Exact stock Lean v4.38.0-rc1 (`4b0b4e960f`) `lean4export` trees from `Init.Prelude`
/// replayed 1-to-1 through the public typed API (`Input::declare`): `Eq`, `Quot`,
/// `Quot.mk`, `Quot.lift`, `Quot.ind`, and `Quot.sound`.
/// (Direct `Quot.ind` reduction at both level 0 and positive levels is additionally
/// exercised via `whnf_under` in `parse::artifact::tests::an_import_roots_quotients_reduce`.)
#[test]
fn stock_438_rc1_quotient_export_trees_accepted() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let mut names: Vec<Name> = vec![0];
    let mut levels: Vec<Level> = vec![input.level(Univ::Zero)];
    let mut exprs: Vec<Expr> = Vec::new();
    assert_eq!(names.len(), 1); names.push(input.str_name(names[0], "Eq"));
    assert_eq!(names.len(), 2); names.push(input.str_name(names[0], "u_1"));
    assert_eq!(levels.len(), 1); levels.push(input.level(Univ::Param(names[2])));
    assert_eq!(names.len(), 3); names.push(input.str_name(names[0], "α"));
    assert_eq!(exprs.len(), 0); exprs.push(input.node(Node::Sort(levels[1])));
    assert_eq!(names.len(), 4); names.push(input.str_name(names[0], "a"));
    assert_eq!(names.len(), 5); names.push(input.str_name(names[4], "_@"));
    assert_eq!(names.len(), 6); names.push(input.str_name(names[5], "_internal"));
    assert_eq!(names.len(), 7); names.push(input.str_name(names[6], "_hyg"));
    assert_eq!(names.len(), 8); names.push(input.num_name(names[7], 0u32.into()));
    assert_eq!(exprs.len(), 1); exprs.push(input.node(Node::Bound(0)));
    assert_eq!(exprs.len(), 2); exprs.push(input.node(Node::Bound(1)));
    assert_eq!(exprs.len(), 3); exprs.push(input.node(Node::Sort(levels[0])));
    assert_eq!(exprs.len(), 4); exprs.push(input.node(Node::Pi(exprs[2], exprs[3])));
    assert_eq!(exprs.len(), 5); exprs.push(input.node(Node::Pi(exprs[1], exprs[4])));
    assert_eq!(exprs.len(), 6); exprs.push(input.node(Node::Pi(exprs[0], exprs[5])));
    assert_eq!(names.len(), 9); names.push(input.str_name(names[1], "refl"));
    assert_eq!(exprs.len(), 7); exprs.push(input.node(Node::Const(names[1], universe_args(&[levels[1]]))));
    assert_eq!(exprs.len(), 8); exprs.push(input.node(Node::App(exprs[7], exprs[2])));
    assert_eq!(exprs.len(), 9); exprs.push(input.node(Node::App(exprs[8], exprs[1])));
    assert_eq!(exprs.len(), 10); exprs.push(input.node(Node::App(exprs[9], exprs[1])));
    assert_eq!(exprs.len(), 11); exprs.push(input.node(Node::Pi(exprs[1], exprs[10])));
    assert_eq!(exprs.len(), 12); exprs.push(input.node(Node::Pi(exprs[0], exprs[11])));
    assert_eq!(names.len(), 10); names.push(input.str_name(names[1], "rec"));
    assert_eq!(names.len(), 11); names.push(input.str_name(names[0], "u"));
    assert_eq!(levels.len(), 2); levels.push(input.level(Univ::Param(names[11])));
    assert_eq!(names.len(), 12); names.push(input.str_name(names[0], "motive"));
    assert_eq!(names.len(), 13); names.push(input.str_name(names[0], "t"));
    assert_eq!(exprs.len(), 13); exprs.push(input.node(Node::Bound(2)));
    assert_eq!(exprs.len(), 14); exprs.push(input.node(Node::App(exprs[7], exprs[13])));
    assert_eq!(exprs.len(), 15); exprs.push(input.node(Node::App(exprs[14], exprs[2])));
    assert_eq!(exprs.len(), 16); exprs.push(input.node(Node::App(exprs[15], exprs[1])));
    assert_eq!(exprs.len(), 17); exprs.push(input.node(Node::Sort(levels[2])));
    assert_eq!(exprs.len(), 18); exprs.push(input.node(Node::Pi(exprs[16], exprs[17])));
    assert_eq!(exprs.len(), 19); exprs.push(input.node(Node::Pi(exprs[2], exprs[18])));
    assert_eq!(names.len(), 14); names.push(input.str_name(names[0], "refl"));
    assert_eq!(exprs.len(), 20); exprs.push(input.node(Node::App(exprs[1], exprs[2])));
    assert_eq!(exprs.len(), 21); exprs.push(input.node(Node::Const(names[9], universe_args(&[levels[1]]))));
    assert_eq!(exprs.len(), 22); exprs.push(input.node(Node::App(exprs[21], exprs[13])));
    assert_eq!(exprs.len(), 23); exprs.push(input.node(Node::App(exprs[22], exprs[2])));
    assert_eq!(exprs.len(), 24); exprs.push(input.node(Node::App(exprs[20], exprs[23])));
    assert_eq!(exprs.len(), 25); exprs.push(input.node(Node::Bound(3)));
    assert_eq!(exprs.len(), 26); exprs.push(input.node(Node::Bound(4)));
    assert_eq!(exprs.len(), 27); exprs.push(input.node(Node::App(exprs[7], exprs[26])));
    assert_eq!(exprs.len(), 28); exprs.push(input.node(Node::App(exprs[27], exprs[25])));
    assert_eq!(exprs.len(), 29); exprs.push(input.node(Node::App(exprs[28], exprs[1])));
    assert_eq!(exprs.len(), 30); exprs.push(input.node(Node::App(exprs[25], exprs[2])));
    assert_eq!(exprs.len(), 31); exprs.push(input.node(Node::App(exprs[30], exprs[1])));
    assert_eq!(exprs.len(), 32); exprs.push(input.node(Node::Pi(exprs[29], exprs[31])));
    assert_eq!(exprs.len(), 33); exprs.push(input.node(Node::Pi(exprs[25], exprs[32])));
    assert_eq!(exprs.len(), 34); exprs.push(input.node(Node::Pi(exprs[24], exprs[33])));
    assert_eq!(exprs.len(), 35); exprs.push(input.node(Node::Pi(exprs[19], exprs[34])));
    assert_eq!(exprs.len(), 36); exprs.push(input.node(Node::Pi(exprs[1], exprs[35])));
    assert_eq!(exprs.len(), 37); exprs.push(input.node(Node::Pi(exprs[0], exprs[36])));
    assert_eq!(exprs.len(), 38); exprs.push(input.node(Node::Lam(exprs[24], exprs[1])));
    assert_eq!(exprs.len(), 39); exprs.push(input.node(Node::Lam(exprs[19], exprs[38])));
    assert_eq!(exprs.len(), 40); exprs.push(input.node(Node::Lam(exprs[1], exprs[39])));
    assert_eq!(exprs.len(), 41); exprs.push(input.node(Node::Lam(exprs[0], exprs[40])));
    input.declare(Declaration::Inductive(InductiveBlock {
        params: 2,
        types: vec![Inductive {
            signature: Signature { name: names[1], params: vec![names[2]], ty: exprs[6] },
            indices: 1,
            constructors: vec![Constructor {
                signature: Signature { name: names[9], params: vec![names[2]], ty: exprs[12] },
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
    })).expect("declare stock Eq");
    assert_eq!(names.len(), 15); names.push(input.str_name(names[0], "Quot"));
    assert_eq!(names.len(), 16); names.push(input.str_name(names[0], "r"));
    assert_eq!(levels.len(), 3); levels.push(input.level(Univ::Succ(levels[0])));
    assert_eq!(levels.len(), 4); levels.push(input.level(Univ::Max(levels[3], levels[2])));
    assert_eq!(exprs.len(), 42); exprs.push(input.node(Node::Sort(levels[4])));
    assert_eq!(exprs.len(), 43); exprs.push(input.node(Node::Pi(exprs[5], exprs[42])));
    assert_eq!(exprs.len(), 44); exprs.push(input.node(Node::Pi(exprs[17], exprs[43])));
    input.declare(Declaration::Quotient {
        signature: Signature { name: names[15], params: vec![names[11]], ty: exprs[44] },
        kind: QuotientKind::Type,
    }).expect("declare stock Quot type");
    assert_eq!(names.len(), 17); names.push(input.str_name(names[15], "mk"));
    assert_eq!(exprs.len(), 45); exprs.push(input.node(Node::Const(names[15], universe_args(&[levels[2]]))));
    assert_eq!(exprs.len(), 46); exprs.push(input.node(Node::App(exprs[45], exprs[13])));
    assert_eq!(exprs.len(), 47); exprs.push(input.node(Node::App(exprs[46], exprs[2])));
    assert_eq!(exprs.len(), 48); exprs.push(input.node(Node::Pi(exprs[2], exprs[47])));
    assert_eq!(exprs.len(), 49); exprs.push(input.node(Node::Pi(exprs[5], exprs[48])));
    assert_eq!(exprs.len(), 50); exprs.push(input.node(Node::Pi(exprs[17], exprs[49])));
    input.declare(Declaration::Quotient {
        signature: Signature { name: names[17], params: vec![names[11]], ty: exprs[50] },
        kind: QuotientKind::Constructor,
    }).expect("declare stock Quot ctor");
    assert_eq!(names.len(), 18); names.push(input.str_name(names[15], "lift"));
    assert_eq!(names.len(), 19); names.push(input.str_name(names[0], "v"));
    assert_eq!(levels.len(), 5); levels.push(input.level(Univ::Param(names[19])));
    assert_eq!(names.len(), 20); names.push(input.str_name(names[0], "β"));
    assert_eq!(exprs.len(), 51); exprs.push(input.node(Node::Sort(levels[5])));
    assert_eq!(names.len(), 21); names.push(input.str_name(names[0], "f"));
    assert_eq!(exprs.len(), 52); exprs.push(input.node(Node::Pi(exprs[13], exprs[2])));
    assert_eq!(names.len(), 22); names.push(input.str_name(names[0], "b"));
    assert_eq!(exprs.len(), 53); exprs.push(input.node(Node::App(exprs[26], exprs[2])));
    assert_eq!(exprs.len(), 54); exprs.push(input.node(Node::App(exprs[53], exprs[1])));
    assert_eq!(exprs.len(), 55); exprs.push(input.node(Node::Const(names[1], universe_args(&[levels[5]]))));
    assert_eq!(exprs.len(), 56); exprs.push(input.node(Node::App(exprs[55], exprs[26])));
    assert_eq!(exprs.len(), 57); exprs.push(input.node(Node::App(exprs[25], exprs[13])));
    assert_eq!(exprs.len(), 58); exprs.push(input.node(Node::App(exprs[56], exprs[57])));
    assert_eq!(exprs.len(), 59); exprs.push(input.node(Node::App(exprs[58], exprs[30])));
    assert_eq!(exprs.len(), 60); exprs.push(input.node(Node::Pi(exprs[54], exprs[59])));
    assert_eq!(exprs.len(), 61); exprs.push(input.node(Node::Pi(exprs[26], exprs[60])));
    assert_eq!(exprs.len(), 62); exprs.push(input.node(Node::Pi(exprs[25], exprs[61])));
    assert_eq!(exprs.len(), 63); exprs.push(input.node(Node::App(exprs[45], exprs[26])));
    assert_eq!(exprs.len(), 64); exprs.push(input.node(Node::App(exprs[63], exprs[25])));
    assert_eq!(exprs.len(), 65); exprs.push(input.node(Node::Pi(exprs[64], exprs[25])));
    assert_eq!(exprs.len(), 66); exprs.push(input.node(Node::Pi(exprs[62], exprs[65])));
    assert_eq!(exprs.len(), 67); exprs.push(input.node(Node::Pi(exprs[52], exprs[66])));
    assert_eq!(exprs.len(), 68); exprs.push(input.node(Node::Pi(exprs[51], exprs[67])));
    assert_eq!(exprs.len(), 69); exprs.push(input.node(Node::Pi(exprs[5], exprs[68])));
    assert_eq!(exprs.len(), 70); exprs.push(input.node(Node::Pi(exprs[17], exprs[69])));
    input.declare(Declaration::Quotient {
        signature: Signature { name: names[18], params: vec![names[11], names[19]], ty: exprs[70] },
        kind: QuotientKind::Lift,
    }).expect("declare stock Quot lift");
    assert_eq!(names.len(), 23); names.push(input.str_name(names[15], "ind"));
    assert_eq!(exprs.len(), 71); exprs.push(input.node(Node::App(exprs[45], exprs[2])));
    assert_eq!(exprs.len(), 72); exprs.push(input.node(Node::App(exprs[71], exprs[1])));
    assert_eq!(exprs.len(), 73); exprs.push(input.node(Node::Pi(exprs[72], exprs[3])));
    assert_eq!(names.len(), 24); names.push(input.str_name(names[0], "mk"));
    assert_eq!(exprs.len(), 74); exprs.push(input.node(Node::Const(names[17], universe_args(&[levels[2]]))));
    assert_eq!(exprs.len(), 75); exprs.push(input.node(Node::App(exprs[74], exprs[25])));
    assert_eq!(exprs.len(), 76); exprs.push(input.node(Node::App(exprs[75], exprs[13])));
    assert_eq!(exprs.len(), 77); exprs.push(input.node(Node::App(exprs[76], exprs[1])));
    assert_eq!(exprs.len(), 78); exprs.push(input.node(Node::App(exprs[2], exprs[77])));
    assert_eq!(exprs.len(), 79); exprs.push(input.node(Node::Pi(exprs[13], exprs[78])));
    assert_eq!(names.len(), 25); names.push(input.str_name(names[0], "q"));
    assert_eq!(exprs.len(), 80); exprs.push(input.node(Node::App(exprs[45], exprs[25])));
    assert_eq!(exprs.len(), 81); exprs.push(input.node(Node::App(exprs[80], exprs[13])));
    assert_eq!(exprs.len(), 82); exprs.push(input.node(Node::App(exprs[13], exprs[1])));
    assert_eq!(exprs.len(), 83); exprs.push(input.node(Node::Pi(exprs[81], exprs[82])));
    assert_eq!(exprs.len(), 84); exprs.push(input.node(Node::Pi(exprs[79], exprs[83])));
    assert_eq!(exprs.len(), 85); exprs.push(input.node(Node::Pi(exprs[73], exprs[84])));
    assert_eq!(exprs.len(), 86); exprs.push(input.node(Node::Pi(exprs[5], exprs[85])));
    assert_eq!(exprs.len(), 87); exprs.push(input.node(Node::Pi(exprs[17], exprs[86])));
    input.declare(Declaration::Quotient {
        signature: Signature { name: names[23], params: vec![names[11]], ty: exprs[87] },
        kind: QuotientKind::Induction,
    }).expect("declare stock Quot ind");
    assert_eq!(names.len(), 26); names.push(input.str_name(names[15], "sound"));
    assert_eq!(exprs.len(), 88); exprs.push(input.node(Node::App(exprs[13], exprs[2])));
    assert_eq!(exprs.len(), 89); exprs.push(input.node(Node::App(exprs[88], exprs[1])));
    assert_eq!(exprs.len(), 90); exprs.push(input.node(Node::Const(names[1], universe_args(&[levels[4]]))));
    assert_eq!(exprs.len(), 91); exprs.push(input.node(Node::App(exprs[90], exprs[64])));
    assert_eq!(exprs.len(), 92); exprs.push(input.node(Node::App(exprs[74], exprs[26])));
    assert_eq!(exprs.len(), 93); exprs.push(input.node(Node::App(exprs[92], exprs[25])));
    assert_eq!(exprs.len(), 94); exprs.push(input.node(Node::App(exprs[93], exprs[13])));
    assert_eq!(exprs.len(), 95); exprs.push(input.node(Node::App(exprs[91], exprs[94])));
    assert_eq!(exprs.len(), 96); exprs.push(input.node(Node::App(exprs[93], exprs[2])));
    assert_eq!(exprs.len(), 97); exprs.push(input.node(Node::App(exprs[95], exprs[96])));
    assert_eq!(exprs.len(), 98); exprs.push(input.node(Node::Pi(exprs[89], exprs[97])));
    assert_eq!(exprs.len(), 99); exprs.push(input.node(Node::Pi(exprs[13], exprs[98])));
    assert_eq!(exprs.len(), 100); exprs.push(input.node(Node::Pi(exprs[2], exprs[99])));
    assert_eq!(exprs.len(), 101); exprs.push(input.node(Node::Pi(exprs[5], exprs[100])));
    assert_eq!(exprs.len(), 102); exprs.push(input.node(Node::Pi(exprs[17], exprs[101])));
    input.declare(Declaration::Axiom {
        signature: Signature { name: names[26], params: vec![names[11]], ty: exprs[102] },
        unsafe_: false,
    }).expect("declare stock Quot.sound");
    input.flush().expect("flush stock Lean 4.38.0-rc1 quotient closure");
    for idx in [1usize, 9, 10, 15, 17, 18, 23, 26] {
        assert!(input.declared(names[idx]), "expected stock declaration name[{idx}] installed");
    }
}
