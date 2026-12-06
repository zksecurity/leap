//! Declarations whose meanings are fixed by the semantic theorem or fast paths.
//! Names alone never authorize a primitive interpretation.
use crate::{
    check::{Checker, Result},
    env::{Decl, Environment, Kind},
    term::{Expr, Level, Name, Node, Terms, Univ},
};

/// The constructor names of a reserved inductive, in order.
#[derive(Clone, Copy)]
enum Ctors {
    None,
    TrueIntro,
    EqRefl,
    Nat,
    Bool,
    NonemptyIntro,
    IffIntro,
}

impl Ctors {
    fn len(self) -> usize {
        match self {
            Ctors::None => 0,
            Ctors::Nat | Ctors::Bool => 2,
            _ => 1,
        }
    }
    fn name(self, i: usize) -> &'static str {
        match (self, i) {
            (Ctors::TrueIntro, 0) => "True.intro",
            (Ctors::EqRefl, 0) => "Eq.refl",
            (Ctors::Nat, 0) => "Nat.zero",
            (Ctors::Nat, 1) => "Nat.succ",
            (Ctors::Bool, 0) => "Bool.false",
            (Ctors::Bool, 1) => "Bool.true",
            (Ctors::NonemptyIntro, 0) => "Nonempty.intro",
            (Ctors::IffIntro, 0) => "Iff.intro",
            _ => unreachable!(),
        }
    }
}

enum Shape {
    Inductive(usize, usize, Ctors),
    Constructor(&'static str, usize, usize),
    Axiom,
}

fn quotient_name(name: &str) -> bool {
    matches!(name, "Quot" | "Quot.mk" | "Quot.lift" | "Quot.ind")
}

/// Whether a declaration name must stay fixed during artifact relocation.
pub(crate) fn fixed_artifact_name(name: &str) -> bool {
    reserved_shape(name).is_some()
        || quotient_name(name)
        || crate::term::literal_support_name(name)
        || crate::nbe::named_reduction(name)
}

/// Check a declaration with a reserved name: it is safe, of the reserved kind,
/// and its signature is canonical (up to universe parameter names). Every
/// installation path runs this check on every declaration, whatever its kind
/// or safety. The independent inductive validator additionally checks the
/// complete package, including universes, positivity, elimination permissions
/// and recursor rules.
pub(crate) fn validate(t: &mut Terms, env: &Environment, context: &crate::synthetic::Context, d: &Decl) -> Result<()> {
    let name = env.names()[d.name as usize].as_ref();
    let quotient = quotient_name(name);
    let shape = reserved_shape(name);
    if !quotient && matches!(shape, None) {
        return Ok(());
    }
    if d.unsafe_ || d.partial {
        return Err(format!("reserved declaration is not safe: {name}").into());
    }
    let Some((arity, shape)) = shape else {
        return if matches!(d.kind, Kind::Quot(_)) {
            Ok(())
        } else {
            Err("reserved quotient name is not a quotient declaration".into())
        };
    };
    if d.params.len() != arity {
        return Err(format!("reserved declaration universe arity: {name}").into());
    }
    match (shape, &d.kind) {
        (
            Shape::Inductive(np, ni, expected),
            Kind::Inductive {
                params,
                indices,
                ctors,
                all,
                ..
            },
        ) => {
            if *params != np
                || *indices != ni
                || all.as_slice() != [d.name]
                || !ctors_match(env, ctors, expected)
            {
                return Err(format!("reserved inductive package mismatch: {name}").into());
            }
        }
        (
            Shape::Constructor(parent, np, nf),
            Kind::Constructor {
                induct,
                params,
                fields,
            },
        ) => {
            if env.names()[*induct as usize].as_ref() != parent || *params != np || *fields != nf {
                return Err(format!("reserved constructor mismatch: {name}").into());
            }
        }
        (Shape::Axiom, Kind::Axiom) => {}
        _ => return Err(format!("reserved declaration kind mismatch: {name}").into()),
    }
    let u = if arity == 1 {
        t.level(Univ::Param(d.params[0]))
    } else {
        0
    };
    let mut ck = Checker::new(
        std::mem::take(t),
        env,
        context,
        crate::nbe::Store::default(),
        d.params.clone(),
    );
    let r = check_signature(&mut ck, name, u, d.ty);
    *t = ck.into_parts().0;
    r
}

/// Check that `ty` is the canonical type of reserved declaration `name`.
fn check_signature(ck: &mut Checker<'_>, name: &str, u: Level, ty: Expr) -> Result<()> {
    let expected = expected_type(ck, name, u)?;
    if !ck.en.t.same_structure(ty, expected) {
        return Err(format!("reserved declaration signature mismatch: {name}").into());
    }
    Ok(())
}

/// Whether `ctors` are named as `expected`, in order.
fn ctors_match(env: &Environment, ctors: &[Name], expected: Ctors) -> bool {
    if ctors.len() != expected.len() {
        return false;
    }
    let mut i = 0;
    while i < ctors.len() {
        if env.names()[ctors[i] as usize].as_ref() != expected.name(i) {
            return false;
        }
        i += 1;
    }
    true
}

/// The universe arity and shape of a reserved declaration name.
fn reserved_shape(name: &str) -> Option<(usize, Shape)> {
    Some(match name {
        "False" => (0, Shape::Inductive(0, 0, Ctors::None)),
        "True" => (0, Shape::Inductive(0, 0, Ctors::TrueIntro)),
        "True.intro" => (0, Shape::Constructor("True", 0, 0)),
        "Eq" => (1, Shape::Inductive(2, 1, Ctors::EqRefl)),
        "Eq.refl" => (1, Shape::Constructor("Eq", 2, 0)),
        "Nat" => (0, Shape::Inductive(0, 0, Ctors::Nat)),
        "Nat.zero" => (0, Shape::Constructor("Nat", 0, 0)),
        "Nat.succ" => (0, Shape::Constructor("Nat", 0, 1)),
        "Bool" => (0, Shape::Inductive(0, 0, Ctors::Bool)),
        "Bool.false" | "Bool.true" => (0, Shape::Constructor("Bool", 0, 0)),
        "Nonempty" => (1, Shape::Inductive(1, 0, Ctors::NonemptyIntro)),
        "Nonempty.intro" => (1, Shape::Constructor("Nonempty", 1, 1)),
        "Iff" => (0, Shape::Inductive(2, 0, Ctors::IffIntro)),
        "Iff.intro" => (0, Shape::Constructor("Iff", 2, 2)),
        "propext" => (0, Shape::Axiom),
        "Classical.choice" | "Quot.sound" => (1, Shape::Axiom),
        "Lean.trustCompiler" => (0, Shape::Axiom),
        _ => return None,
    })
}

/// The canonical type of the reserved declaration `name` at universe `u`.
fn expected_type(ck: &mut Checker<'_>, name: &str, u: Level) -> Result<Expr> {
    let one = ck.en.t.succ(0);
    let prop = ck.en.t.node(Node::Sort(0));
    let type_ = ck.en.t.node(Node::Sort(one));
    let sort_u = ck.en.t.node(Node::Sort(u));
    Ok(match name {
        "False" | "True" => prop,
        "Nat" | "Bool" => type_,
        "True.intro" => ck.named_const("True", &[])?,
        "Nat.zero" => ck.named_const("Nat", &[])?,
        "Nat.succ" => {
            let nat = ck.named_const("Nat", &[])?;
            let x = ck.local(nat, None, None);
            ck.bind(&[x], nat, false)
        }
        "Bool.false" | "Bool.true" => ck.named_const("Bool", &[])?,
        "Eq" | "Eq.refl" => {
            let a = ck.local(sort_u, None, None);
            let x = ck.local(a, None, None);
            if name == "Eq" {
                let y = ck.local(a, None, None);
                ck.bind(&[a, x, y], prop, false)
            } else {
                let eq = ck.named_const("Eq", &[u])?;
                let r = ck.en.t.apps(eq, &[a, x, x]);
                ck.bind(&[a, x], r, false)
            }
        }
        "Nonempty" | "Nonempty.intro" | "Classical.choice" => {
            let a = ck.local(sort_u, None, None);
            if name == "Nonempty" {
                ck.bind(&[a], prop, false)
            } else {
                let ne = ck.named_const("Nonempty", &[u])?;
                let ne = ck.en.t.app(ne, a);
                if name == "Nonempty.intro" {
                    let x = ck.local(a, None, None);
                    ck.bind(&[a, x], ne, false)
                } else {
                    let h = ck.local(ne, None, None);
                    ck.bind(&[a, h], a, false)
                }
            }
        }
        "Iff" | "Iff.intro" | "propext" => {
            let a = ck.local(prop, None, None);
            let b = ck.local(prop, None, None);
            if name == "Iff" {
                ck.bind(&[a, b], prop, false)
            } else {
                let iff = ck.named_const("Iff", &[])?;
                let iff = ck.en.t.apps(iff, &[a, b]);
                if name == "Iff.intro" {
                    let x = ck.local(a, None, None);
                    let ab = ck.bind(&[x], b, false);
                    let y = ck.local(b, None, None);
                    let ba = ck.bind(&[y], a, false);
                    let h = ck.local(ab, None, None);
                    let k = ck.local(ba, None, None);
                    ck.bind(&[a, b, h, k], iff, false)
                } else {
                    let h = ck.local(iff, None, None);
                    let eq = ck.named_const("Eq", &[one])?;
                    let eq = ck.en.t.apps(eq, &[prop, a, b]);
                    ck.bind(&[a, b, h], eq, false)
                }
            }
        }
        "Quot.sound" => {
            let a = ck.local(sort_u, None, None);
            let x = ck.local(a, None, None);
            let y = ck.local(a, None, None);
            let relation_type = ck.bind(&[x, y], prop, false);
            let relation = ck.local(relation_type, None, None);
            let rxy = ck.en.t.apps(relation, &[x, y]);
            let h = ck.local(rxy, None, None);
            let q = ck.named_const("Quot", &[u])?;
            let q = ck.en.t.apps(q, &[a, relation]);
            let mk = ck.named_const("Quot.mk", &[u])?;
            let qx = ck.en.t.apps(mk, &[a, relation, x]);
            let qy = ck.en.t.apps(mk, &[a, relation, y]);
            let eq = ck.named_const("Eq", &[u])?;
            let eq = ck.en.t.apps(eq, &[q, qx, qy]);
            ck.bind(&[a, relation, x, y, h], eq, false)
        }
        "Lean.trustCompiler" => ck.named_const("True", &[])?,
        _ => unreachable!(),
    })
}

#[cfg(test)]
mod tests {
    use crate::{
        declaration::{
            Constructor, Declaration, Inductive, InductiveBlock, MutualDefinition, QuotientKind,
            Safety, Signature,
        },
        env::Hints,
        parse::Input,
        term::{Expr, Node},
    };
    use std::{num::NonZeroUsize, sync::Arc};

    const PRELUDE: &str = include_str!("../tests/reserved/prelude.ndjson");
    const NAT_AXIOM: &str = include_str!("../tests/reserved/nat-axiom.ndjson");
    const UNSAFE_NAT: &str = include_str!("../tests/reserved/unsafe-nat.ndjson");
    const PARTIAL_TRUST_COMPILER: &str =
        include_str!("../tests/reserved/partial-trust-compiler.ndjson");
    const RESERVED: [&str; 23] = [
        "False", "True", "True.intro", "Eq", "Eq.refl", "Nat", "Nat.zero", "Nat.succ", "Bool",
        "Bool.false", "Bool.true", "Nonempty", "Nonempty.intro", "Iff", "Iff.intro", "propext",
        "Classical.choice", "Quot", "Quot.mk", "Quot.lift", "Quot.ind", "Quot.sound",
        "Lean.trustCompiler",
    ];

    fn input(threads: usize) -> Input {
        Input::new(NonZeroUsize::new(threads).unwrap())
    }

    /// Assert that both the checking and the trusted reader reject `source` with `message`.
    fn rejected_by_both_readers(source: &str, message: &str) {
        for threads in [1, 2] {
            let error = input(threads).read(source.as_bytes(), None).unwrap_err();
            assert!(error.to_string().contains(message), "{error}");
        }
        let error = input(1).read_trusted(source.as_bytes(), None).unwrap_err();
        assert!(error.to_string().contains(message), "{error}");
    }

    fn type_zero(input: &mut Input) -> Expr {
        let one = input.t.succ(0);
        input.t.node(Node::Sort(one))
    }

    /// `Nat` with its canonical constructors, as a typed block.
    fn nat_block(input: &mut Input, unsafe_: bool) -> InductiveBlock {
        let nat = input.env.str_name(0, "Nat");
        let zero = input.env.str_name(nat, "zero");
        let succ = input.env.str_name(nat, "succ");
        let ty = type_zero(input);
        let nat_type = input.t.constant(nat, &[]);
        let succ_type = input.t.node(Node::Pi(nat_type, nat_type));
        let constructor = |name, ty, fields| Constructor {
            signature: Signature { name, params: vec![], ty },
            fields,
            unsafe_,
        };
        InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature { name: nat, params: vec![], ty },
                indices: 0,
                constructors: vec![constructor(zero, nat_type, 0), constructor(succ, succ_type, 1)],
                unsafe_,
            }],
        }
    }

    #[test]
    fn canonical_prelude_declarations_are_accepted_by_every_reader() {
        for threads in [1, 2] {
            let mut checked = input(threads);
            checked.read(PRELUDE.as_bytes(), None).unwrap();
            for name in RESERVED {
                checked.env.get(checked.env.name_map()[name]).unwrap();
            }
        }
        let mut trusted = input(1);
        trusted.read_trusted(PRELUDE.as_bytes(), None).unwrap();
        assert!(RESERVED.iter().all(|name| trusted.env.name_map().contains_key(*name)));
    }

    #[test]
    fn canonical_typed_nat_is_accepted_and_supports_numerals() {
        let mut input = input(1);
        let block = nat_block(&mut input, false);
        input.declare(Declaration::Inductive(block)).unwrap();
        let nat = input.env.name_map()["Nat"];
        let five = input.env.str_name(0, "five");
        let ty = input.t.constant(nat, &[]);
        let value = input.t.node(Node::Nat(Arc::new(5u32.into())));
        input
            .declare(Declaration::Definition {
                signature: Signature { name: five, params: vec![], ty },
                value,
                hints: Hints::Regular(1),
                safety: Safety::Safe,
            })
            .unwrap();
        input.flush().unwrap();
    }

    #[test]
    fn reserved_axioms_of_the_wrong_kind_are_rejected_on_every_path() {
        rejected_by_both_readers(NAT_AXIOM, "reserved declaration kind mismatch: Nat");
        rejected_by_both_readers(
            include_str!("../verification/counterexamples/axiom-false.ndjson"),
            "reserved declaration kind mismatch: False",
        );
        let mut typed = input(1);
        let nat = typed.env.str_name(0, "Nat");
        let ty = type_zero(&mut typed);
        typed
            .declare(Declaration::Axiom {
                signature: Signature { name: nat, params: vec![], ty },
                unsafe_: false,
            })
            .unwrap();
        let error = typed.flush().unwrap_err();
        assert!(error.to_string().contains("reserved declaration kind mismatch: Nat"), "{error}");
    }

    #[test]
    fn unsafe_reserved_declarations_are_rejected_on_every_path() {
        let unsafe_axiom = NAT_AXIOM.replace(r#""isUnsafe":false"#, r#""isUnsafe":true"#);
        rejected_by_both_readers(&unsafe_axiom, "reserved declaration is not safe: Nat");
        rejected_by_both_readers(UNSAFE_NAT, "reserved declaration is not safe: Nat");
        rejected_by_both_readers(
            PARTIAL_TRUST_COMPILER,
            "reserved declaration is not safe: Lean.trustCompiler",
        );

        let mut typed = input(1);
        let block = nat_block(&mut typed, true);
        let error = typed.declare(Declaration::Inductive(block)).unwrap_err();
        assert!(error.to_string().contains("reserved declaration is not safe: Nat"), "{error}");

        let declarations = |input: &mut Input| {
            let nat = input.env.str_name(0, "Nat");
            let ty = type_zero(input);
            let value = input.t.node(Node::Sort(0));
            let signature = Signature { name: nat, params: vec![], ty };
            vec![
                Declaration::Axiom { signature: signature.clone(), unsafe_: true },
                Declaration::Opaque { signature: signature.clone(), value, unsafe_: true },
                Declaration::Definition {
                    signature: signature.clone(),
                    value,
                    hints: Hints::Opaque,
                    safety: Safety::Partial,
                },
                Declaration::MutualDefinitions {
                    defs: vec![MutualDefinition { signature, value, hints: Hints::Opaque }],
                    safety: Safety::Unsafe,
                },
            ]
        };
        for i in 0..4 {
            let mut typed = input(1);
            let declaration = declarations(&mut typed).swap_remove(i);
            let error = typed.declare(declaration).unwrap_err();
            assert!(error.to_string().contains("reserved declaration is not safe: Nat"), "{error}");
        }
    }

    #[test]
    fn typed_nonblock_paths_reject_reserved_block_names() {
        #[derive(Clone, Copy, Debug)]
        enum NonBlock {
            Axiom(bool),
            Definition(Safety),
            Opaque(bool),
            Theorem,
            Mutual(Safety),
            Quotient(QuotientKind),
        }
        let cases = [
            NonBlock::Axiom(false),
            NonBlock::Axiom(true),
            NonBlock::Definition(Safety::Safe),
            NonBlock::Definition(Safety::Unsafe),
            NonBlock::Definition(Safety::Partial),
            NonBlock::Opaque(false),
            NonBlock::Opaque(true),
            NonBlock::Theorem,
            NonBlock::Mutual(Safety::Unsafe),
            NonBlock::Mutual(Safety::Partial),
            NonBlock::Quotient(QuotientKind::Type),
            NonBlock::Quotient(QuotientKind::Constructor),
            NonBlock::Quotient(QuotientKind::Lift),
            NonBlock::Quotient(QuotientKind::Induction),
        ];
        for spelling in [
            "False", "Eq", "Nat", "Nat.zero", "Nat.succ", "Bool", "Bool.false", "Bool.true",
        ] {
            for case in cases {
                let mut typed = input(1);
                let name = typed.env.name(spelling);
                let params = if spelling == "Eq" { vec![typed.env.name("u")] } else { vec![] };
                let ty = type_zero(&mut typed);
                let value = typed.t.node(Node::Sort(0));
                let signature = Signature { name, params, ty };
                let declaration = match case {
                    NonBlock::Axiom(unsafe_) => Declaration::Axiom { signature, unsafe_ },
                    NonBlock::Definition(safety) => Declaration::Definition {
                        signature, value, hints: Hints::Opaque, safety,
                    },
                    NonBlock::Opaque(unsafe_) => Declaration::Opaque { signature, value, unsafe_ },
                    NonBlock::Theorem => {
                        let claim = typed.env.name("claim");
                        typed.declare(Declaration::Axiom {
                            signature: Signature { name: claim, params: vec![], ty: value },
                            unsafe_: false,
                        }).unwrap();
                        let ty = typed.t.constant(claim, &[]);
                        let evidence = typed.env.name("evidence");
                        typed.declare(Declaration::Axiom {
                            signature: Signature { name: evidence, params: vec![], ty },
                            unsafe_: false,
                        }).unwrap();
                        typed.flush().unwrap();
                        let value = typed.t.constant(evidence, &[]);
                        Declaration::Theorem { signature: Signature { ty, ..signature }, value }
                    }
                    NonBlock::Mutual(safety) => {
                        let sibling = Signature { name: typed.env.name("sibling"), params: vec![], ty };
                        Declaration::MutualDefinitions {
                            defs: vec![
                                MutualDefinition { signature: sibling, value, hints: Hints::Opaque },
                                MutualDefinition { signature, value, hints: Hints::Opaque },
                            ],
                            safety,
                        }
                    }
                    NonBlock::Quotient(kind) => Declaration::Quotient { signature, kind },
                };
                let expected = match case {
                    NonBlock::Axiom(true) | NonBlock::Opaque(true)
                    | NonBlock::Definition(Safety::Unsafe | Safety::Partial) | NonBlock::Mutual(_) => {
                        format!("reserved declaration is not safe: {spelling}")
                    }
                    NonBlock::Quotient(_) => "invalid quotient name".to_owned(),
                    _ => format!("reserved declaration kind mismatch: {spelling}"),
                };
                let error = typed.declare(declaration).and_then(|()| typed.flush()).unwrap_err();
                assert!(error.to_string().contains(&expected), "{spelling} {case:?}: {error}");
            }
        }
    }
}
