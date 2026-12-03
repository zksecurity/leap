//! Runtime initialization agrees with the fixed syntax emitted for the Lean proof.
//! Fixtures construct names, levels, expressions, declarations and groups directly;
//! they do not call the JSON decoder or reference loader.
use super::*;

struct ImageBuilder {
    reference: Reference,
    n: Vec<Name>,
    u: Vec<Level>,
    e: Vec<Expr>,
}
impl ImageBuilder {
    fn new(names: usize, levels: usize, expressions: usize) -> Self {
        Self {
            reference: Reference {
                input: Input::new(NonZeroUsize::MIN),
                declarations: FxHashMap::default(),
                group: FxHashMap::default(),
            },
            n: vec![0; names],
            u: vec![0; levels],
            e: vec![0; expressions],
        }
    }
    fn insert(&mut self, decl: Decl) {
        assert!(
            self.reference
                .declarations
                .insert(decl.name, decl)
                .is_none()
        );
    }
    fn group(&mut self, members: Vec<Name>) {
        for &name in &members {
            assert!(self.reference.group.insert(name, members.clone()).is_none());
        }
    }
}

/// Direct-construction records generated beside the Lean images. This test-only
/// reader uses kernel constructors without the NDJSON decoder or reference loader.
struct Fixture<'a>(&'a [u8]);
impl<'a> Fixture<'a> {
    fn take(&mut self, len: usize) -> &'a [u8] {
        let (value, rest) = self.0.split_at(len);
        self.0 = rest;
        value
    }
    fn byte(&mut self) -> u8 {
        self.take(1)[0]
    }
    fn word(&mut self) -> u32 {
        u32::from_le_bytes(self.take(4).try_into().unwrap())
    }
    fn index(&mut self) -> usize {
        usize::try_from(self.word()).unwrap()
    }
    fn flag(&mut self) -> bool {
        match self.byte() {
            0 => false,
            1 => true,
            _ => panic!("invalid fixture flag"),
        }
    }
    fn text(&mut self) -> &'a str {
        let len = self.index();
        std::str::from_utf8(self.take(len)).unwrap()
    }
    fn names(&mut self, b: &ImageBuilder) -> Vec<Name> {
        (0..self.index()).map(|_| b.n[self.index()]).collect()
    }
    fn image(data: &[u8]) -> Reference {
        let mut f = Fixture(data);
        assert_eq!(f.take(8), b"RKNI\x01\0\0\0");
        let mut b = ImageBuilder::new(f.index(), f.index(), f.index());
        while !f.0.is_empty() {
            let tag = f.byte();
            match tag {
                0 | 1 => {
                    let i = f.index();
                    let pre = b.n[f.index()];
                    let text = f.text();
                    b.n[i] = if tag == 0 {
                        b.reference.input.env.str_name(pre, text)
                    } else {
                        b.reference.input.env.num_name(pre, text.parse().unwrap())
                    };
                }
                2..=5 => {
                    let i = f.index();
                    let level = match tag {
                        2 => Univ::Param(b.n[f.index()]),
                        3 => Univ::Succ(b.u[f.index()]),
                        4 => Univ::Max(b.u[f.index()], b.u[f.index()]),
                        5 => Univ::IMax(b.u[f.index()], b.u[f.index()]),
                        _ => unreachable!(),
                    };
                    b.u[i] = b.reference.input.t.level(level);
                }
                6..=16 => {
                    let i = f.index();
                    let node = match tag {
                        6 => Node::Bound(f.word()),
                        7 => Node::Sort(b.u[f.index()]),
                        8 => {
                            let name = b.n[f.index()];
                            let us: Vec<_> = (0..f.index()).map(|_| b.u[f.index()]).collect();
                            Node::Const(name, us.into())
                        }
                        9 => Node::App(b.e[f.index()], b.e[f.index()]),
                        10 => Node::Lam(b.e[f.index()], b.e[f.index()]),
                        11 => Node::Pi(b.e[f.index()], b.e[f.index()]),
                        12 => Node::Let(b.e[f.index()], b.e[f.index()], b.e[f.index()]),
                        13 => Node::Proj(b.n[f.index()], f.word(), b.e[f.index()]),
                        14 => Node::Nat(std::sync::Arc::new(f.text().parse().unwrap())),
                        15 => Node::Str(std::sync::Arc::new(f.text().into())),
                        16 => {
                            b.e[i] = b.e[f.index()];
                            continue;
                        }
                        _ => unreachable!(),
                    };
                    b.e[i] = b.reference.input.t.import_node(node);
                }
                17..=23 => {
                    let mut d = Decl {
                        name: b.n[f.index()],
                        params: crate::expr_ast::UniverseArgs::new(f.names(&b)),
                        ty: b.e[f.index()],
                        kind: Kind::Axiom,
                        unsafe_: f.flag(),
                        partial: false,
                        identity: None,
                    };
                    d.kind = match tag {
                        17 => Kind::Axiom,
                        18 => Kind::Definition {
                            value: b.e[f.index()],
                            hints: Hints::Opaque,
                        },
                        19 => Kind::Opaque,
                        20 => Kind::Quot(Box::new(f.text().into())),
                        21 => {
                            let params = f.index();
                            let indices = f.index();
                            Kind::Inductive(Box::new(crate::env::InductiveKind {
                                params,
                                indices,
                                ctors: f.names(&b),
                                recursive: f.flag(),
                                reflexive: f.flag(),
                                nested: f.index(),
                                all: f.names(&b),
                                result: crate::native::reference_result(
                                    &b.reference.input.t, d.ty, params + indices,
                                ),
                                index: 0,
                            }))
                        }
                        22 => Kind::Constructor {
                            induct: b.n[f.index()],
                            params: f.index() as u32,
                            fields: f.index() as u32,
                        },
                        23 => Kind::Recursor(Box::new(crate::env::RecursorKind {
                            params: f.index(),
                            indices: f.index(),
                            motives: f.index(),
                            minors: f.index(),
                            rules: (0..f.index())
                                .map(|_| Rule {
                                    ctor: b.n[f.index()],
                                    nfields: f.index(),
                                    rhs: b.e[f.index()],
                                })
                                .collect(),
                            k: f.flag(),
                            induct: 0,
                        })),
                        _ => unreachable!(),
                    };
                    b.insert(d);
                }
                24 => b.group(f.names(&b)),
                _ => panic!("invalid fixture opcode {tag}"),
            }
        }
        b.reference
    }
}

fn assert_decl_eq(actual: &Decl, expected: &Decl) {
    assert_eq!(actual.name, expected.name);
    assert_eq!(actual.params, expected.params);
    assert_eq!(actual.ty, expected.ty);
    assert_eq!(actual.unsafe_, expected.unsafe_);
    assert_eq!(actual.partial, expected.partial);
    assert!(actual.identity.is_none() && expected.identity.is_none());
    match (&actual.kind, &expected.kind) {
        (Kind::Axiom, Kind::Axiom) | (Kind::Opaque, Kind::Opaque) => {}
        (
            Kind::Definition {
                value: a,
                hints: ah,
            },
            Kind::Definition {
                value: b,
                hints: bh,
            },
        ) => {
            assert_eq!(a, b);
            match (ah, bh) {
                (Hints::Opaque, Hints::Opaque) | (Hints::Abbrev, Hints::Abbrev) => {}
                (Hints::Regular(a), Hints::Regular(b)) => assert_eq!(a, b),
                _ => panic!("definition hints differ: {actual:?} != {expected:?}"),
            }
        }
        (Kind::Inductive(a), Kind::Inductive(b)) => {
            assert_eq!(
                (&a.params, &a.indices, &a.ctors, &a.recursive, &a.reflexive, &a.nested, &a.all),
                (&b.params, &b.indices, &b.ctors, &b.recursive, &b.reflexive, &b.nested, &b.all)
            );
        }
        (
            Kind::Constructor {
                induct: ai,
                params: ap,
                fields: af,
            },
            Kind::Constructor {
                induct: bi,
                params: bp,
                fields: bf,
            },
        ) => {
            assert_eq!((ai, ap, af), (bi, bp, bf));
        }
        (Kind::Recursor(a), Kind::Recursor(b)) => {
            assert_eq!(
                (&a.params, &a.indices, &a.motives, &a.minors, &a.k, &a.induct),
                (&b.params, &b.indices, &b.motives, &b.minors, &b.k, &b.induct)
            );
            assert_eq!(a.rules.len(), b.rules.len());
            for (a, b) in a.rules.iter().zip(&b.rules) {
                assert_eq!((a.ctor, a.nfields, a.rhs), (b.ctor, b.nfields, b.rhs));
            }
        }
        (Kind::Quot(a), Kind::Quot(b)) => assert_eq!(a, b),
        _ => panic!("declaration kinds differ: {actual:?} != {expected:?}"),
    }
}

fn assert_reference_eq(actual: &Reference, expected: &Reference) {
    let (a, b) = (&actual.input, &expected.input);
    assert_eq!(a.env.names().len(), b.env.names().len(), "name arena length");
    for i in 0..a.env.names().len() {
        assert_eq!(a.env.names()[i], b.env.names()[i], "display name {i}");
        assert!(
            a.env.same_name(i as Name, &b.env, i as Name),
            "structural name {i}"
        );
    }
    assert_eq!(
        a.env.name_map().len(),
        b.env.name_map().len(),
        "display lookup map size"
    );
    for (key, value) in a.env.name_map().iter() {
        assert_eq!(Some(value), b.env.name_map().get(key), "display lookup {key}");
    }
    assert_eq!(
        a.env.name_intern.len(),
        b.env.name_intern.len(),
        "name interner size"
    );
    for (key, value) in a.env.name_intern.iter() {
        assert_eq!(
            Some(value),
            b.env.name_intern.get(key),
            "name interner {key:?}"
        );
    }
    assert_eq!(a.env.decls().len(), 0);
    assert_eq!(b.env.decls().len(), 0);
    assert_eq!(
        a.t.u.levels.len(),
        b.t.u.levels.len(),
        "universe arena length"
    );
    for i in 0..a.t.u.levels.len() {
        assert_eq!(a.t.u.levels[i], b.t.u.levels[i], "universe {i}");
    }
    assert_eq!(a.t.nodes.len(), b.t.nodes.len(), "expression arena length");
    for i in 0..a.t.nodes.len() {
        assert_eq!(a.t.nodes[i], b.t.nodes[i], "expression {i}");
        assert_eq!(a.t.meta[i], b.t.meta[i], "expression metadata {i}");
    }
    assert_eq!(actual.declarations.len(), expected.declarations.len());
    for (name, expected) in &expected.declarations {
        assert_decl_eq(&actual.declarations[name], expected);
    }
    assert_eq!(
        actual.group, expected.group,
        "complete constructor group map"
    );
}

#[test]
fn runtime_reference_initialization_yields_pinned_images() {
    for (source, expected) in [
        (
            REFERENCES[0],
            Fixture::image(include_bytes!("images/v4_34_1.bin")),
        ),
        (
            REFERENCES[1],
            Fixture::image(include_bytes!("images/v4_35_0.bin")),
        ),
        (
            REFERENCES[2],
            Fixture::image(include_bytes!("images/v4_29_1.bin")),
        ),
    ] {
        assert_reference_eq(&Reference::load(source), &expected);
    }
}
