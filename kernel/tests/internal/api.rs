//! The library's public handles and declarations also extend a loaded base.
use crate::{
    declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature},
    env::{Hints, Kind, NameKey},
    parse::Input,
    snapshot,
    term::{Node, Univ, universe_args},
};
use std::{
    num::NonZeroUsize,
    panic::{AssertUnwindSafe, catch_unwind},
    path::PathBuf,
};

struct Export(PathBuf);
impl Drop for Export {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(snapshot::path(&self.0));
        let _ = std::fs::remove_file(&self.0);
    }
}

#[test]
#[should_panic(expected = "used an invalid child")]
fn typed_sort_rejects_a_missing_universe_handle() {
    let mut input = Input::new(NonZeroUsize::MIN);
    input.node(Node::Sort(1));
}

#[test]
fn unused_typed_constant_rejects_a_missing_universe_handle_before_flush() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let name = input.str_name(0, "unused");
    let param = input.str_name(0, "u");
    let level = input.level(Univ::Param(param));
    let prefix = input.term_counts();
    let result = catch_unwind(AssertUnwindSafe(|| input.node(Node::Const(name, universe_args(&[level, u32::MAX])))));
    assert!(result.is_err());
    input.flush().unwrap();
    assert_eq!(input.term_counts(), prefix);
}

#[test]
fn typed_syntax_rejects_unknown_name_handles_before_interning() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let unknown = input.name_count() as u32;
    let prop = input.node(Node::Sort(0));
    let prefix = input.term_counts();
    for node in [Node::Const(unknown, universe_args(&[])), Node::Proj(unknown, 0, prop)] {
        assert!(catch_unwind(AssertUnwindSafe(|| input.node(node))).is_err());
    }
    assert!(catch_unwind(AssertUnwindSafe(|| input.level(Univ::Param(unknown)))).is_err());
    assert_eq!(input.term_counts(), prefix);
}

#[test]
fn typed_declarations_extend_a_trusted_base_with_public_api_only() {
    let export =
        Export(std::env::temp_dir().join(format!("leap-typed-api-{}.ndjson", std::process::id())));
    std::fs::write(&export.0, b"typed environment fixture").unwrap();
    let mut input = Input::new(NonZeroUsize::MIN);
    let name = input.str_name(0, "PropAlias");
    let one = input.level(Univ::Succ(0));
    let ty = input.node(Node::Sort(one));
    let value = input.node(Node::Sort(0));
    input
        .declare(Declaration::Definition {
            signature: Signature {
                name,
                params: vec![],
                ty,
            },
            value,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .unwrap();
    input.flush().unwrap();
    snapshot::write(&input, &export.0).unwrap();
    let mut loaded = snapshot::load(&export.0, NonZeroUsize::MIN).unwrap();
    let dependency = loaded.str_name(0, "PropAlias");
    assert_eq!(dependency, name);
    let copy = loaded.str_name(0, "CopyAlias");
    let value = loaded.node(Node::Const(dependency, universe_args(&[])));
    let checkpoint = loaded.checkpoint().unwrap();
    loaded
        .declare(Declaration::Definition {
            signature: Signature {
                name: copy,
                params: vec![],
                ty,
            },
            value,
            hints: Hints::Regular(1),
            safety: Safety::Safe,
        })
        .unwrap();
    loaded.commit_checkpoint(&checkpoint).unwrap();
    assert!(matches!(
        loaded.get_decl(copy).unwrap().kind,
        Kind::Definition { .. }
    ));
    assert_eq!(loaded.count(), 2);
    let prefix = loaded.term_counts();
    let checkpoint = loaded.checkpoint().unwrap();
    loaded.str_name(copy, "speculative");
    loaded.node(Node::App(value, value));
    loaded.rollback(checkpoint).unwrap();
    assert_eq!(loaded.term_counts(), prefix);
    assert_eq!(loaded.str_name(0, "CopyAlias"), copy);
    assert_eq!(loaded.node(Node::Const(dependency, universe_args(&[]))), value);
    assert!(loaded.get_decl(copy).is_ok());
}

#[test]
fn unsafe_inductive_signatures_survive_snapshots_and_reject_safe_uses() {
    let export =
        Export(std::env::temp_dir().join(format!("leap-unsafe-api-{}.ndjson", std::process::id())));
    std::fs::write(&export.0, include_bytes!("../api/unsafe.ndjson")).unwrap();
    snapshot::create(&export.0).unwrap();
    let mut loaded = snapshot::load(&export.0, NonZeroUsize::MIN).unwrap();
    assert_eq!(loaded.count(), 1);
    for name in ["UnsafeBox", "UnsafeBox.mk", "UnsafeBox.rec"] {
        let n = name.split('.').fold(0, |p, part| loaded.str_name(p, part));
        let d = loaded.get_decl(n).unwrap();
        assert!(d.unsafe_);
        assert!(matches!(d.kind, Kind::Axiom));
    }
    let n = loaded.str_name(0, "UnsafeBox");
    let c = loaded.str_name(n, "mk");
    loaded
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature {
                    name: n,
                    params: vec![],
                    ty: loaded.get_decl(n).unwrap().ty,
                },
                indices: 0,
                unsafe_: true,
                constructors: vec![Constructor {
                    signature: Signature {
                        name: c,
                        params: vec![],
                        ty: loaded.get_decl(c).unwrap().ty,
                    },
                    fields: 0,
                    unsafe_: true,
                }],
            }],
        }))
        .unwrap();
    assert_eq!(loaded.count(), 1);
    let name = loaded.str_name(0, "SafeUse");
    let ty = loaded.node(Node::Const(n, universe_args(&[])));
    let value = loaded.node(Node::Const(c, universe_args(&[])));
    loaded.declare(Declaration::Definition {
        signature: Signature { name, params: vec![], ty },
        value,
        hints: Hints::Abbrev,
        safety: Safety::Safe,
    }).unwrap();
    let error = loaded.flush().unwrap_err();
    assert!(error.to_string().contains("unsafe declaration"));
}

#[test]
fn unsafe_and_partial_entries_keep_their_flags_and_identity_in_snapshots() {
    let export = Export(std::env::temp_dir().join(format!(
        "leap-uninterpreted-api-{}.ndjson",
        std::process::id()
    )));
    std::fs::write(&export.0, b"uninterpreted entries fixture").unwrap();
    let mut input = Input::new(NonZeroUsize::MIN);
    let prop = input.node(Node::Sort(0));
    let one = input.level(Univ::Succ(0));
    let value = input.node(Node::Sort(one));
    let mut declarations = Vec::new();
    for (variant, text) in ["UnsafeAxiom", "UnsafeOpaque", "UnsafeDef", "PartialDef"]
        .iter()
        .enumerate()
    {
        let name = input.str_name(0, text);
        let signature = Signature {
            name,
            params: vec![],
            ty: prop,
        };
        let declaration = match variant {
            0 => Declaration::Axiom {
                signature,
                unsafe_: true,
            },
            1 => Declaration::Opaque {
                signature,
                value,
                unsafe_: true,
            },
            _ => Declaration::Definition {
                signature,
                value,
                hints: Hints::Abbrev,
                safety: if variant == 2 {
                    Safety::Unsafe
                } else {
                    Safety::Partial
                },
            },
        };
        input.declare(declaration.clone()).unwrap();
        declarations.push((name, declaration));
    }
    input.flush().unwrap();
    snapshot::write(&input, &export.0).unwrap();
    let mut loaded = snapshot::load(&export.0, NonZeroUsize::MIN).unwrap();
    for (variant, (name, declaration)) in declarations.into_iter().enumerate() {
        let d = loaded.get_decl(name).unwrap();
        assert_eq!((d.unsafe_, d.partial), (variant != 3, variant == 3));
        loaded.declare(declaration).unwrap();
        assert_eq!(loaded.count(), 4, "erased opaque identity survives loading");
        let checkpoint = loaded.checkpoint().unwrap();
        let value = loaded.node(Node::Const(name, universe_args(&[])));
        let copy = loaded.str_name(name, "safeCopy");
        loaded
            .declare(Declaration::Definition {
                signature: Signature {
                    name: copy,
                    params: vec![],
                    ty: prop,
                },
                value,
                hints: Hints::Abbrev,
                safety: Safety::Safe,
            })
            .unwrap();
        assert!(
            loaded
                .flush()
                .unwrap_err()
                .to_string()
                .contains(if variant == 3 { "partial declaration" } else { "unsafe declaration" })
        );
        loaded.rollback(checkpoint).unwrap();
    }
}

#[test]
fn generated_recursors_are_readable_through_public_handles() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let unit = input.str_name(0, "Unit'");
    let mk = input.str_name(unit, "mk");
    let one = input.level(Univ::Succ(0));
    let ty = input.node(Node::Sort(one));
    let mk_ty = input.node(Node::Const(unit, universe_args(&[])));
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature {
                    name: unit,
                    params: vec![],
                    ty,
                },
                indices: 0,
                unsafe_: false,
                constructors: vec![Constructor {
                    signature: Signature {
                        name: mk,
                        params: vec![],
                        ty: mk_ty,
                    },
                    fields: 0,
                    unsafe_: false,
                }],
            }],
        }))
        .unwrap();
    input.flush().unwrap();
    assert!(matches!(input.get_decl(unit).unwrap().kind,
        Kind::Inductive { recursive: false, reflexive: false, nested: 0, .. }));
    let rec = input.str_name(unit, "rec");
    assert!(matches!(input.name_key(rec), NameKey::Str(p, s) if *p == unit && &**s == "rec"));
    let d = input.get_decl(rec).unwrap();
    assert_eq!(d.params.len(), 1);
    let Kind::Recursor {
        params,
        indices,
        motives,
        minors,
        rules,
        k,
        induct,
    } = &d.kind
    else {
        panic!("not a recursor");
    };
    assert_eq!(
        (*params, *indices, *motives, *minors, *induct),
        (0, 0, 1, 1, unit)
    );
    assert!(!k);
    assert_eq!(rules.len(), 1);
    assert_eq!((rules[0].ctor, rules[0].nfields), (mk, 0));
    assert!(matches!(
        *input.get_node(rules[0].rhs),
        Node::Lam(..)
    ));
    assert!(matches!(*input.get_node(d.ty), Node::Pi(..)));
}

#[test]
fn computed_reflexive_metadata_survives_a_snapshot_and_redeclaration() {
    let export = Export(std::env::temp_dir().join(format!(
        "leap-computed-metadata-{}.ndjson", std::process::id()
    )));
    std::fs::write(&export.0, b"computed metadata fixture").unwrap();
    let mut input = Input::new(NonZeroUsize::MIN);
    let n = input.str_name(0, "Branch");
    let mk = input.str_name(n, "mk");
    let one = input.level(Univ::Succ(0));
    let ty = input.node(Node::Sort(one));
    let prop = input.node(Node::Sort(0));
    let self_ty = input.node(Node::Const(n, universe_args(&[])));
    let field = input.node(Node::Pi(prop, self_ty));
    let ctor_ty = input.node(Node::Pi(field, self_ty));
    let block = InductiveBlock {
        params: 0,
        types: vec![Inductive {
            signature: Signature { name: n, params: vec![], ty },
            indices: 0,
            constructors: vec![Constructor {
                signature: Signature { name: mk, params: vec![], ty: ctor_ty },
                fields: 1,
                unsafe_: false,
            }],
            unsafe_: false,
        }],
    };
    input.declare(Declaration::Inductive(block.clone())).unwrap();
    input.flush().unwrap();
    assert!(matches!(input.get_decl(n).unwrap().kind,
        Kind::Inductive { recursive: true, reflexive: true, nested: 0, .. }));
    snapshot::write(&input, &export.0).unwrap();
    let mut loaded = snapshot::load(&export.0, NonZeroUsize::MIN).unwrap();
    assert!(matches!(loaded.get_decl(n).unwrap().kind,
        Kind::Inductive { recursive: true, reflexive: true, nested: 0, .. }));
    loaded.declare(Declaration::Inductive(block)).unwrap();
    assert_eq!(loaded.count(), 1);
}

#[test]
fn an_occupied_elimination_universe_is_named_like_lean() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let unit = input.str_name(0, "PUnit'");
    let mk = input.str_name(unit, "mk");
    let u = input.str_name(0, "u");
    let level = input.level(Univ::Param(u));
    let ty = input.node(Node::Sort(level));
    let mk_ty = input.node(Node::Const(unit, universe_args(&[level])));
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature {
                    name: unit,
                    params: vec![u],
                    ty,
                },
                indices: 0,
                unsafe_: false,
                constructors: vec![Constructor {
                    signature: Signature {
                        name: mk,
                        params: vec![u],
                        ty: mk_ty,
                    },
                    fields: 0,
                    unsafe_: false,
                }],
            }],
        }))
        .unwrap();
    input.flush().unwrap();
    let rec = input.str_name(unit, "rec");
    let params = &input.get_decl(rec).unwrap().params;
    let names: Vec<&str> = params.iter().map(|&p| input.name_text(p)).collect();
    assert_eq!(names, ["u_1", "u"]);
}

#[test]
fn bases_are_keyed_by_kernel_build_and_old_ones_pruned() {
    let dir = std::env::temp_dir().join(format!("leap-base-prune-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let export = dir.join("deps.ndjson");
    std::fs::write(&export, b"typed environment fixture").unwrap();
    let current = snapshot::path(&export);
    assert!(current.to_string_lossy().contains(".kernelbase-"));
    let stale = |abi: &str, age: u64| {
        let path = dir.join(format!("deps.ndjson.kernelbase-{abi}"));
        let file = std::fs::File::create(&path).unwrap();
        let when = std::time::SystemTime::now() - std::time::Duration::from_secs(age);
        file.set_modified(when).unwrap();
        path
    };
    let oldest = stale("0000000000000001", 300);
    let older = stale("0000000000000002", 200);
    let newest = stale("0000000000000003", 100);
    let input = Input::new(NonZeroUsize::MIN);
    snapshot::write(&input, &export).unwrap();
    assert!(current.exists());
    assert!(newest.exists());
    assert!(!older.exists());
    assert!(!oldest.exists());
    std::fs::remove_dir_all(&dir).unwrap();
}
