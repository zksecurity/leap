use super::*;
use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Signature};
use std::num::NonZeroUsize;

/// Propositions `P` and `Q` with proofs `hp` and `hq`, outside any module.
struct Base {
    input: Input,
    p: Expr,
    q: Expr,
    hp: Expr,
    hq: Expr,
}

fn axiom(input: &mut Input, name: &str, ty: Expr) -> Expr {
    let name = input.env.name(name);
    input.declare(Declaration::Axiom { signature: Signature { name, params: vec![], ty }, unsafe_: false }).unwrap();
    input.t.constant(name, &[])
}

fn base() -> Base {
    let mut input = Input::new(NonZeroUsize::MIN);
    let prop = input.t.node(Node::Sort(0));
    let p = axiom(&mut input, "P", prop);
    let q = axiom(&mut input, "Q", prop);
    let hp = axiom(&mut input, "hp", p);
    let hq = axiom(&mut input, "hq", q);
    input.flush().unwrap();
    Base { input, p, q, hp, hq }
}

fn theorem(input: &mut Input, name: Name, ty: Expr, value: Expr) -> Result<()> {
    input.declare(Declaration::Theorem { signature: Signature { name, params: vec![], ty }, value })?;
    input.flush()
}

/// Build module `module` importing `imports`, committed when `body` succeeds and rolled back otherwise.
fn module(input: &mut Input, module: u32, imports: &[u32], body: impl FnOnce(&mut Input) -> Result<()>) -> Result<()> {
    let name = input.native_module_name(module).map(str::to_owned).unwrap_or_else(|| format!("Module{module:010}"));
    let cp = input.checkpoint().unwrap();
    let result = input.enter_module(module, &name, imports).and_then(|()| body(input));
    match result {
        Ok(()) => input.commit_checkpoint(&cp),
        Err(e) => {
            input.rollback(cp).unwrap();
            Err(e)
        }
    }
}

/// The name module `module` (importing `imports`) resolves display name `n` to.
fn resolved(input: &mut Input, m: u32, imports: &[u32], n: Name) -> Name {
    let mut seen = 0;
    module(input, m, imports, |input| {
        seen = input.visible_constant(n);
        Ok(())
    })
    .unwrap();
    seen
}

/// `Mathlib.Tactic.Attr.Core` (module 0) and `Mathlib.Tactic.Push` (module 1), neither importing the other,
/// both declare `forall_const._simp_2`, here of different statements.
fn two_simp_lemmas(b: &mut Base) -> (Name, Name) {
    let n = b.input.env.name("forall_const._simp_2");
    let (p, q, hp, hq) = (b.p, b.q, b.hp, b.hq);
    module(&mut b.input, 0, &[], |input| {
        let name = input.declaration_name(n);
        assert_eq!(name, n);
        theorem(input, name, p, hp)
    })
    .unwrap();
    let mut copy = 0;
    module(&mut b.input, 1, &[], |input| {
        assert!(!input.declared(n));
        copy = input.declaration_name(n);
        assert_ne!(copy, n);
        assert_eq!(input.visible_constant(n), copy);
        theorem(input, copy, q, hq)
    })
    .unwrap();
    (n, copy)
}

#[test]
fn modules_outside_each_others_closure_declare_the_same_name() {
    let mut b = base();
    let (n, copy) = two_simp_lemmas(&mut b);
    assert_eq!(b.input.env.names()[copy as usize].as_ref(), "forall_const._simp_2._leap_copy.#1");
    assert_eq!(b.input.display_name(copy), n);
    assert_eq!(b.input.views.declaration_rows.len(), 0);
    for (slot, name) in [(1, n), (2, copy)] {
        assert_eq!(b.input.declaration_identity(name), Some(DeclarationIdentity {
            module: ModuleIdentity::Local(slot),
            row: name,
        }));
    }
    // Without a view the name is its first declaration.
    assert_eq!(b.input.visible_constant(n), n);
}

#[test]
fn lookups_resolve_per_view() {
    let mut b = base();
    let (n, copy) = two_simp_lemmas(&mut b);
    assert_eq!(resolved(&mut b.input, 2, &[0], n), n);
    assert_eq!(resolved(&mut b.input, 3, &[1], n), copy);
    assert_eq!(resolved(&mut b.input, 4, &[3], n), copy);
    // A use of the lemma checks against the copy its module sees.
    let (p, q) = (b.p, b.q);
    for (m, import, ty, accepted) in [(5, 0, p, true), (6, 1, q, true), (7, 0, q, false), (8, 1, p, false)] {
        let user = b.input.env.name(&format!("user{m}"));
        let result = module(&mut b.input, m, &[import], |input| {
            let lemma = input.visible_constant(n);
            let value = input.t.constant(lemma, &[]);
            theorem(input, user, ty, value)
        });
        assert_eq!(result.is_ok(), accepted, "module {m}: {result:?}");
    }
}

#[test]
fn two_visible_copies_are_an_import_clash() {
    let mut b = base();
    let (n, copy) = two_simp_lemmas(&mut b);
    let checkpoint = b.input.checkpoint().unwrap();
    let error = b.input.enter_module(2, "Combined", &[0, 1]).unwrap_err().to_string();
    assert!(error.contains("environment already contains 'forall_const._simp_2'"), "{error}");
    assert!(!b.input.in_module());
    assert_eq!(b.input.visible_constant(n), n);
    b.input.enter_module(2, "Combined", &[1]).unwrap();
    assert_eq!(b.input.visible_constant(n), copy);
    b.input.commit_checkpoint(&checkpoint).unwrap();
    // A module that sees a copy cannot declare another.
    let (q, hq) = (b.q, b.hq);
    let error = module(&mut b.input, 3, &[0], |input| {
        let name = input.declaration_name(n);
        theorem(input, name, q, hq)
    })
    .unwrap_err()
    .to_string();
    assert!(error.contains("duplicate declaration"), "{error}");
}

#[test]
fn subsumed_copies_are_one_declaration() {
    let mut b = base();
    let n = b.input.env.name("realized");
    let (p, hp) = (b.p, b.hp);
    let mut copy = 0;
    module(&mut b.input, 0, &[], |input| theorem(input, n, p, hp)).unwrap();
    module(&mut b.input, 1, &[], |input| {
        copy = input.declaration_name(n);
        theorem(input, copy, p, hp)
    })
    .unwrap();
    // Theorems of the same statement subsume each other: the later stands for both, as stock's import keeps it.
    assert_eq!(resolved(&mut b.input, 2, &[0, 1], n), copy);
}

#[test]
fn equivalent_copies_follow_the_canonical_import_order() {
    for order in [[1, 2], [2, 1]] {
        let mut b = base();
        let claim = b.input.env.name("realized");
        module(&mut b.input, 9, &[], |_| Ok(())).unwrap();
        let mut expected = 0;
        for owner in order {
            let parents: &[u32] = if owner == 1 { &[9] } else { &[] };
            module(&mut b.input, owner, parents, |input| {
                let name = input.declaration_name(claim);
                if owner == 1 { expected = name; }
                theorem(input, name, b.p, b.hp)
            }).unwrap();
        }
        // Module 2 is ready first. Module 1 is ready after its parent 9.
        assert_eq!(resolved(&mut b.input, 10, &[1, 2], claim), expected);
    }
}

#[test]
fn a_rolled_back_module_is_forgotten() {
    let mut b = base();
    let n = b.input.env.name("forall_const._simp_2");
    let (p, q, hp, hq) = (b.p, b.q, b.hp, b.hq);
    module(&mut b.input, 0, &[], |input| theorem(input, n, p, hp)).unwrap();
    let error = module(&mut b.input, 1, &[], |input| {
        let copy = input.declaration_name(n);
        theorem(input, copy, q, hq)?;
        Err("the module fails".into())
    })
    .unwrap_err();
    assert!(error.to_string().contains("the module fails"));
    let error = module(&mut b.input, 2, &[1], |_| Ok(())).unwrap_err().to_string();
    assert!(error.contains("not entered"), "{error}");
    assert!(!b.input.repeated(n));
    // Its stand-in enters afresh and declares the copy again.
    let mut copy = 0;
    module(&mut b.input, 1, &[], |input| {
        copy = input.declaration_name(n);
        theorem(input, copy, q, hq)
    })
    .unwrap();
    assert_eq!(resolved(&mut b.input, 2, &[1], n), copy);
}

#[test]
fn rollback_forgets_base_module_classification() {
    let mut b = base();
    let p = b.input.env.name("P");
    let checkpoint = b.input.checkpoint().unwrap();
    b.input.base_modules(&[("Stock".into(), vec![])]).unwrap();
    b.input.base_owner(p, 0).unwrap();
    b.input.rollback(checkpoint).unwrap();

    assert_eq!(b.input.views.base, 0);
    assert!(!b.input.views.owner.contains_key(&p));
    module(&mut b.input, 0, &[], |_| Ok(())).unwrap();
    let error = b.input.base_owner(p, 0).unwrap_err();
    assert!(error.to_string().contains("is not a base module"));
}

#[test]
fn failed_base_modules_leaves_the_registry_empty() {
    let mut b = base();
    let checkpoint = b.input.checkpoint().unwrap();
    let error = b.input
        .base_modules(&[("Base0".into(), vec![]), ("Base1".into(), vec![2])])
        .unwrap_err();
    assert!(error.to_string().contains("module 1 imports module 2"));

    b.input.base_modules(&[("Base0".into(), vec![]), ("Base1".into(), vec![0])]).unwrap();
    b.input.rollback(checkpoint).unwrap();
    b.input.base_modules(&[("Base0".into(), vec![])]).unwrap();
}

/// `T : Prop` with constructors `T.mk` and `T.mk'`, the second only when `two`.
fn inductive(input: &mut Input, two: bool) -> Result<()> {
    let t = input.env.name("T");
    let mk = input.env.str_name(t, "mk");
    let mk2 = input.env.str_name(t, "mk'");
    let t = input.declaration_name(t);
    let mut ctors = vec![input.declaration_name(mk)];
    if two {
        ctors.push(input.declaration_name(mk2));
    }
    let ty = input.t.node(Node::Sort(0));
    let former = input.t.constant(t, &[]);
    let constructors = ctors
        .into_iter()
        .map(|name| Constructor { signature: Signature { name, params: vec![], ty: former }, fields: 0, unsafe_: false })
        .collect();
    input.declare(Declaration::Inductive(InductiveBlock {
        params: 0,
        types: vec![Inductive { signature: Signature { name: t, params: vec![], ty }, indices: 0, constructors, unsafe_: false }],
    }))?;
    input.flush()
}

#[test]
fn generated_names_of_a_copied_type_resolve_per_view() {
    let mut input = Input::new(NonZeroUsize::MIN);
    module(&mut input, 0, &[], |input| inductive(input, false)).unwrap();
    module(&mut input, 1, &[], |input| inductive(input, true)).unwrap();
    let rec = input.env.name("T.rec");
    let mk = input.env.name("T.mk");
    assert_eq!(resolved(&mut input, 2, &[0], rec), rec);
    let copied = resolved(&mut input, 3, &[1], rec);
    assert_eq!(input.env.names()[copied as usize].as_ref(), "T._leap_copy.#1.rec");
    assert_eq!(input.display_name(copied), rec);
    let Kind::Recursor(rec_info) = &input.env.get(copied).unwrap().kind else { panic!("a recursor") };
    assert_eq!((rec_info.minors, rec_info.rules.len()), (2, 2));
    let copied_mk = resolved(&mut input, 4, &[1], mk);
    assert_eq!(input.env.names()[copied_mk as usize].as_ref(), "T._leap_copy.#1.mk");
    assert_eq!(input.display_name(copied_mk), mk);
    assert_eq!(resolved(&mut input, 5, &[0], mk), mk);
}

#[test]
fn subsumption_compares_statements_by_structure() {
    let mut b = base();
    let n = b.input.env.name("not_or._simp_2");
    let p = b.p;
    let implication = b.input.t.node(Node::Pi(p, p));
    let identity = b.input.t.node(Node::Bound(0));
    let proof = b.input.t.node(Node::Lam(p, identity));
    // An imported statement is stored apart from the equal one built here, as a base declaration's is.
    let imported = b.input.t.import_compound(Node::Pi(p, p));
    assert_ne!(imported, implication);
    module(&mut b.input, 0, &[], |input| theorem(input, n, implication, proof)).unwrap();
    let mut copy = 0;
    module(&mut b.input, 1, &[], |input| {
        copy = input.declaration_name(n);
        theorem(input, copy, imported, proof)
    })
    .unwrap();
    assert_eq!(resolved(&mut b.input, 2, &[0, 1], n), copy);
}

#[test]
fn base_declarations_belong_to_the_base_module_given() {
    let mut b = base();
    let n = b.input.env.name("hp");
    b.input.base_modules(&[("Base0".into(), vec![]), ("Base1".into(), vec![])]).unwrap();
    b.input.base_owner(n, 1).unwrap();
    let (q, hq) = (b.q, b.hq);
    let mut copy = 0;
    module(&mut b.input, 2, &[0], |input| {
        copy = input.declaration_name(n);
        assert_ne!(copy, n);
        theorem(input, copy, q, hq)
    })
    .unwrap();
    assert_eq!(resolved(&mut b.input, 3, &[1], n), n);
    assert_eq!(resolved(&mut b.input, 4, &[2], n), copy);
    // An axiom and a theorem of different statements clash.
    assert!(module(&mut b.input, 5, &[1, 2], |_| Ok(())).is_err());
}

#[test]
fn giving_a_base_owner_again_does_nothing() {
    let mut b = base();
    let n = b.input.env.name("hp");
    b.input.base_modules(&[("Base0".into(), vec![]), ("Base1".into(), vec![])]).unwrap();
    b.input.base_owner(n, 1).unwrap();
    b.input.base_owner(n, 1).unwrap();
    assert!(b.input.base_owner(n, 0).is_err());
    assert_eq!(resolved(&mut b.input, 2, &[1], n), n);
}

#[test]
fn an_identical_redeclaration_keeps_a_base_declaration_unowned() {
    let mut b = base();
    let n = b.input.env.name("hp");
    let p = b.p;
    module(&mut b.input, 0, &[], |input| {
        assert_eq!(input.declaration_name(n), n);
        input.declare(Declaration::Axiom { signature: Signature { name: n, params: vec![], ty: p }, unsafe_: false })?;
        input.flush()
    })
    .unwrap();
    // Another module, not importing the first, still sees the base declaration.
    module(&mut b.input, 1, &[], |input| {
        assert!(input.declared(n));
        Ok(())
    })
    .unwrap();
}

#[test]
fn declaration_dependencies_are_checked_in_each_import_closure() {
    let mut b = base();
    let mut proof = 0;
    module(&mut b.input, 0, &[], |input| {
        proof = axiom(input, "module_proof", b.p);
        Ok(())
    }).unwrap();
    module(&mut b.input, 1, &[0], |_| Ok(())).unwrap();
    module(&mut b.input, 2, &[1], |input| {
        let name = input.env.name("uses_transitive_import");
        theorem(input, name, b.p, proof)
    }).unwrap();

    let error = module(&mut b.input, 3, &[], |input| {
        let name = input.env.name("uses_invisible_proof");
        theorem(input, name, b.p, proof)
    }).unwrap_err();
    assert!(error.to_string().contains("unknown constant module_proof"), "{error}");
}

#[test]
fn unchecked_definition_bodies_cannot_use_an_unimported_constant() {
    use crate::declaration::Safety;

    let mut b = base();
    let mut proof = 0;
    module(&mut b.input, 0, &[], |input| {
        proof = axiom(input, "module_proof", b.p);
        Ok(())
    }).unwrap();
    let error = module(&mut b.input, 1, &[], |input| {
        let name = input.env.name("unsafe_definition");
        input.declare(Declaration::Definition {
            signature: Signature { name, params: vec![], ty: b.p },
            value: proof,
            hints: crate::env::Hints::Opaque,
            safety: Safety::Unsafe,
        })
    }).unwrap_err();
    assert!(error.to_string().contains("unknown constant module_proof"), "{error}");
}

#[test]
fn an_identical_redeclaration_requires_a_visible_original() {
    let mut b = base();
    let name = b.input.env.name("module_axiom");
    let declaration = || Declaration::Axiom {
        signature: Signature { name, params: vec![], ty: b.p },
        unsafe_: false,
    };
    module(&mut b.input, 0, &[], |input| input.declare(declaration())).unwrap();
    module(&mut b.input, 1, &[0], |input| input.declare(declaration())).unwrap();

    let error = module(&mut b.input, 2, &[], |input| input.declare(declaration())).unwrap_err();
    assert!(error.to_string().contains("unknown constant module_axiom"), "{error}");
}

#[test]
fn native_declaration_identities_survive_relocation_and_rollback() {
    fn named_module(b: &mut Base, id: u32) -> (Name, Name) {
        b.input.name_native_module(id, "Proofs").unwrap();
        let display = b.input.env.name("claim");
        let mut names = (0, 0);
        module(&mut b.input, id, &[], |input| {
            let name = input.declaration_name(display);
            theorem(input, name, b.p, b.hp)?;
            names.0 = name;

            let nested = input.checkpoint()?;
            axiom(input, "discarded", b.p);
            input.rollback(nested)?;
            axiom(input, "retained", b.p);
            names.1 = input.env.name("retained");
            Ok(())
        }).unwrap();
        names
    }

    let mut first = base();
    let a = named_module(&mut first, 7);
    let mut second = base();
    module(&mut second.input, 14, &[], |input| {
        axiom(input, "claim", second.p);
        Ok(())
    }).unwrap();
    let b = named_module(&mut second, 22);
    assert_ne!(a.0, b.0);
    for (row, lhs, rhs) in [(0, a.0, b.0), (1, a.1, b.1)] {
        let expected = Some(DeclarationIdentity { module: ModuleIdentity::Native("Proofs"), row });
        assert_eq!(first.input.declaration_identity(lhs), expected);
        assert_eq!(second.input.declaration_identity(rhs), expected);
    }
}

#[test]
fn only_declaration_name_makes_copy_names() {
    let mut b = base();
    let copy = b.input.env.name("x._leap_copy");
    let copy = b.input.env.num_name(copy, 1u8.into());
    let (p, hp) = (b.p, b.hp);
    let error = theorem(&mut b.input, copy, p, hp).unwrap_err().to_string();
    assert!(error.contains("reserved component '_leap_copy'"), "{error}");
    let mut b = base();
    let copy = b.input.env.name("x._leap_copy");
    let copy = b.input.env.num_name(copy, 1u8.into());
    let (p, hp) = (b.p, b.hp);
    let error = module(&mut b.input, 0, &[], |input| theorem(input, copy, p, hp)).unwrap_err().to_string();
    assert!(error.contains("reserved component '_leap_copy'"), "{error}");
    let ndjson = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"x"}}
{"in":2,"str":{"pre":1,"str":"_leap_copy"}}
{"in":3,"num":{"pre":2,"i":1}}
{"ie":0,"sort":0}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":0}}
"#;
    let error = Input::new(NonZeroUsize::MIN).read(ndjson.as_bytes(), None).unwrap_err().to_string();
    assert!(error.contains("reserved component '_leap_copy'"), "{error}");
    let ndjson = ndjson.replace(r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":0}}"#,
        r#"{"inductive":{"types":[{"name":3,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[3],"ctors":[],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}],"ctors":[],"recs":[]}}"#);
    let error = Input::new(NonZeroUsize::MIN).read(ndjson.as_bytes(), None).unwrap_err().to_string();
    assert!(error.contains("reserved component '_leap_copy'"), "{error}");
}

#[test]
fn a_module_redeclares_an_imported_copy() {
    let mut b = base();
    let (n, copy) = two_simp_lemmas(&mut b);
    let (p, q, hp, hq) = (b.p, b.q, b.hp, b.hq);
    module(&mut b.input, 2, &[1], |input| {
        let name = input.declaration_name(n);
        assert_eq!(name, copy);
        theorem(input, name, q, hq)
    })
    .unwrap();
    let error = module(&mut b.input, 3, &[1], |input| {
        let name = input.declaration_name(n);
        theorem(input, name, p, hp)
    })
    .unwrap_err()
    .to_string();
    assert!(!error.contains("reserved component"), "{error}");
}

#[test]
fn without_a_view_a_repeated_name_stays_a_duplicate() {
    let mut b = base();
    let n = b.input.env.name("hp");
    assert_eq!(b.input.declaration_name(n), n);
    let (p, hp) = (b.p, b.hp);
    let error = theorem(&mut b.input, n, p, hp).unwrap_err().to_string();
    assert!(error.contains("duplicate declaration"), "{error}");
}

/// `Bool : Type` with constructors `Bool.false` and `Bool.true`, named as the module's view names them.
fn bool_type(input: &mut Input) -> Result<()> {
    let b = input.env.name("Bool");
    let names = ["false", "true"].map(|c| input.env.str_name(b, c));
    let b = input.declaration_name(b);
    let ctors = names.map(|n| input.declaration_name(n));
    let one = input.t.succ(0);
    let ty = input.t.node(Node::Sort(one));
    let former = input.t.constant(b, &[]);
    let constructors = ctors.into_iter()
        .map(|name| Constructor { signature: Signature { name, params: vec![], ty: former }, fields: 0, unsafe_: false })
        .collect();
    input.declare(Declaration::Inductive(InductiveBlock {
        params: 0,
        types: vec![Inductive { signature: Signature { name: b, params: vec![], ty }, indices: 0, constructors, unsafe_: false }],
    }))?;
    input.flush()
}

/// `n` with the copy components of module views dropped.
fn uncopied(env: &mut crate::env::Environment, n: Name) -> Name {
    match env.name_key(n).clone() {
        NameKey::Root => n,
        NameKey::Num(p, i) => match env.name_key(p).clone() {
            NameKey::Str(q, s) if s.as_ref() == COPY => uncopied(env, q),
            _ => { let p = uncopied(env, p); env.num_name(p, i) }
        },
        NameKey::Str(p, s) => { let p = uncopied(env, p); env.str_name(p, &s) }
    }
}

/// Module 0 declares `Bool`; module 1, not importing it, declares the natural number package with its own `Bool`,
/// which its view installs under the copy name `Bool._leap_copy.#1`. Module 1's `Nat.beq 0 1` is its own
/// `Bool.false`: a type that reduces by its recursor on it is `Nat`.
#[test]
fn a_copied_native_package_reduces_to_its_own_constructors() {
    use crate::declaration::Safety;
    let mut input = Input::new(NonZeroUsize::MIN);
    module(&mut input, 0, &[], bool_type).unwrap();
    let reference = include_str!("../nat_reference/v4.35.0.ndjson");
    let renamed = reference.replace(r#"{"in":493,"str":{"pre":0,"str":"Bool"}}"#, concat!(
        r#"{"in":900001,"str":{"pre":0,"str":"Bool"}}"#, "\n",
        r#"{"in":900002,"str":{"pre":900001,"str":"_leap_copy"}}"#, "\n",
        r#"{"in":493,"num":{"i":1,"pre":900002}}"#));
    assert_ne!(renamed, reference);
    let (names, rest): (Vec<&str>, Vec<&str>) = renamed.lines().skip(1).partition(|l| l.starts_with(r#"{"in":"#));
    let header = renamed.lines().next().unwrap();
    let [names, rest] = [names, rest].map(|ls| std::iter::once(header).chain(ls).map(|l| format!("{l}\n")).collect::<String>());
    let result = module(&mut input, 1, &[], |input| {
        // The names the view mints for the package's `Bool` declarations, as `declaration_name` mints them.
        input.read(names.as_bytes(), None)?;
        let all = input.env.name_keys().len() as Name;
        for n in 0..all {
            if has_copy_component(&input.env, n) {
                let original = uncopied(&mut input.env, n);
                input.views.minted.insert(n, original);
            }
        }
        input.read(rest.as_bytes(), None)?;
        let b = input.env.name("Bool");
        let marker = input.env.str_name(b, COPY);
        let own = input.env.num_name(marker, 1u8.into());
        let rec = input.env.str_name(own, "rec");
        let (nat, beq) = (input.env.name_map()["Nat"], input.env.name_map()["Nat.beq"]);
        let one = input.t.succ(0);
        let two = input.t.succ(one);
        let own_ty = input.t.constant(own, &[]);
        let type_ = input.t.node(Node::Sort(one));
        let motive = input.t.node(Node::Lam(own_ty, type_));
        let nat_ty = input.t.constant(nat, &[]);
        let [zero, one_] = [0u32, 1].map(|k| input.t.node(Node::Nat(std::sync::Arc::new(k.into()))));
        let beq = input.t.constant(beq, &[]);
        let test = input.t.apps(beq, &[zero, one_]);
        let rec = input.t.constant(rec, &[two]);
        let ty = input.t.apps(rec, &[motive, nat_ty, own_ty, test]);
        let x = input.env.name("x");
        input.declare(Declaration::Definition {
            signature: Signature { name: x, params: vec![], ty }, value: zero,
            hints: crate::env::Hints::Regular(1), safety: Safety::Safe,
        })?;
        input.flush()
    });
    assert!(result.is_ok(), "{result:?}");
    // The package's `Nat.beq` is not native: its results would be module 0's constructors.
    let beq = input.env.name_map()["Nat.beq"];
    assert!(!crate::native::authorized(&input.t, &input.env, &crate::synthetic::Context::LIVE, beq));
}


/// After a failed check, the module registry and the checking stores change only through a rollback.
#[test]
fn a_failed_transaction_refuses_module_registration_and_memory_release() {
    let mut b = base();
    let n = b.input.env.name("refused");
    let (p, hq) = (b.p, b.hq);
    assert!(theorem(&mut b.input, n, p, hq).is_err());
    let hp = b.input.env.name("hp");
    for result in [
        b.input.name_native_module(7, "Native"),
        b.input.base_modules(&[("Base0".into(), vec![])]),
        b.input.base_owner(hp, 0),
        b.input.release_checking_memory(),
    ] {
        let error = result.unwrap_err().to_string();
        assert!(error.contains("rollback required"), "{error}");
    }
}

#[test]
fn a_hidden_blocks_omitted_recursor_name_gets_a_copy() {
    let mut input = Input::new(NonZeroUsize::MIN);
    module(&mut input, 0, &[], |input| inductive(input, false)).unwrap();
    // The export lane leaves an omitted recursor's row out of the installed package.
    let rec = input.env.name("T.rec");
    input.env.decls_mut().remove(&rec);
    let ty = input.t.node(Node::Sort(0));
    let declare = |input: &mut Input| {
        let name = input.declaration_name(rec);
        input.declare(Declaration::Axiom { signature: Signature { name, params: vec![], ty }, unsafe_: false })?;
        input.flush()
    };
    let error = module(&mut input, 1, &[0], declare).unwrap_err().to_string();
    assert!(error.contains("duplicate declaration T.rec"), "{error}");
    module(&mut input, 2, &[], declare).unwrap();
    let copy = resolved(&mut input, 3, &[2], rec);
    assert_eq!(input.env.names()[copy as usize].as_ref(), "T.rec._leap_copy.#1");
}

/// Two modules outside each other's imports each declare `And`, which recognition resolves by spelling, the second
/// under a copy. A job queued in a module importing the first resolves `And` to it; in one importing the second
/// there is no builtin `And`, a copy being none. The two jobs are of different context generations, and a store
/// that checked a job of either view serves a job of the other only fresh, in both directions.
#[test]
fn a_store_does_not_carry_one_views_recognitions_into_another() {
    let mut b = base();
    let and = b.input.env.name("And");
    let prop = b.input.t.node(Node::Sort(0));
    module(&mut b.input, 0, &[], |input| {
        let name = input.declaration_name(and);
        input.declare(Declaration::Axiom { signature: Signature { name, params: vec![], ty: prop }, unsafe_: false })?;
        input.flush()
    })
    .unwrap();
    let mut copy = 0;
    module(&mut b.input, 1, &[], |input| {
        copy = input.declaration_name(and);
        input.declare(Declaration::Axiom { signature: Signature { name: copy, params: vec![], ty: prop }, unsafe_: false })?;
        input.flush()
    })
    .unwrap();
    assert_ne!(copy, and);
    let p = b.p;
    let mut jobs = Vec::new();
    for (m, import) in [(2, 0), (3, 1)] {
        let user = b.input.env.name(&format!("user{m}"));
        module(&mut b.input, m, &[import], |input| {
            input.declare(Declaration::Axiom { signature: Signature { name: user, params: vec![], ty: p }, unsafe_: false })?;
            let job = input.jobs.iter().find(|j| j.decl.name == user).unwrap();
            jobs.push(crate::parse::Job { decl: Arc::clone(&job.decl), value: job.value, theorem: job.theorem, limits: job.limits, context: Arc::clone(&job.context) });
            input.flush()
        })
        .unwrap();
    }
    assert_eq!(jobs[0].context.get("And"), Some(and));
    assert_eq!(jobs[1].context.get("And"), None);
    assert_ne!(jobs[0].context.generation, jobs[1].context.generation);
    b.input.t.freeze();
    let (env, env_lease) = b.input.env.snapshot_for_checking();
    for (first, second) in [(0, 1), (1, 0)] {
        let (base, lease) = b.input.t.fork_leased();
        let (_, store, r) = crate::parse::check_job(base.fork(), &env, crate::nbe::Store::default(), &jobs[first]);
        r.unwrap();
        assert_eq!(store.generation(), Some(jobs[first].context.generation));
        let (_, store, r) = crate::parse::check_job(base.fork(), &env, store, &jobs[second]);
        drop(base);
        b.input.t.retire(lease);
        r.unwrap();
        assert_eq!(store.generation(), Some(jobs[second].context.generation));
    }
    drop(env);
    b.input.env.retire_snapshot(env_lease);
}

/// The reserved prelude without `propext`, its `Nat`, `Nat.zero`, `Nat.succ`, `Iff` and `Eq` owned by base module 0
/// of two; base module 1 holds nothing.
fn prelude_owned_by_base_module_zero() -> Input {
    const PROPEXT: &str = r#""name":2140,"#;
    let prelude: String = include_str!("../../tests/reserved/prelude.ndjson")
        .lines()
        .filter(|line| !(line.starts_with(r#"{"axiom":"#) && line.contains(PROPEXT)))
        .map(|line| format!("{line}\n"))
        .collect();
    let mut input = Input::new(NonZeroUsize::MIN);
    input.read(prelude.as_bytes(), None).unwrap();
    input.base_modules(&[("Base0".into(), vec![]), ("Base1".into(), vec![])]).unwrap();
    for name in ["Nat", "Nat.zero", "Nat.succ", "Iff", "Eq"] {
        let n = input.env.name_map()[name];
        input.base_owner(n, 0).unwrap();
    }
    input
}

/// A module that does not see `Nat` declares its own `Nat`, `Nat.zero` and `Nat.succ` as definitions of an empty
/// proposition `E`. A numeral there is not typed at its `Nat`, which is no builtin, so `theorem bad : E := 5` is
/// refused.
#[test]
fn a_numeral_is_not_typed_at_a_views_copy_of_nat() {
    use crate::declaration::Safety;
    use crate::env::Hints;
    let mut input = prelude_owned_by_base_module_zero();
    let result = module(&mut input, 2, &[1], |input| {
        let prop = input.t.node(Node::Sort(0));
        let e = input.env.name("E");
        input.declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive { signature: Signature { name: e, params: vec![], ty: prop }, indices: 0, constructors: vec![], unsafe_: false }],
        }))?;
        let et = input.t.constant(e, &[]);
        for name in ["Nat", "Nat.zero", "Nat.succ"] {
            let display = input.env.name(name);
            let name = input.declaration_name(display);
            assert_ne!(name, display);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty: prop }, value: et, hints: Hints::Abbrev, safety: Safety::Safe,
            })?;
        }
        let bad = input.env.name("bad");
        let five = input.t.node(Node::Nat(Arc::new(5u32.into())));
        theorem(input, bad, et, five)
    });
    assert_eq!(result.map_err(|e| e.to_string()), Err("unknown constant Nat".into()));
}

/// A module that does not see `Nat` has no numerals: a declaration using one is refused at installation, as a use of
/// an unknown constant.
#[test]
fn a_module_without_nat_has_no_numerals() {
    let mut input = prelude_owned_by_base_module_zero();
    let result = module(&mut input, 2, &[1], |input| {
        let prop = input.t.node(Node::Sort(0));
        let p = input.env.name("P");
        input.declare(Declaration::Axiom { signature: Signature { name: p, params: vec![], ty: prop }, unsafe_: false })?;
        let pt = input.t.constant(p, &[]);
        let five = input.t.node(Node::Nat(Arc::new(5u32.into())));
        let t = input.env.name("t");
        theorem(input, t, pt, five)
    });
    assert_eq!(result.map_err(|e| e.to_string()), Err("unknown constant Nat".into()));
}

/// A module that does not see `Iff` and `Eq` declares its own and then the real name `propext` over them: its reserved
/// signature is built from the `Iff` and `Eq` spelled so, which the module does not see, so it is refused.
#[test]
fn propext_is_not_validated_against_a_views_copies() {
    let mut input = prelude_owned_by_base_module_zero();
    let result = module(&mut input, 2, &[1], |input| {
        let prop = input.t.node(Node::Sort(0));
        let iff = input.env.name("Iff");
        let iff = input.declaration_name(iff);
        let binary = input.t.node(Node::Pi(prop, prop));
        let binary = input.t.node(Node::Pi(prop, binary));
        input.declare(Declaration::Axiom { signature: Signature { name: iff, params: vec![], ty: binary }, unsafe_: false })?;
        let eq = input.env.name("Eq");
        let eq = input.declaration_name(eq);
        let u = input.env.name("u");
        let ul = input.t.level(crate::level_ast::Univ::Param(u));
        let sort_u = input.t.node(Node::Sort(ul));
        let (b0, b1) = (input.t.node(Node::Bound(0)), input.t.node(Node::Bound(1)));
        let relation = input.t.node(Node::Pi(b1, prop));
        let relation = input.t.node(Node::Pi(b0, relation));
        let eq_ty = input.t.node(Node::Pi(sort_u, relation));
        input.declare(Declaration::Axiom { signature: Signature { name: eq, params: vec![u], ty: eq_ty }, unsafe_: false })?;
        let one = input.t.succ(0);
        let (iffc, eqc) = (input.t.constant(iff, &[]), input.t.constant(eq, &[one]));
        let b2 = input.t.node(Node::Bound(2));
        let hypothesis = input.t.apps(iffc, &[b1, b0]);
        let conclusion = input.t.apps(eqc, &[prop, b2, b1]);
        let ty = input.t.node(Node::Pi(hypothesis, conclusion));
        let ty = input.t.node(Node::Pi(prop, ty));
        let ty = input.t.node(Node::Pi(prop, ty));
        let propext = input.env.name("propext");
        assert_eq!(input.declaration_name(propext), propext);
        input.declare(Declaration::Axiom { signature: Signature { name: propext, params: vec![], ty }, unsafe_: false })?;
        input.flush()
    });
    assert_eq!(result.map_err(|e| e.to_string()), Err("propext: unknown constant Iff".into()));
}

/// The pinned arithmetic package as a base, its `PProd.rec` owned by base module 0 of two. A module importing base
/// module 0 proves `Nat.pow 2 2^20 = 2^2^20` by `Eq.refl` through the native shortcut. A module importing base module
/// 1 does not see the whole package, so it unfolds the power and runs out of heartbeats, also when its check gets
/// the store the first module's check left; in the other order the first module still succeeds.
#[test]
fn a_native_result_does_not_reach_a_view_without_its_package() {
    use std::sync::atomic::AtomicBool;
    static NEVER: AtomicBool = AtomicBool::new(false);
    for order in [[2, 3], [3, 2]] {
        let mut input = Input::new(NonZeroUsize::MIN);
        input.read(include_str!("../nat_reference/v4.35.0.ndjson").as_bytes(), None).unwrap();
        input.base_modules(&[("Base0".into(), vec![]), ("Base1".into(), vec![])]).unwrap();
        let rec = input.env.name_map()["PProd.rec"];
        input.base_owner(rec, 0).unwrap();
        let mut results = Vec::new();
        for m in order {
            let user = input.env.name(&format!("power{m}"));
            let result = module(&mut input, m, &[m - 2], |input| {
                let names = |s: &str| input.env.name_map()[s];
                let (nat, pow, eq, refl) = (names("Nat"), names("Nat.pow"), names("Eq"), names("Eq.refl"));
                let one = input.t.succ(0);
                let natt = input.t.constant(nat, &[]);
                let [two, exponent, power] = [2u32.into(), num_bigint::BigUint::from(1u32) << 20usize, num_bigint::BigUint::from(1u32) << (1usize << 20)]
                    .map(|k| input.t.node(Node::Nat(Arc::new(k))));
                let powf = input.t.constant(pow, &[]);
                let lhs = input.t.apps(powf, &[two, exponent]);
                let eqf = input.t.constant(eq, &[one]);
                let ty = input.t.apps(eqf, &[natt, lhs, power]);
                let reflf = input.t.constant(refl, &[one]);
                let value = input.t.apps(reflf, &[natt, power]);
                crate::limits::with_limits(100_000, 0, &NEVER, || theorem(input, user, ty, value))
            });
            results.push((m, result.is_ok()));
        }
        assert_eq!(results.iter().find(|r| r.0 == 2).unwrap().1, true, "{order:?}");
        assert_eq!(results.iter().find(|r| r.0 == 3).unwrap().1, false, "{order:?}");
    }
}

/// The job of `name`, queued in `input`, with value `value`.
fn queued_job(input: &Input, name: Name, value: Option<Expr>) -> crate::parse::Job {
    let job = input.jobs.iter().find(|j| j.decl.name == name).unwrap();
    crate::parse::Job { decl: Arc::clone(&job.decl), value, theorem: job.theorem, limits: job.limits, context: Arc::clone(&job.context) }
}

/// Modules 0 and 1 declare `eagerReduce` as the same theorem, module 1 under a copy. Module 2 imports both: it sees
/// the original, but its route for the name selects the copy, so it has no builtin `eagerReduce`. Module 3, importing
/// module 0 alone, has the original.
#[test]
fn a_view_routing_a_builtin_to_a_copy_has_none() {
    let mut b = base();
    let n = b.input.env.name(crate::nbe::EAGER_REDUCE_NAME);
    let (p, hp) = (b.p, b.hp);
    module(&mut b.input, 0, &[], |input| theorem(input, n, p, hp)).unwrap();
    let mut copy = 0;
    module(&mut b.input, 1, &[], |input| {
        copy = input.declaration_name(n);
        theorem(input, copy, p, hp)
    })
    .unwrap();
    let mut contexts = Vec::new();
    for (m, imports) in [(2, &[0, 1][..]), (3, &[0][..])] {
        let user = b.input.env.name(&format!("user{m}"));
        module(&mut b.input, m, imports, |input| {
            if m == 2 {
                assert_eq!(input.visible_constant(n), copy);
                assert!(input.views.visible(n));
            }
            input.declare(Declaration::Axiom { signature: Signature { name: user, params: vec![], ty: p }, unsafe_: false })?;
            contexts.push(Arc::clone(&queued_job(input, user, None).context));
            input.flush()
        })
        .unwrap();
    }
    assert_eq!(contexts[0].get(crate::nbe::EAGER_REDUCE_NAME), None);
    assert_eq!(contexts[1].get(crate::nbe::EAGER_REDUCE_NAME), Some(n));
}

/// In a module whose route for `Nat` leads to its own copy, a check of a numeral refuses it as an unknown constant,
/// whatever reached the check: the job here is built by hand, past the installation walk.
#[test]
fn a_check_refuses_a_numeral_under_a_route_to_a_copy() {
    use crate::declaration::Safety;
    use crate::env::Hints;
    let mut input = prelude_owned_by_base_module_zero();
    let five = input.t.node(Node::Nat(Arc::new(5u32.into())));
    let mut job = None;
    module(&mut input, 2, &[1], |input| {
        let prop = input.t.node(Node::Sort(0));
        let e = input.env.name("E");
        input.declare(Declaration::Axiom { signature: Signature { name: e, params: vec![], ty: prop }, unsafe_: false })?;
        let et = input.t.constant(e, &[]);
        for name in ["Nat", "Nat.zero", "Nat.succ"] {
            let display = input.env.name(name);
            let name = input.declaration_name(display);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty: prop }, value: et, hints: Hints::Abbrev, safety: Safety::Safe,
            })?;
        }
        let d = input.env.name("d");
        input.declare(Declaration::Definition {
            signature: Signature { name: d, params: vec![], ty: prop }, value: et, hints: Hints::Abbrev, safety: Safety::Safe,
        })?;
        job = Some(queued_job(input, d, Some(five)));
        input.flush()
    })
    .unwrap();
    input.t.freeze();
    let (env, env_lease) = input.env.snapshot_for_checking();
    let nat = env.name_map()["Nat"];
    let (base, lease) = input.t.fork_leased();
    let (_, _, r) = crate::parse::check_job(base.fork(), &env, crate::nbe::Store::default(), &job.unwrap());
    drop(base);
    input.t.retire(lease);
    assert_eq!(r.map_err(|e| e.to_string()), Err(env.unknown_constant(nat).to_string()));
    drop(env);
    input.env.retire_snapshot(env_lease);
}

/// Masking partial axioms is refused while checks are queued, which read the declarations unmasked.
#[test]
fn a_mask_waits_for_the_queued_checks() {
    let mut b = base();
    let checkpoint = b.input.checkpoint().unwrap();
    let q = b.input.env.name("queued");
    let p = b.p;
    b.input.declare(Declaration::Axiom { signature: Signature { name: q, params: vec![], ty: p }, unsafe_: false }).unwrap();
    let error = b.input.enter_module_view(0, "Module0000000000", &[], &[(0, q)]).unwrap_err().to_string();
    assert_eq!(error, "masking partial axioms requires the earlier checks to be finished");
    b.input.rollback(checkpoint).unwrap();
}

/// A rollback nested in a module, and a base ownership, start a new context generation even when every spelling
/// resolves as before, and a store that checked a job of the earlier one serves a job of the later one fresh.
#[test]
fn a_rollback_or_an_ownership_starts_a_context_generation() {
    let mut b = base();
    let p = b.p;
    let axiom = move |input: &mut Input, name: &str| -> crate::parse::Job {
        let n = input.env.name(name);
        input.declare(Declaration::Axiom { signature: Signature { name: n, params: vec![], ty: p }, unsafe_: false }).unwrap();
        queued_job(input, n, None)
    };
    let mut jobs = Vec::new();
    b.input.base_modules(&[("Base0".into(), vec![])]).unwrap();
    jobs.push(axiom(&mut b.input, "unowned"));
    let hp = b.input.env.name("hp");
    b.input.base_owner(hp, 0).unwrap();
    jobs.push(axiom(&mut b.input, "owned"));
    module(&mut b.input, 1, &[0], |input| {
        jobs.push(axiom(input, "before"));
        let nested = input.checkpoint()?;
        axiom(input, "rolled_back");
        input.rollback(nested)?;
        jobs.push(axiom(input, "after"));
        input.flush()
    })
    .unwrap();
    b.input.flush().unwrap();
    b.input.t.freeze();
    let (env, env_lease) = b.input.env.snapshot_for_checking();
    for pair in [[0, 1], [2, 3]] {
        let [earlier, later] = pair.map(|i| &jobs[i]);
        assert!(later.context.generation > earlier.context.generation);
        let (base, lease) = b.input.t.fork_leased();
        let (_, warm, r) = crate::parse::check_job(base.fork(), &env, crate::nbe::Store::default(), earlier);
        r.unwrap();
        let (_, store, r) = crate::parse::check_job(base.fork(), &env, warm, later);
        drop(base);
        b.input.t.retire(lease);
        r.unwrap();
        assert_eq!(store.generation(), Some(later.context.generation));
    }
    drop(env);
    b.input.env.retire_snapshot(env_lease);
}

/// Constructors of a copied inductive stay inside the copied inductive's namespace (whether or not
/// the constructor display name also collides with a hidden declaration), so a later inductive can
/// nest the copied inductive without failing `replace_prefix`.
#[test]
fn copied_inductive_can_be_nested() {
    let mut input = Input::new(NonZeroUsize::MIN);
    // Module 0 declares `Box : Type → Type` with constructor `Box.mk`.
    module(&mut input, 0, &[], |input| {
        let one = input.t.succ(0);
        let type0 = input.t.node(Node::Sort(one));
        let box_name = input.env.name("Box");
        let box_mk = input.env.str_name(box_name, "mk");
        let box_name = input.declaration_name(box_name);
        let box_mk = input.declaration_name(box_mk);
        let box_ty = input.t.node(Node::Pi(type0, type0));
        let b0 = input.t.node(Node::Bound(0));
        let box_c = input.t.constant(box_name, &[]);
        let box_a = input.t.app(box_c, b0);
        let mk_ty = input.t.node(Node::Pi(type0, box_a));
        input.declare(Declaration::Inductive(InductiveBlock {
            params: 1,
            types: vec![Inductive {
                signature: Signature { name: box_name, params: vec![], ty: box_ty },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature { name: box_mk, params: vec![], ty: mk_ty },
                    fields: 0,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        }))?;
        input.flush()
    })
    .unwrap();
    // Module 1 (not importing 0) declares its own `Box` with constructors `Box.mk` (colliding) and
    // `Box.val` (non-colliding), then declares `Tree` nesting `Box Tree`.
    module(&mut input, 1, &[], |input| {
        let one = input.t.succ(0);
        let type0 = input.t.node(Node::Sort(one));
        let box_disp = input.env.name("Box");
        let mk_disp = input.env.str_name(box_disp, "mk");
        let val_disp = input.env.str_name(box_disp, "val");
        let box_name = input.declaration_name(box_disp);
        let box_mk = input.declaration_name(mk_disp);
        let box_val = input.declaration_name(val_disp);
        assert_eq!(input.env.names()[box_name as usize].as_ref(), "Box._leap_copy.#1");
        assert_eq!(input.env.names()[box_mk as usize].as_ref(), "Box._leap_copy.#1.mk");
        assert_eq!(input.env.names()[box_val as usize].as_ref(), "Box._leap_copy.#1.val");
        let box_ty = input.t.node(Node::Pi(type0, type0));
        let b0 = input.t.node(Node::Bound(0));
        let b1 = input.t.node(Node::Bound(1));
        let box_c = input.t.constant(box_name, &[]);
        let box_a0 = input.t.app(box_c, b0);
        let box_a1 = input.t.app(box_c, b1);
        let mk_ty = input.t.node(Node::Pi(type0, box_a0));
        let val_inner = input.t.node(Node::Pi(b0, box_a1));
        let val_ty = input.t.node(Node::Pi(type0, val_inner));
        input.declare(Declaration::Inductive(InductiveBlock {
            params: 1,
            types: vec![Inductive {
                signature: Signature { name: box_name, params: vec![], ty: box_ty },
                indices: 0,
                constructors: vec![
                    Constructor { signature: Signature { name: box_mk, params: vec![], ty: mk_ty }, fields: 0, unsafe_: false },
                    Constructor { signature: Signature { name: box_val, params: vec![], ty: val_ty }, fields: 1, unsafe_: false },
                ],
                unsafe_: false,
            }],
        }))?;
        input.flush()?;
        let tree_name = input.env.name("Tree");
        let node_name = input.env.str_name(tree_name, "node");
        let tree_c = input.t.constant(tree_name, &[]);
        let box_tree = input.t.app(box_c, tree_c);
        let node_ty = input.t.node(Node::Pi(box_tree, tree_c));
        input.declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature { name: tree_name, params: vec![], ty: type0 },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature { name: node_name, params: vec![], ty: node_ty },
                    fields: 1,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        }))?;
        input.flush()
    })
    .unwrap();
}

/// Exact-key installs arriving after a prefix-relocated copy of the same display name still register
/// in `copies[display]`, so import clashes and partial-axiom masks behave identically in both
/// installation orders (`B then D` and `D then B`).
#[test]
fn exact_key_after_prefix_relocated_copy_tracks_clashes_and_partial_masks() {
    use crate::declaration::{MutualDefinition, Safety};
    for b_first in [true, false] {
        let mut input = Input::new(NonZeroUsize::MIN);
        let prop = input.t.node(Node::Sort(0));
        let p_type = input.t.node(Node::Pi(prop, prop));
        let b0 = input.t.node(Node::Bound(0));
        let p_val = input.t.node(Node::Lam(prop, b0));
        // Module 0 takes exact `Box`.
        module(&mut input, 0, &[], |input| {
            let box_name = input.env.name("Box");
            let box_name = input.declaration_name(box_name);
            input.declare(Declaration::Axiom { signature: Signature { name: box_name, params: vec![], ty: prop }, unsafe_: false })?;
            input.flush()
        })
        .unwrap();
        let declare_b = |input: &mut Input| {
            let box_disp = input.env.name("Box");
            let val_disp = input.env.str_name(box_disp, "val");
            let box_name = input.declaration_name(box_disp);
            let val_name = input.declaration_name(val_disp);
            assert_eq!(input.env.names()[box_name as usize].as_ref(), "Box._leap_copy.#1");
            assert_eq!(input.env.names()[val_name as usize].as_ref(), "Box._leap_copy.#1.val");
            input.declare(Declaration::Axiom { signature: Signature { name: box_name, params: vec![], ty: prop }, unsafe_: false })?;
            input.declare(Declaration::Axiom { signature: Signature { name: val_name, params: vec![], ty: p_type }, unsafe_: false })?;
            input.flush()
        };
        let declare_d = |input: &mut Input| {
            let val_disp = input.env.name("Box.val");
            let val_name = input.declaration_name(val_disp);
            if b_first {
                assert_eq!(val_name, val_disp);
            }
            input.declare(Declaration::MutualDefinitions {
                defs: vec![MutualDefinition {
                    signature: Signature { name: val_name, params: vec![], ty: p_type },
                    value: p_val,
                    hints: crate::env::Hints::Opaque,
                }],
                safety: Safety::Partial,
            })?;
            input.flush()
        };
        if b_first {
            module(&mut input, 1, &[], declare_b).unwrap();
            module(&mut input, 2, &[], declare_d).unwrap();
        } else {
            module(&mut input, 2, &[], declare_d).unwrap();
            module(&mut input, 1, &[], declare_b).unwrap();
        }
        // Importing both B (1) and D (2) must report an import clash on `Box.val` in both orders.
        let cp = input.checkpoint().unwrap();
        let clash = input.enter_module(3, "Clash", &[1, 2]).unwrap_err().to_string();
        assert!(clash.contains("Box.val"), "b_first={b_first}: {clash}");
        input.rollback(cp).unwrap();
        // Importing only D (2) and masking D's partial `Box.val` as a partial axiom must succeed in both orders.
        let val_disp = input.env.name("Box.val");
        let cp = input.checkpoint().unwrap();
        input.enter_module_view(4, "MaskD", &[2], &[(2, val_disp)]).unwrap();
        let visible = input.visible_constant(val_disp);
        assert!(matches!(input.env.get(visible).unwrap().kind, Kind::Axiom), "b_first={b_first}");
        input.rollback(cp).unwrap();
    }
}

/// Crafted names containing `_leap_copy` are not prefix-relocated and stay rejected by `screen_copy_name`.
#[test]
fn crafted_copy_name_under_copied_prefix_is_rejected() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let prop = input.t.node(Node::Sort(0));
    module(&mut input, 0, &[], |input| {
        let box_name = input.env.name("Box");
        let box_name = input.declaration_name(box_name);
        input.declare(Declaration::Axiom { signature: Signature { name: box_name, params: vec![], ty: prop }, unsafe_: false })?;
        input.flush()
    })
    .unwrap();
    let error = module(&mut input, 1, &[], |input| {
        let box_disp = input.env.name("Box");
        let box_name = input.declaration_name(box_disp);
        assert_eq!(input.env.names()[box_name as usize].as_ref(), "Box._leap_copy.#1");
        input.declare(Declaration::Axiom { signature: Signature { name: box_name, params: vec![], ty: prop }, unsafe_: false })?;
        let crafted = input.env.name("Box._leap_copy.foo");
        let chosen = input.declaration_name(crafted);
        assert_eq!(chosen, crafted);
        input.declare(Declaration::Axiom { signature: Signature { name: chosen, params: vec![], ty: prop }, unsafe_: false })?;
        input.flush()
    })
    .unwrap_err()
    .to_string();
    assert!(error.contains("reserved component '_leap_copy'"), "{error}");
}

/// Prefix relocation survives an in-view nested rollback that clears `minted`, and falls back to
/// `._leap_copy.#k` (preserving `display_name`) if the relocated candidate name is already taken.
#[test]
fn prefix_relocation_survives_nested_rollback_and_taken_candidate_fallback() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let prop = input.t.node(Node::Sort(0));
    module(&mut input, 0, &[], |input| {
        let box_name = input.env.name("Box");
        let box_name = input.declaration_name(box_name);
        input.declare(Declaration::Axiom { signature: Signature { name: box_name, params: vec![], ty: prop }, unsafe_: false })?;
        input.flush()
    })
    .unwrap();
    module(&mut input, 1, &[], |input| {
        let box_disp = input.env.name("Box");
        let box_name = input.declaration_name(box_disp);
        assert_eq!(input.env.names()[box_name as usize].as_ref(), "Box._leap_copy.#1");
        input.declare(Declaration::Axiom { signature: Signature { name: box_name, params: vec![], ty: prop }, unsafe_: false })?;
        input.flush()?;
        // Nested rollback clears `views.minted`, but `Box._leap_copy.#1` is still owned by this view.
        let nested = input.checkpoint()?;
        let tmp = input.env.name("Tmp");
        input.declare(Declaration::Axiom { signature: Signature { name: tmp, params: vec![], ty: prop }, unsafe_: false })?;
        input.rollback(nested)?;
        let extra_disp = input.env.str_name(box_disp, "extra");
        let extra = input.declaration_name(extra_disp);
        assert_eq!(input.env.names()[extra as usize].as_ref(), "Box._leap_copy.#1.extra");
        assert_eq!(input.display_name(extra), extra_disp);
        // Reserve candidate `Box._leap_copy.#1.mk` as taken so fallback appends `._leap_copy.#1`.
        let mk_disp = input.env.str_name(box_disp, "mk");
        let taken_cand = input.env.str_name(box_name, "mk");
        input.views.minted.insert(taken_cand, taken_cand);
        let fallback = input.declaration_name(mk_disp);
        assert_eq!(input.env.names()[fallback as usize].as_ref(), "Box._leap_copy.#1.mk._leap_copy.#1");
        assert_eq!(input.display_name(fallback), mk_disp);
        input.views.minted.remove(&taken_cand);
        input.flush()
    })
    .unwrap();
}

#[test]
fn a_failed_transaction_enters_no_module() {
    let mut b = base();
    let (q, hp) = (b.q, b.hp);
    let wrong = b.input.env.name("wrong");
    let checkpoint = b.input.checkpoint().unwrap();
    assert!(theorem(&mut b.input, wrong, q, hp).is_err());
    let error = b.input.enter_module(1, "Module0000000001", &[]).unwrap_err().to_string();
    assert!(error.contains("rollback required"), "{error}");
    assert!(!b.input.in_module());
    b.input.rollback(checkpoint).unwrap();
    module(&mut b.input, 1, &[], |_| Ok(())).unwrap();
}
