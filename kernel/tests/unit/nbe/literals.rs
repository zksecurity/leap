use super::*;
use crate::parse::Input;
use std::num::NonZeroUsize;

fn init() -> Input {
    let mut i = Input::new(NonZeroUsize::new(2).unwrap());
    i.read(
        crate::fixtures::text!("verification/counterexamples/string-ordinary").as_bytes(),
        None,
    )
    .unwrap();
    i
}

fn bytes(i: &mut Input, value: &[u8]) -> Expr {
    i.node(Node::ByteArray(Arc::new(value.to_vec())))
}

fn data(i: &mut Input, value: &[u8]) -> Expr {
    let u8_ty = i.t.constant(i.env.name("UInt8"), &[]);
    let of_nat = i.t.constant(i.env.name("UInt8.ofNat"), &[]);
    let cons = i.t.constant(i.env.name("List.cons"), &[0]);
    let nil = i.t.constant(i.env.name("List.nil"), &[0]);
    let mut list = i.t.app(nil, u8_ty);
    for &byte in value.iter().rev() {
        let v = i.node(Node::Nat(Arc::new(BigUint::from(byte))));
        let x = i.t.app(of_nat, v);
        list = i.t.apps(cons, &[u8_ty, x, list]);
    }
    let array = i.t.constant(i.env.name("Array.mk"), &[0]);
    i.t.apps(array, &[u8_ty, list])
}

#[test]
fn arbitrary_bytes_project_read_back_and_index_without_narrowing() {
    let mut i = init();
    let ty = i.t.constant(i.env.name("ByteArray"), &[]);
    let size = i.t.constant(i.env.name("ByteArray.size"), &[]);
    let get = i.t.constant(i.env.name("ByteArray.getAsNat!"), &[]);
    let mk = i.t.constant(i.env.name("ByteArray.mk"), &[]);
    for raw in [&[][..], &[255, 0, 0xc0, 0x80, 31]] {
        let bs = bytes(&mut i, raw);
        let inferred = i.infer_under(vec![], bs, 0).unwrap();
        assert!(i.t.same_structure(inferred, ty));
        let p = i.t.node(Node::Proj(i.env.name("ByteArray"), 0, bs));
        let payload = data(&mut i, raw);
        let actual = i.whnf_under(vec![], p, 0).unwrap();
        assert!(i.t.same_structure(actual, payload));
        let expanded = i.t.app(mk, payload);
        assert!(i.is_def_eq_under(vec![], bs, expanded, 0).unwrap());
        let n = i.t.app(size, bs);
        let len = i.whnf_under(vec![], n, 0).unwrap();
        assert!(matches!(i.t.unpack(len), Node::Nat(x) if *x == BigUint::from(raw.len())));
        for j in (0..=raw.len())
            .map(BigUint::from)
            .chain([
                BigUint::from(1u8) << 32,
                BigUint::from(u64::MAX),
                BigUint::from(1u8) << 64,
                BigUint::from(1u8) << 140,
            ])
        {
            let idx = i.node(Node::Nat(Arc::new(j.clone())));
            let call = i.t.apps(get, &[bs, idx]);
            let expected = j.to_usize().and_then(|k| raw.get(k)).copied().unwrap_or(0);
            let result = i.whnf_under(vec![], call, 0).unwrap();
            assert!(
                matches!(i.t.unpack(result), Node::Nat(x) if *x == BigUint::from(expected)),
                "index {j}"
            );
        }
    }
}

#[test]
fn string_projects_exact_utf8_and_keeps_the_proof_stuck() {
    let mut i = init();
    for text in [
        "",
        "\0\u{7f}\u{80}\u{7ff}\u{800}\u{d7ff}\u{e000}\u{ffff}\u{10000}\u{10ffff}",
    ] {
        let s = i.node(Node::Str(Arc::new(text.into())));
        let p = i.t.node(Node::Proj(i.env.name("String"), 0, s));
        let h = i.t.node(Node::Proj(i.env.name("String"), 1, s));
        let projected = i.whnf_under(vec![], p, 0).unwrap();
        assert!(matches!(i.t.unpack(projected), Node::ByteArray(b) if b.as_slice() == text.as_bytes()));
        let proof = i.whnf_under(vec![], h, 0).unwrap();
        assert!(i.t.same_structure(proof, h));
        let ty = i.infer_under(vec![], p, 0).unwrap();
        let byte_array = i.t.constant(i.env.name("ByteArray"), &[]);
        assert!(i.t.same_structure(ty, byte_array));
    }
}

#[test]
fn literal_majors_reduce_through_the_actual_recursor_rules() {
    let mut i = init();
    let one = i.t.succ(0);
    let bytes_ty = i.t.constant(i.env.name("ByteArray"), &[]);
    let string_ty = i.t.constant(i.env.name("String"), &[]);
    let u8_ty = i.t.constant(i.env.name("UInt8"), &[]);
    let array = i.t.constant(i.env.name("Array"), &[0]);
    let array_ty = i.t.app(array, u8_ty);
    let x = i.node(Node::Bound(0));
    let y = i.node(Node::Bound(1));
    let s = i.node(Node::Str(Arc::new("λ\0".into())));
    let valid = i.t.constant(i.env.name("ByteArray.IsValidUTF8"), &[]);
    let proof_ty = i.t.app(valid, x);
    let body = i.node(Node::Lam(proof_ty, y));
    let minor = i.node(Node::Lam(bytes_ty, body));
    let motive = i.node(Node::Lam(string_ty, bytes_ty));
    let rec = i.t.constant(i.env.name("String.rec"), &[one]);
    let call = i.t.apps(rec, &[motive, minor, s]);
    i.infer_under(vec![], call, 0).unwrap();
    let actual = i.whnf_under(vec![], call, 0).unwrap();
    assert!(matches!(i.t.unpack(actual), Node::ByteArray(b) if b.as_slice() == "λ\0".as_bytes()));

    let raw = &[0xff, 0, 1];
    let bs = bytes(&mut i, raw);
    let motive = i.node(Node::Lam(bytes_ty, array_ty));
    let minor = i.node(Node::Lam(array_ty, x));
    let rec = i.t.constant(i.env.name("ByteArray.rec"), &[one]);
    let call = i.t.apps(rec, &[motive, minor, bs]);
    i.infer_under(vec![], call, 0).unwrap();
    let actual = i.whnf_under(vec![], call, 0).unwrap();
    let expected = data(&mut i, raw);
    assert!(i.t.same_structure(actual, expected));
}

#[test]
fn projected_bytes_survive_region_evacuation_in_a_read_only_worker() {
    let mut i = init();
    let string = i.env.name("String");
    let s = i.node(Node::Str(Arc::new("x\0🦀".into())));
    let p = i.node(Node::Proj(string, 0, s));
    let context = &crate::synthetic::Context::LIVE;
    let known = Known::new(&i.env, context);
    let mut store = Store::with_verdicts(known, Default::default());
    let of_list = known.string_of_list.unwrap();
    assert!(crate::native::authorized(
        &mut i.t,
        &i.env,
        context,
        store.verdicts(),
        of_list
    ));
    i.t.freeze();
    let (fork, lease) = i.t.fork_leased();
    {
        let frozen = fork.frozen();
        let checkpoint = fork.checkpoint();
        let mut en = Engine::new(
            crate::limits::Config::DEFAULT,
            fork,
            Some(&frozen),
            &i.env,
            context,
            store,
            vec![],
            false,
            false,
        );
        let old = en.byte_array(Arc::new(vec![255]));
        let restore = reduction::ReductionCheckpoint::new(&en);
        let discarded = en.byte_array(Arc::new(vec![42]));
        restore.restore(&mut en, old, old);
        assert_eq!(en.s.byte_arrays.len(), 1);
        en.open_region();
        assert_eq!(en.byte_array(Arc::new(vec![0])), discarded);
        let value = en.eval_term(p).unwrap();
        let result = en.whnf(value).unwrap();
        let roots = en.checkpoint_region(&[result]).unwrap();
        let Val::ByteArray(idx) = en.view().val(roots[0]) else {
            panic!("expected projected bytes")
        };
        assert_eq!(en.s.byte_arrays[idx as usize].as_slice(), "x\0🦀".as_bytes());
        assert_eq!(en.t.checkpoint(), checkpoint);
        en.exit_conv_region(Ok(true), &[], 0).unwrap();
        assert_eq!(en.s.byte_arrays.len(), 1);
        assert_eq!(en.s.byte_arrays[0].as_slice(), [255]);
        en.assert_region_roots();
    }
    i.t.retire(lease);
    assert!(!i.t.leased());
}

#[test]
fn partial_native_calls_unfold_and_projections_check_the_owner() {
    let mut i = init();
    let bs = bytes(&mut i, &[17, 18]);
    let size = i.t.constant(i.env.name("ByteArray.size"), &[]);
    let get = i.t.constant(i.env.name("ByteArray.getAsNat!"), &[]);
    let partial = i.t.app(get, bs);
    for term in [size, partial] {
        let reduced = i.whnf_under(vec![], term, 0).unwrap();
        assert!(matches!(i.t.unpack(reduced), Node::Lam(..)));
    }
    for (name, field) in [("String", 0), ("ByteArray", 1)] {
        let p = i.t.node(Node::Proj(i.env.name(name), field, bs));
        let result = i.whnf_under(vec![], p, 0).unwrap();
        assert!(i.t.same_structure(result, p));
        assert!(i.infer_under(vec![], p, 0).is_err());
    }
    let zero = i.t.constant(i.env.name("Nat.zero"), &[]);
    let succ = i.t.constant(i.env.name("Nat.succ"), &[]);
    let one = i.t.app(succ, zero);
    let get_one = i.t.app(partial, one);
    let result = i.whnf_under(vec![], get_one, 0).unwrap();
    assert!(matches!(i.t.unpack(result), Node::Nat(n) if *n == BigUint::from(18u8)));
}

#[test]
fn string_eta_matches_utf8_data_and_the_proof_projection() {
    let mut i = init();
    let text = "a\0b";
    let s = i.node(Node::Str(Arc::new(text.into())));
    let proof = i.t.node(Node::Proj(i.env.name("String"), 1, s));
    let bs = bytes(&mut i, text.as_bytes());
    let mk = i.t.constant(i.env.name("String.ofByteArray"), &[]);
    let whole = i.t.apps(mk, &[bs, proof]);
    i.infer_under(vec![], whole, 0).unwrap();
    assert!(i.is_def_eq_under(vec![], s, whole, 0).unwrap());
    assert!(i.is_def_eq_under(vec![], whole, s, 0).unwrap());

    let char_ = i.t.constant(i.env.name("Char"), &[]);
    let of_nat = i.t.constant(i.env.name("Char.ofNat"), &[]);
    let cons = i.t.constant(i.env.name("List.cons"), &[0]);
    let nil = i.t.constant(i.env.name("List.nil"), &[0]);
    let mut list = i.t.app(nil, char_);
    for ch in text.chars().rev() {
        let code = i.node(Node::Nat(Arc::new(BigUint::from(ch as u32))));
        let head = i.t.app(of_nat, code);
        list = i.t.apps(cons, &[char_, head, list]);
    }
    let of_list = i.t.constant(i.env.name("String.ofList"), &[]);
    let expanded = i.t.app(of_list, list);
    assert!(i.is_def_eq_under(vec![], s, expanded, 0).unwrap());
    let short = i.node(Node::Str(Arc::new("a".into())));
    assert!(!i.is_def_eq_under(vec![], s, short, 0).unwrap());
}

#[test]
fn rolled_back_byte_support_never_authorizes_a_new_input_prefix() {
    let mut i = Input::new(NonZeroUsize::MIN);
    let cp = i.checkpoint().unwrap();
    i.read(
        crate::fixtures::text!("verification/counterexamples/string-ordinary").as_bytes(),
        None,
    )
    .unwrap();
    let bs = bytes(&mut i, &[1, 2]);
    i.infer_under(vec![], bs, 0).unwrap();
    i.rollback(cp).unwrap();
    let fresh = bytes(&mut i, &[1, 2]);
    assert!(
        i.whnf_under(vec![], fresh, 0)
            .unwrap_err()
            .to_string()
            .contains("missing literal support")
    );
}

#[test]
fn string_recursor_returns_the_stuck_validity_proof() {
    let mut i = init();
    let string = i.env.name("String");
    let ty = i.t.constant(string, &[]);
    let bytes = i.t.constant(i.env.name("ByteArray"), &[]);
    let valid = i.t.constant(i.env.name("ByteArray.IsValidUTF8"), &[]);
    let x = i.node(Node::Bound(0));
    let p = i.node(Node::Proj(string, 0, x));
    let result_ty = i.t.app(valid, p);
    let motive = i.node(Node::Lam(ty, result_ty));
    let proof_ty = i.t.app(valid, x);
    let body = i.node(Node::Lam(proof_ty, x));
    let minor = i.node(Node::Lam(bytes, body));
    let s = i.node(Node::Str(Arc::new("a\0b".into())));
    let rec = i.t.constant(i.env.name("String.rec"), &[0]);
    let call = i.t.apps(rec, &[motive, minor, s]);
    i.infer_under(vec![], call, 0).unwrap();
    let actual = i.whnf_under(vec![], call, 0).unwrap();
    let expected = i.node(Node::Proj(string, 1, s));
    assert!(i.t.same_structure(actual, expected));
}

#[test]
fn byte_array_support_and_cached_verdicts_follow_all_six_spelling_resolutions() {
    let mut i = init();
    let context = &crate::synthetic::Context::LIVE;
    let known = Known::new(&i.env, context);
    let mut verdicts = rustc_hash::FxHashMap::default();
    for op in crate::native::LITERAL_OPERATIONS {
        let n = i.env.name(op);
        assert!(crate::native::authorized(&mut i.t, &i.env, context, &mut verdicts, n));
    }
    for name in ["ByteArray", "ByteArray.mk", "Array", "Array.mk", "UInt8", "UInt8.ofNat"] {
        let original = i.env.name_map()[name];
        assert!(i.env.name_map_mut().remove(&Arc::from(name)));
        let hidden = Known::new(&i.env, context);
        let mut store = Store::with_verdicts(known, verdicts.clone());
        store.keep_verdicts_for(hidden);
        assert!(store.recorded_verdicts().is_empty(), "{name}");
        assert!(!canonical_byte_array_package(&i.t, &i.env, hidden));
        assert!(!canonical_string_package(&i.t, &i.env, hidden));
        i.env.name_map_mut().insert(Arc::from(name), original);
        let d = i.env.decls()[&original].clone();
        let mut changed = d.as_ref().clone();
        changed.ty = i.node(Node::Sort(0));
        i.env.decls_mut().insert(original, Arc::new(changed));
        assert!(!canonical_byte_array_package(&i.t, &i.env, known), "{name}");
        assert!(!canonical_string_package(&i.t, &i.env, known), "{name}");
        i.env.decls_mut().insert(original, d);
    }
}

#[test]
fn byte_operations_do_not_charge_the_result_against_the_numeral_limit() {
    let mut i = init();
    let context = &crate::synthetic::Context::LIVE;
    let size = i.env.name("ByteArray.size");
    let get = i.env.name("ByteArray.getAsNat!");
    let mut store = Store::with_verdicts(Known::new(&i.env, context), Default::default());
    for name in [size, get] {
        assert!(crate::native::authorized(&mut i.t, &i.env, context, store.verdicts(), name));
    }
    let mut en = Engine::new(
        crate::limits::Config { nat_max_size: 0, ..crate::limits::Config::DEFAULT },
        i.t,
        None,
        &i.env,
        context,
        store,
        vec![],
        false,
        false,
    );
    let bs = en.byte_array(Arc::new(vec![255, 0]));
    let zero = en.nat(BigUint::zero());
    for (op, expected) in [(size, 2u8), (get, 255)] {
        let f = en.named(op, &[]);
        let call = en.neutral_apply(f, bs);
        let full = if op == get { en.neutral_apply(call, zero) } else { call };
        let result = en.whnf(full).unwrap();
        assert_eq!(en.view().nat_value(result), Some(&BigUint::from(expected)));
    }
}

#[test]
fn native_heads_compute_with_spurious_universe_arguments_in_direct_queries() {
    let mut i = init();
    let bs = bytes(&mut i, &[17, 18]);
    let zero = i.node(Node::Nat(Arc::new(0u32.into())));
    for (name, args, expected) in [
        ("ByteArray.size", &[bs][..], 2u32),
        ("ByteArray.getAsNat!", &[bs, zero][..], 17),
        ("Nat.add", &[zero, zero][..], 0),
    ] {
        let f = i.t.constant(i.env.name(name), &[0]);
        let call = i.t.apps(f, args);
        let result = i.whnf_under(vec![], call, 0).unwrap();
        let literal = i.node(Node::Nat(Arc::new(expected.into())));
        assert!(i.t.same_structure(result, literal), "{name}");
        let err = i.infer_under(vec![], call, 0).unwrap_err().to_string();
        assert!(err.contains(&format!("incorrect number of universe levels parameters for '{name}'")), "{err}");
    }
}
