    use super::*;
    use lean_rt::images::mk_name;
    use lean_rt::obj::*;

    fn key_lt(a: O, b: O) -> bool { key_lt_typed(unsafe { Ref::from_raw(a).cast() }, unsafe { Ref::from_raw(b).cast() }) }

    unsafe fn join(cell: O, a: O, b: O) -> O {
        unsafe {
            let o = if is_scalar(cell) { alloc_ctor(0, 2, 0) } else { cell };
            ctor_set(o, 0, a);
            ctor_set(o, 1, b);
            o
        }
    }

    pub(super) fn test_key(j: usize) -> O {
        unsafe {
            let t = j % 7;
            if matches!(t, 0 | 1 | 5) { return bx(t); }
            let key = alloc_ctor(t as u8, if t == 2 { 1 } else if t == 6 { 3 } else { 2 }, 0);
            if t == 2 {
                let literal = alloc_ctor((j % 2) as u8, 1, 0);
                ctor_set(literal, 0, if j % 2 == 0 { bx(j) } else { mk_string(&format!("lit{j}")) });
                ctor_set(key, 0, literal);
            } else {
                ctor_set(key, 0, mk_name(&format!("TrieTest.k{}", j % 5)));
                ctor_set(key, 1, bx(j % 3));
                if t == 6 { ctor_set(key, 2, bx(j % 4)); }
            }
            key
        }
    }

    pub(super) unsafe fn same(a: O, b: O) {
        unsafe {
            let (av, bv, ac, bc) = (ctor_get(a, 0), ctor_get(b, 0), ctor_get(a, 1), ctor_get(b, 1));
            assert_eq!(array_size(av), array_size(bv));
            for j in 0..array_size(av) { assert_eq!(array_get(av, j), array_get(bv, j)); }
            assert_eq!(array_size(ac), array_size(bc));
            for j in 0..array_size(ac) {
                let (a, b) = (array_get(ac, j), array_get(bc, j));
                assert_eq!(ctor_get(a, 0), ctor_get(b, 0));
                same(ctor_get(a, 1), ctor_get(b, 1));
            }
        }
    }

    #[test]
    fn imported_singleton_paths_share_suffixes_and_release_their_last_root() {
        use super::super::super::env::State;
        let keys = State(lean_rt::prims::array::mk_array(&[bx(1), bx(5), bx(0)]));
        let mut paths = Paths::<Any>::default();
        let make = |paths: &mut Paths<Any>, value, start| State(paths.create(
            unsafe { Ref::from_raw(keys.0).cast() }, unsafe { Ref::from_raw(value) }, start).into_raw());
        let suffix = make(&mut paths, bx(7), 2);
        let whole = make(&mut paths, bx(7), 0);
        let leaf = make(&mut paths, bx(7), 3);
        let separate = make(&mut paths, bx(8), 0);
        unsafe {
            let only_child = |node| ctor_get(array_get(ctor_get(node, 1), 0), 1);
            assert_eq!(only_child(only_child(whole.0)), suffix.0);
            assert_eq!(only_child(suffix.0), leaf.0);
            assert_eq!(array_get(ctor_get(leaf.0, 0), 0), bx(7));
            assert_ne!(separate.0, whole.0);
        }
        drop(separate);
        paths.release_unused();
        assert_eq!(paths.roots.len(), 1);
        let pair = State::retain(unsafe { array_get(ctor_get(whole.0, 1), 0) });
        drop(whole);
        paths.release_unused();
        assert_eq!(paths.roots.values().next().expect("a root").0, 1);
        let rebuilt = make(&mut paths, bx(7), 0);
        assert_eq!(unsafe { ctor_get(array_get(ctor_get(rebuilt.0, 1), 0), 1) }, unsafe { ctor_get(pair.0, 1) });
        drop((pair, rebuilt));
        paths.release_unused();
        assert_eq!(make(&mut paths, bx(7), 2).0, suffix.0);
        drop(suffix);
        paths.release_unused();
        assert_eq!(make(&mut paths, bx(7), 3).0, leaf.0);
        drop(leaf);
        paths.release_unused();
        assert!(paths.roots.is_empty());
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn simp_trie_insertion_equals_lean_including_replacement_and_shared_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut e = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut e);
            let rt = &mut layer.rt;
            let f = rt.fns.iter().position(|f| f.name.to_string() == <lean_rt::overrides::DiscrTreeInsertAuxSimpTheorem as lean_rt::typed::Signature>::NAME).expect("simp trie insertion") as u32;
            rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[f as usize].host = false;
            let mut versions = Vec::new();
            let cmp = rt.find(mk_name("Lean.Meta.DiscrTree.Key.lt")).unwrap();
            rt.fns[cmp as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[cmp as usize].host = false;
            let name_lt = rt.find(mk_name("Lean.Name.quickLt")).unwrap();
            rt.fns[name_lt as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[name_lt as usize].host = false;
            unsafe {
                let mut cases: Vec<_> = (0..35).map(test_key).collect();
                let big = alloc_ctor(2, 1, 0);
                let literal = alloc_ctor(0, 1, 0);
                ctor_set(literal, 0, alloc_mpz(num_bigint::BigInt::from(1u64) << 100));
                ctor_set(big, 0, literal);
                cases.push(big);
                for name in ["Order.a", "Order.b", "Order.a.x", "Order.b.x"] {
                    let key = alloc_ctor(4, 2, 0);
                    let name = mk_name(name);
                    // Exercise the structural tie breaker without relying on a natural hash collision.
                    *(ctor_scalar(name, 2, 0) as *mut u64) = 42;
                    ctor_set(key, 0, name);
                    ctor_set(key, 1, bx(0));
                    cases.push(key);
                }
                for &a in &cases {
                    for &b in &cases {
                        let expected = rt.call_borrowing(cmp, &[a as u64, b as u64]).unwrap() != 0;
                        assert_eq!(key_lt(a, b), expected);
                    }
                }
                let search = rt.fns.iter().position(|f| f.name.to_string() == "Array.binSearchAux._at_._private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.getMatchLoop.spec_0._redArg").unwrap() as u32;
                rt.fns[search as usize].kind = lean_rt::interp::Kind::Ir;
                rt.fns[search as usize].host = false;
                cases.sort_by(|&a, &b| if key_lt(a, b) { std::cmp::Ordering::Less } else if key_lt(b, a) { std::cmp::Ordering::Greater } else { std::cmp::Ordering::Equal });
                let mut entries = Vec::new();
                for (i, &key) in cases.iter().enumerate() {
                    for j in 0..2 {
                        let entry = alloc_ctor(0, 2, 0);
                        inc(key); ctor_set(entry, 0, key); ctor_set(entry, 1, bx(i * 2 + j));
                        entries.push(entry);
                    }
                }
                for &entry in &entries { inc(entry); }
                let array = lean_rt::prims::array::mk_array(&entries);
                for lo in [0, entries.len() / 3, entries.len() - 1] {
                    for hi in [lo, (lo + entries.len() - 1) / 2, entries.len() - 1] {
                        for &key in &entries {
                            let args = [array as u64, key as u64, bx(lo) as u64, bx(hi) as u64];
                            let expected = rt.call_borrowing(search, &args).unwrap() as O;
                            let actual = (find_key::<_>().typed().imp)(rt, &args).unwrap() as O;
                            assert_eq!(is_scalar(actual), is_scalar(expected));
                            if !is_scalar(actual) { assert_eq!(ctor_get(actual, 0), ctor_get(expected, 0)); }
                            dec(actual); dec(expected);
                        }
                    }
                }
                dec(array);
                for entry in entries { dec(entry); }
                for k in cases { dec(k); }

                let mut expected = join(bx(0), lean_rt::prims::array::mk_array(&[]), lean_rt::prims::array::mk_array(&[]));
                let mut actual = join(bx(0), lean_rt::prims::array::mk_array(&[]), lean_rt::prims::array::mk_array(&[]));
                let mut keys = Vec::new();
                let mut values = Vec::new();
                for j in 0..35 {
                    let k = test_key(j);
                    keys.push(lean_rt::prims::array::mk_array(&[k, bx(if j % 2 == 0 { 0 } else { 5 })]));
                    let proof = alloc_ctor(4, 2, 8);
                    ctor_set(proof, 0, mk_name(&format!("TrieTest.p{}", j % 7)));
                    ctor_set(proof, 1, bx(0));
                    *(ctor_scalar(proof, 2, 0) as *mut u64) = 0;
                    let v = alloc_ctor(0, 5, 6);
                    for (k, x) in [bx(0), bx(0), proof, bx(j), bx(0)].into_iter().enumerate() { ctor_set(v, k, x); }
                    std::ptr::write_bytes(ctor_scalar(v, 5, 0), 0, 6);
                    values.push(v);
                }
                for j in 0..120 {
                    // Revisit keys with equal proofs and fresh theorem records: insertion must replace in place.
                    let key = keys[j % keys.len()];
                    let v = values[j % values.len()];
                    let value = alloc_ctor(0, 5, 6);
                    std::ptr::copy_nonoverlapping((v as *const u8).add(8), (value as *mut u8).add(8), 46);
                    for k in 0..5 { inc(ctor_get(value, k)); }
                    ctor_set(value, 3, bx(j));
                    inc(value);
                    expected = rt.call(f, &[key as u64, value as u64, bx(0) as u64, expected as u64]).unwrap() as O;
                    actual = (insert_theorem::<_>().typed().imp)(rt, &[key as u64, value as u64, bx(0) as u64, actual as u64]).unwrap() as O;
                    same(actual, expected);
                    if j % 7 == 0 {
                        inc(actual);
                        inc(expected);
                        versions.push((actual, expected));
                    }
                }
                // `BEq SimpTheorem` uses alpha equivalence of proofs, ignoring binder names and annotations.
                for (name, bi) in [("x", 0), ("y", 1)] {
                    let proof = alloc_ctor(6, 3, 9);
                    let body = ctor_get(values[0], 2);
                    inc(body);
                    inc(body);
                    ctor_set(proof, 0, mk_name(name));
                    ctor_set(proof, 1, body);
                    ctor_set(proof, 2, body);
                    *(ctor_scalar(proof, 3, 0) as *mut u64) = 0;
                    *ctor_scalar(proof, 3, 8) = bi;
                    let value = copy_ctor(values[0]);
                    dec(ctor_get(value, 2));
                    ctor_set(value, 2, proof);
                    inc(value);
                    expected = rt.call(f, &[keys[0] as u64, value as u64, bx(0) as u64, expected as u64]).unwrap() as O;
                    actual = (insert_theorem::<_>().typed().imp)(rt, &[keys[0] as u64, value as u64, bx(0) as u64, actual as u64]).unwrap() as O;
                    same(actual, expected);
                }
                for (a, b) in versions { same(a, b); dec(a); dec(b); }
                for k in keys { dec(k); }
                for v in values { dec(v); }
                dec(actual);
                dec(expected);
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
