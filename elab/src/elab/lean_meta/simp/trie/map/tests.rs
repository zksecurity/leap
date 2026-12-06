    use super::*;
    use lean_rt::obj::*;

    unsafe fn one(cell: O, kind: u8, value: O) -> O {
        unsafe {
            let cell = if is_scalar(cell) { alloc_ctor(kind, 1, 0) } else { cell };
            ctor_set(cell, 0, value);
            cell
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn instance_insertion_matches_lean_with_erasure_collisions_and_saved_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let f = rt.find_str("Lean.Meta.addInstanceEntry").unwrap();
            rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[f as usize].host = false;
            let init = rt.find_str("Lean.Meta.instInhabitedInstances").unwrap();
            let erase_fn = rt.find_str("Lean.Meta.Instances.eraseCore").unwrap();
            unsafe {
                let mut expected = rt.call(init, &[]).unwrap() as O;
                inc(expected);
                let mut actual = expected;
                let names: Vec<_> = (0..80).map(|j| {
                    let name = mk_name(&format!("InstanceTest.n{j}"));
                    if j < 30 { *(ctor_scalar(name, 2, 0) as *mut u64) = 42; }
                    name
                }).collect();
                let keys: Vec<_> = (0..35).map(|j| lean_rt::prims::array::mk_array(&[super::super::tests::test_key(j), bx(j % 2)])).collect();
                let mut saved = Vec::new();
                for j in 0..500 {
                    let name = names[(j / 2) % names.len()];
                    if j % 7 == 0 {
                        let out = rt.call_borrowing(erase_fn, &[expected as u64, name as u64]).unwrap() as O;
                        dec(expected); expected = out;
                        let out = rt.call_borrowing(erase_fn, &[actual as u64, name as u64]).unwrap() as O;
                        dec(actual); actual = out;
                    }
                    let global = if j % 3 == 0 { bx(0) } else { inc(name); one(bx(0), 1, name) };
                    let value = alloc_ctor(4, 2, 8);
                    ctor_set(value, 0, names[j % names.len()]); inc(names[j % names.len()]);
                    ctor_set(value, 1, bx(0));
                    *(ctor_scalar(value, 2, 0) as *mut u64) = 0;
                    let entry = alloc_ctor(0, 5, 1);
                    let keys = keys[j % keys.len()]; inc(keys);
                    for (i, o) in [keys, value, bx(j), global, lean_rt::prims::array::mk_array(&[bx(j % 2)])].into_iter().enumerate() { ctor_set(entry, i, o); }
                    *ctor_scalar(entry, 5, 0) = (j % 3) as u8;
                    inc(entry);
                    expected = rt.call(f, &[expected as u64, entry as u64]).unwrap() as O;
                    actual = (add_instance::<_>().typed().imp)(rt, &[actual as u64, entry as u64]).unwrap() as O;
                    objects_same(expected, actual);
                    if j % 53 == 0 { inc(expected); inc(actual); saved.push((expected, actual)); }
                    for &(a, b) in &saved { objects_same(a, b); }
                }
                for (a, b) in saved { dec(a); dec(b); }
                dec(expected); dec(actual);
                for name in names { dec(name); }
                for key in keys { dec(key); }
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn simp_entry_unfold_maps_match_lean_with_collisions_and_saved_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let f = rt.find_str("Lean.Meta.SimpTheorems.addSimpEntry").unwrap();
            rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[f as usize].host = false;
            let default = rt.find_str("Lean.Meta.instInhabitedSimpTheorems").unwrap();
            unsafe {
                let mut expected = rt.call(default, &[]).unwrap() as O;
                inc(expected);
                let mut actual = expected;
                let names: Vec<_> = (0..48).map(|i| {
                    let name = mk_name(&format!("SimpEntryTest.n{i}"));
                    if i < 16 { *(ctor_scalar(name, 2, 0) as *mut u64) = 42; }
                    name
                }).collect();
                let mut saved = Vec::new();
                for i in 0..200 {
                    if i % 13 == 0 { inc(expected); inc(actual); saved.push((expected, actual)); }
                    let kind = 1 + (i / 3) % 2;
                    let entry = alloc_ctor(kind as u8, kind, 0);
                    let name = names[i % names.len()]; inc(name);
                    ctor_set(entry, 0, name);
                    if kind == 2 {
                        let eqn = names[(i + 7) % names.len()]; inc(eqn);
                        ctor_set(entry, 1, lean_rt::prims::array::mk_array(&[eqn]));
                    }
                    inc(entry);
                    expected = rt.call(f, &[expected as u64, entry as u64]).unwrap() as O;
                    actual = (add_entry::<_>().typed().imp)(rt, &[actual as u64, entry as u64]).unwrap() as O;
                    objects_same(actual, expected);
                    for &(a, e) in &saved { objects_same(a, e); }
                }
                dec(actual); dec(expected);
                for (a, e) in saved { dec(a); dec(e); }
                for name in names { dec(name); }
            }
        }).unwrap().join().unwrap();
    }
    use lean_rt::images::mk_name;

    unsafe fn same(a: O, b: O) {
        unsafe {
            assert_eq!(tag(a), tag(b));
            if tag(a) == 1 {
                let (ak, bk, av, bv) = (ctor_get(a, 0), ctor_get(b, 0), ctor_get(a, 1), ctor_get(b, 1));
                assert_eq!(array_size(ak), array_size(bk));
                for j in 0..array_size(ak) {
                    assert_eq!(array_get(ak, j), array_get(bk, j));
                    super::super::tests::same(array_get(av, j), array_get(bv, j));
                }
            } else {
                let (a, b) = (ctor_get(a, 0), ctor_get(b, 0));
                assert_eq!(array_size(a), array_size(b));
                for j in 0..array_size(a) {
                    let (a, b) = (array_get(a, j), array_get(b, j));
                    if is_scalar(a) || is_scalar(b) { assert_eq!(a, b); continue; }
                    assert_eq!(tag(a), tag(b));
                    if tag(a) == 1 { same(ctor_get(a, 0), ctor_get(b, 0)); }
                    else {
                        assert_eq!(ctor_get(a, 0), ctor_get(b, 0));
                        super::super::tests::same(ctor_get(a, 1), ctor_get(b, 1));
                    }
                }
            }
        }
    }

    unsafe fn objects_same(a: O, b: O) {
        unsafe {
            if a == b { return; }
            assert!(!is_scalar(a) && !is_scalar(b));
            assert_eq!(tag(a), tag(b));
            if tag(a) == ARRAY {
                assert_eq!(array_size(a), array_size(b));
                for j in 0..array_size(a) { objects_same(array_get(a, j), array_get(b, j)); }
            } else if tag(a) == STRING { assert_eq!(str_bytes(a), str_bytes(b)); }
            else if tag(a) == MPZ { assert_eq!(mpz_value(a), mpz_value(b)); }
            else {
                assert!(tag(a) <= MAX_CTOR_TAG);
                assert_eq!(ctor_num_objs(a), ctor_num_objs(b));
                for j in 0..ctor_num_objs(a) { objects_same(ctor_get(a, j), ctor_get(b, j)); }
                if tag(a) == 0 && ctor_num_objs(a) == 5 {
                    let bytes = if tag(ctor_get(a, 1)) == ARRAY { 6 } else { 1 };
                    assert_eq!(std::slice::from_raw_parts(ctor_scalar(a, 5, 0), bytes), std::slice::from_raw_parts(ctor_scalar(b, 5, 0), bytes));
                }
            }
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn simproc_insertion_equals_lean_with_erasure_collisions_and_shared_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let f = rt.find(mk_name("Lean.Meta.Simp.Simprocs.addCore")).unwrap();
            rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[f as usize].host = false;
            let init = rt.find(mk_name("Lean.Meta.Simp.instInhabitedSimprocs")).unwrap();
            let erase_fn = rt.find(mk_name("Lean.Meta.Simp.Simprocs.erase")).unwrap();
            unsafe {
                let mut expected = rt.call(init, &[]).unwrap() as O;
                inc(expected);
                let mut actual = expected;
                let names: Vec<_> = (0..80).map(|j| {
                    let n = mk_name(&format!("SimprocTest.n{j}"));
                    if j < 30 { *(ctor_scalar(n, 2, 0) as *mut u64) = 42; }
                    n
                }).collect();
                let keys: Vec<_> = (0..35).map(|j| lean_rt::prims::array::mk_array(&[super::super::tests::test_key(j), bx(j % 2)])).collect();
                let mut versions = Vec::new();
                for j in 0..500 {
                    let name = names[j % names.len()];
                    if j % 7 == 0 {
                        let out = rt.call_borrowing(erase_fn, &[expected as u64, name as u64]).unwrap() as O;
                        dec(expected); expected = out;
                        let out = rt.call_borrowing(erase_fn, &[actual as u64, name as u64]).unwrap() as O;
                        dec(actual); actual = out;
                    }
                    let ks = keys[j % keys.len()];
                    let proc = one(bx(0), (j % 2) as u8, alloc_closure(j % 5, 2, 0));
                    let args = [expected as u64, ks as u64, name as u64, (j % 2) as u64, proc as u64];
                    expected = rt.call_borrowing(f, &args).unwrap() as O;
                    dec(args[0] as O);
                    for o in [ks, name, proc] { inc(o); }
                    actual = (add_simproc::<_>().typed().imp)(rt, &[actual as u64, ks as u64, name as u64, (j % 2) as u64, proc as u64]).unwrap() as O;
                    objects_same(expected, actual);
                    if j % 53 == 0 { inc(expected); inc(actual); versions.push((expected, actual)); }
                    dec(proc);
                }
                for (a, b) in versions { objects_same(a, b); dec(a); dec(b); }
                for k in keys { dec(k); }
                for n in names { dec(n); }
                dec(expected); dec(actual);
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn simp_theorem_insertion_equals_lean_including_converse_erasure() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let f = rt.find(mk_name("Lean.Meta.SimpTheorems.addSimpTheorem")).unwrap();
            rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[f as usize].host = false;
            let default = rt.find(mk_name("Lean.Meta.instInhabitedSimpTheorems")).unwrap();
            let hash = rt.find(mk_name("Lean.Meta.DiscrTree.Key.hash")).unwrap();
            unsafe {
                let mut a = rt.call(default, &[]).unwrap() as O;
                inc(a);
                let mut b = a;
                let mut versions = Vec::new();
                let mut names = Vec::new();
                for j in 0..80 {
                    let n = mk_name(&format!("TheoremTest.n{j}"));
                    if j < 15 { *(ctor_scalar(n, 2, 0) as *mut u64) = 42; }
                    names.push(n);
                }
                let keys: Vec<_> = (0..35).map(|j| lean_rt::prims::array::mk_array(&[super::super::tests::test_key(j), bx(j % 2)])).collect();
                for (j, &ks) in keys.iter().enumerate() {
                    let k = array_get(ks, 0);
                    assert_eq!(DiscrKeyKey::hash_key(Ref::from_raw(k).cast()), rt.call_borrowing(hash, &[k as u64]).unwrap(), "key {j}");
                }
                for j in 0..500 {
                    let kind = (j / 80) % 4;
                    let origin = alloc_ctor(kind as u8, if kind == 2 { 2 } else { 1 }, if kind == 0 { 2 } else { 0 });
                    let name = names[(j / 2) % 80];
                    inc(name);
                    ctor_set(origin, 0, name);
                    if kind == 0 {
                        *ctor_scalar(origin, 1, 0) = (j / 2 % 2) as u8;
                        *ctor_scalar(origin, 1, 1) = (j % 2) as u8;
                    }
                    if kind == 2 { ctor_set(origin, 1, bx(0)); }
                    let proof = alloc_ctor(4, 2, 8);
                    ctor_set(proof, 0, mk_name(&format!("TheoremTest.proof{}", j % 3)));
                    ctor_set(proof, 1, bx(0));
                    let theorem = alloc_ctor(0, 5, 6);
                    let ks = keys[j % keys.len()];
                    inc(ks);
                    for (i, o) in [ks, lean_rt::prims::array::mk_array(&[]), proof, bx(j), origin].into_iter().enumerate() { ctor_set(theorem, i, o); }
                    *ctor_scalar(theorem, 5, 0) = (j % 2) as u8;
                    inc(theorem);
                    a = rt.call(f, &[a as u64, theorem as u64]).unwrap() as O;
                    let entry = alloc_ctor(0, 1, 0);
                    ctor_set(entry, 0, theorem);
                    b = (add_entry::<_>().typed().imp)(rt, &[b as u64, entry as u64]).unwrap() as O;
                    objects_same(a, b);
                    for field in [2, 4] {
                        let (mut av, mut bv) = (Vec::new(), Vec::new());
                        super::super::super::super::phm::phm_all::<Any, Any>(Ref::from_raw(ctor_get(a, field)).cast(), &mut av);
                        super::super::super::super::phm::phm_all::<Any, Any>(Ref::from_raw(ctor_get(b, field)).cast(), &mut bv);
                        assert_eq!(av.len(), bv.len());
                        for ((a, _), (b, _)) in av.into_iter().zip(bv) {
                            let (a, b) = (a.raw(), b.raw());
                            assert_eq!(tag(a), tag(b));
                            if tag(a) == 0 {
                                assert_eq!(*ctor_scalar(a, 1, 0), *ctor_scalar(b, 1, 0));
                                assert_eq!(*ctor_scalar(a, 1, 1), *ctor_scalar(b, 1, 1));
                            }
                        }
                    }
                    if j % 57 == 0 { inc(a); inc(b); versions.push((a, b)); }
                }
                for (a, b) in versions { objects_same(a, b); dec(a); dec(b); }
                for ks in keys { dec(ks); }
                for n in names { dec(n); }
                dec(a);
                dec(b);
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn trie_root_alter_equals_lean_with_collisions_replacement_and_shared_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::super::Meta::<Native>::load().expect("meta image");
            let mut e = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut e);
            let rt = &mut layer.rt;
            for (simproc, instance) in [(false, false), (true, false), (false, true)] {
                let alter_name = if instance { <lean_rt::overrides::DiscrTreeAlterInstance as lean_rt::typed::Signature>::NAME } else if simproc { <lean_rt::overrides::DiscrTreeAlterSimproc as lean_rt::typed::Signature>::NAME } else { <lean_rt::overrides::DiscrTreeAlterSimpTheorem as lean_rt::typed::Signature>::NAME };
                let insert_name = if instance { <lean_rt::overrides::DiscrTreeInsertAuxInstance as lean_rt::typed::Signature>::NAME } else if simproc { <lean_rt::overrides::DiscrTreeInsertAuxSimproc as lean_rt::typed::Signature>::NAME } else { <lean_rt::overrides::DiscrTreeInsertAuxSimpTheorem as lean_rt::typed::Signature>::NAME };
                let insert = rt.fns.iter().position(|f| f.name.to_string() == insert_name).unwrap();
                rt.fns[insert].kind = lean_rt::interp::Kind::Ir;
                rt.fns[insert].host = false;
                let f = rt.fns.iter().position(|f| f.name.to_string() == alter_name).unwrap() as u32;
                rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                rt.fns[f as usize].host = false;
                let hash = rt.find(mk_name("Lean.Meta.DiscrTree.Key.hash")).unwrap();
                unsafe {
                    let mut keys = Vec::new();
                    for j in 0..350 {
                        let key = alloc_ctor(4, 2, 0);
                        let name = mk_name(&format!("MapTest.n{j}"));
                        // Exact full-hash collisions exercise maxDepth, as well as ordinary root collisions.
                        if j < 30 { *(ctor_scalar(name, 2, 0) as *mut u64) = 42; }
                        ctor_set(key, 0, name);
                        ctor_set(key, 1, bx(0));
                        keys.push(lean_rt::prims::array::mk_array(&[key, bx(j % 2)]));
                    }
                    for j in 0..35 {
                        keys.push(lean_rt::prims::array::mk_array(&[super::super::tests::test_key(j), bx(0)]));
                    }
                    let mut a = one(bx(0), 0, lean_rt::prims::array::mk_array(&[bx(2); 32]));
                    let mut b = one(bx(0), 0, lean_rt::prims::array::mk_array(&[bx(2); 32]));
                    let mut versions = Vec::new();
                    for j in 0..1500 {
                        let ks = keys[j % keys.len()];
                        let k = array_get(ks, 0);
                        let h = rt.call_borrowing(hash, &[k as u64]).unwrap();
                        let proof = alloc_ctor(4, 2, 8);
                        ctor_set(proof, 0, mk_name(&format!("MapTest.p{}", j % 3)));
                        ctor_set(proof, 1, bx(0));
                        *(ctor_scalar(proof, 2, 0) as *mut u64) = 0;
                        let v = if instance {
                            let value = alloc_ctor(0, 5, 1);
                            inc(ks);
                            for (i, x) in [ks, proof, bx(j), bx(0), lean_rt::prims::array::mk_array(&[])].into_iter().enumerate() { ctor_set(value, i, x); }
                            *ctor_scalar(value, 5, 0) = (j % 3) as u8;
                            value
                        } else if simproc {
                            dec(proof);
                            let entry = alloc_ctor(0, 2, 1);
                            ctor_set(entry, 0, mk_name(&format!("MapTest.proc{}", j % 3)));
                            inc(ks); ctor_set(entry, 1, ks);
                            *ctor_scalar(entry, 2, 0) = (j % 2) as u8;
                            let value = alloc_ctor(0, 2, 0);
                            ctor_set(value, 0, entry); ctor_set(value, 1, bx(j));
                            value
                        } else {
                            let value = alloc_ctor(0, 5, 6);
                            for (i, x) in [bx(0), bx(0), proof, bx(j), bx(0)].into_iter().enumerate() { ctor_set(value, i, x); }
                            std::ptr::write_bytes(ctor_scalar(value, 5, 0), 0, 6);
                            value
                        };
                        inc(v);
                        inc(k);
                        a = rt.call(f, &[ks as u64, v as u64, a as u64, h, 1, k as u64]).unwrap() as O;
                        inc(k);
                        let native = if instance { alter_instance::<Native>().typed().imp } else if simproc { alter_simproc::<Native>().typed().imp } else { alter_theorem::<Native>().typed().imp };
                        b = native(rt, &[ks as u64, v as u64, b as u64, h, 1, k as u64]).unwrap() as O;
                        same(a, b);
                        if j % 71 == 0 { inc(a); inc(b); versions.push((a, b)); }
                    }
                    for (a, b) in versions { same(a, b); dec(a); dec(b); }
                    dec(a);
                    dec(b);
                    for ks in keys { dec(ks); }
                }
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
