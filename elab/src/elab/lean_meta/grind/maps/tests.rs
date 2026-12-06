    use super::*;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn imported_theorem_arrays_match_lean_with_shadowing_erasure_and_shared_states() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let retrieve_fn = super::super::super::fun(rt, "Lean.Meta.Grind.TheoremsArray.retrieve?");
            let erased_fn = super::super::super::fun(rt, "Lean.Meta.Grind.TheoremsArray.isErased");
            for name in ["retrieve?", "isErased"] {
                for suffix in ["", "._redArg"] {
                    let f = super::super::super::fun(rt, &format!("Lean.Meta.Grind.TheoremsArray.{name}{suffix}"));
                    rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                    rt.fns[f as usize].host = false;
                }
            }
            unsafe {
                let empty = || {
                    let o = alloc_ctor(0, 1, 0);
                    ctor_set(o, 0, lean_rt::prims::array::mk_array(&[bx(2); 32])); o
                };
                let names: Vec<_> = (0..64).map(|i| lean_rt::images::mk_name(&format!("symbols.k{i}"))).collect();
                let origins: Vec<_> = names.iter().enumerate().map(|(i, &name)| {
                    let o = alloc_ctor((i % 4) as u8, if i % 4 == 2 { 2 } else { 1 }, 0);
                    inc(name); ctor_set(o, 0, name);
                    if i % 4 == 2 { ctor_set(o, 1, bx(0)); } o
                }).collect();
                let states: Vec<_> = (0..5).map(|branch| {
                    let (mut smap, mut erased) = (empty(), empty());
                    for (i, &name) in names.iter().enumerate().take(48) {
                        if i % 3 == branch % 3 { continue; }
                        let mut list = bx(0);
                        for value in [i, i + 64 * branch].into_iter().rev() {
                            let cons = alloc_ctor(1, 2, 0);
                            ctor_set(cons, 0, bx(value)); ctor_set(cons, 1, list); list = cons;
                        }
                        inc(name);
                        smap = phm::phm_insert::<Name, Any, _>(&mut Names, Obj::from_raw(smap).cast(), Names.hash(Ref::from_raw(name).cast()).unwrap(), 1, Obj::from_raw(name).cast(), Obj::from_raw(list)).map(Obj::into_raw).unwrap();
                        if i % 5 == branch {
                            let origin = origins[i]; inc(origin);
                            erased = phm::phm_insert::<GrindOrigin, Any, _>(&mut Origins, Obj::from_raw(erased).cast(), Origins.hash(Ref::from_raw(origin).cast()).unwrap(), 1, Obj::from_raw(origin).cast(), Obj::from_raw(bx(0))).map(Obj::into_raw).unwrap();
                        }
                    }
                    let state = alloc_ctor(0, 4, 0);
                    for (i, field) in [smap, empty(), erased, empty()].into_iter().enumerate() { ctor_set(state, i, field); }
                    state
                }).collect();
                let states = lean_rt::prims::array::mk_array(&states);
                for (i, &name) in names.iter().enumerate() {
                    let args = [bx(0) as u64, states as u64, name as u64];
                    let expected = rt.call_borrowing(retrieve_fn, &args).unwrap() as O;
                    inc(states); inc(name);
                    let actual = (retrieve::<Native>().typed().imp)(rt, &args).unwrap() as O;
                    assert!(same(expected, actual), "retrieval {i}");
                    if !is_scalar(actual) {
                        let updated = ctor_get(ctor_get(actual, 0), 1);
                        inc(updated); inc(name);
                        let again = (retrieve::<Native>().typed().imp)(rt, &[bx(0) as u64, updated as u64, name as u64]).unwrap() as O;
                        assert_eq!(again, bx(0));
                    }
                    dec(expected); dec(actual);
                    let args = [bx(0) as u64, states as u64, origins[i] as u64];
                    let expected = rt.call_borrowing(erased_fn, &args).unwrap();
                    assert_eq!((is_erased::<Native>().typed().imp)(rt, &args).unwrap(), expected, "erasure {i}");
                    inc(states); inc(origins[i]);
                    assert_eq!((is_erased_boxed::<Native>().typed().imp)(rt, &args).unwrap(), bx(expected as usize) as u64);
                }
                dec(states);
                for o in origins.into_iter().chain(names) { dec(o); }
            }
        }).unwrap().join().unwrap();
    }

    unsafe fn same(a: O, b: O) -> bool {
        unsafe {
            if a == b { return true; }
            if is_scalar(a) || is_scalar(b) || tag(a) != tag(b) { return false; }
            if tag(a) == ARRAY {
                array_size(a) == array_size(b) && (0..array_size(a)).all(|i| same(array_get(a, i), array_get(b, i)))
            } else {
                assert!(tag(a) <= MAX_CTOR_TAG);
                ctor_num_objs(a) == ctor_num_objs(b) && (0..ctor_num_objs(a)).all(|i| same(ctor_get(a, i), ctor_get(b, i)))
            }
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn origin_maps_preserve_lean_shape_replacement_and_shared_branches() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let fs = [(<lean_rt::overrides::GrindOriginInsertAddEntry as lean_rt::typed::Signature>::NAME, insert_add_entry::<Native>().typed()), (<lean_rt::overrides::GrindOriginInsertActivate as lean_rt::typed::Signature>::NAME, insert_activate::<Native>().typed())]
                .map(|(name, native)| (super::super::super::fun(rt, name), native));
            for (f, _) in fs { rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir; rt.fns[f as usize].host = false; }
            for (f, native) in fs {
                let empty = || unsafe {
                    let o = alloc_ctor(0, 1, 0);
                    ctor_set(o, 0, lean_rt::prims::array::mk_array(&[bx(2); 32]));
                    o
                };
                let (mut expected, mut actual) = (empty(), empty());
                let mut saved = Vec::new();
                for i in 0..640 {
                    let kind = (i % 4) as u8;
                    let name = lean_rt::images::mk_name(&format!("origin.key{}", (i * 23) % 193));
                    let key = unsafe {
                        let o = alloc_ctor(kind, if kind == 2 { 2 } else { 1 }, 0);
                        ctor_set(o, 0, name);
                        if kind == 2 { ctor_set(o, 1, bx(0)); }
                        o
                    };
                    let hash = Origins.hash(unsafe { Ref::from_raw(key).cast() }).unwrap();
                    inc(key);
                    expected = rt.call_ir(f, &[expected as u64, hash, 1, key as u64, bx(i) as u64]).unwrap() as O;
                    actual = (native.imp)(rt, &[actual as u64, hash, 1, key as u64, bx(i) as u64]).unwrap() as O;
                    unsafe { assert!(same(expected, actual), "insertion {i}"); }
                    if i % 19 == 0 { inc(expected); inc(actual); saved.push((expected, actual)); }
                    for &(e, a) in &saved { unsafe { assert!(same(e, a)); } }
                }
                for (e, a) in saved { dec(e); dec(a); }
                dec(expected); dec(actual);
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn theorem_indexes_match_lean_with_erased_origins_reactivation_and_shared_branches() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let empty = || unsafe {
                let o = alloc_ctor(0, 1, 0);
                ctor_set(o, 0, lean_rt::prims::array::mk_array(&[bx(2); 32])); o
            };
            let origin = |i: usize| unsafe {
                let kind = (i % 4) as u8;
                let o = alloc_ctor(kind, if kind == 2 { 2 } else { 1 }, 0);
                ctor_set(o, 0, lean_rt::images::mk_name(&format!("theorem.key{}", i % 193)));
                if kind == 2 { ctor_set(o, 1, bx(0)); } o
            };
            for (name, native) in [(<lean_rt::overrides::GrindTheoremsInsertAddEntry as lean_rt::typed::Signature>::NAME, theorem_insert_add_entry::<Native>().typed()), (<lean_rt::overrides::GrindTheoremsInsertActivate as lean_rt::typed::Signature>::NAME, theorem_insert_activate::<Native>().typed())] {
                let f = super::super::super::fun(rt, name);
                assert_eq!(rt.arity(f), Some(2));
                rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                rt.fns[f as usize].host = false;
                let mut erased = empty();
                for i in 0..193 {
                    let k = origin(i);
                    erased = unsafe { phm::phm_insert::<GrindOrigin, Any, _>(&mut Origins, Obj::from_raw(erased).cast(), Origins.hash(Ref::from_raw(k).cast()).unwrap(), 1, Obj::from_raw(k).cast(), Obj::from_raw(bx(0))).map(Obj::into_raw) }.unwrap();
                }
                let initial = unsafe {
                    let s = alloc_ctor(0, 4, 0);
                    for (i, value) in [empty(), empty(), erased, empty()].into_iter().enumerate() { ctor_set(s, i, value); } s
                };
                inc(initial);
                let (mut expected, mut actual) = (initial, initial);
                let mut saved = Vec::new();
                for i in 0..386 {
                    let theorem = unsafe {
                        let head = alloc_ctor(2, 1, 0);
                        ctor_set(head, 0, lean_rt::images::mk_name(&format!("symbol.key{}", i % 37)));
                        let symbols = alloc_ctor(1, 2, 0);
                        ctor_set(symbols, 0, head); ctor_set(symbols, 1, bx(0));
                        let thm = alloc_ctor(0, 8, 1);
                        for j in 0..8 { ctor_set(thm, j, bx(0)); }
                        ctor_set(thm, 0, lean_rt::prims::array::mk_array(&[]));
                        ctor_set(thm, 4, symbols); ctor_set(thm, 5, origin(i));
                        *ctor_scalar(thm, 8, 0) = 0; thm
                    };
                    let before = expected;
                    expected = rt.call_borrowing(f, &[before as u64, theorem as u64]).unwrap() as O;
                    dec(before);
                    let before = actual;
                    actual = (native.imp)(rt, &[before as u64, theorem as u64]).unwrap() as O;
                    unsafe { assert!(same(expected, actual), "{name}, insertion {i}"); }
                    if i % 23 == 0 { inc(expected); inc(actual); saved.push((expected, actual)); }
                    for &(a, b) in &saved { unsafe { assert!(same(a, b)); } }
                }
                for (a, b) in saved { dec(a); dec(b); }
                dec(expected); dec(actual);
            }
        }).unwrap().join().unwrap();
    }
