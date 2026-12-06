use super::*;

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn node_index_matches_ir_across_shared_goals() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| unsafe {
        type Native = crate::meta::Meta;
        use super::super::super as boundary;
        boundary::set_imports(&["Lean".into()]);
        let mut layer = boundary::Meta::<Native>::load().expect("meta image");
        let rt = &mut layer.rt;
        let reference = [
            "Lean.PersistentHashMap.insert._at_.Lean.Meta.Grind.registerParent.spec_0._redArg",
            "Lean.PersistentHashMap.find?._at_._private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.hashRoot.spec_0._redArg",
            "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.hashRoot",
            "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.hasSameRoot",
        ].map(|name| boundary::fun(rt, name));
        for f in reference {
            rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[f as usize].host = false;
        }
        let empty = alloc_ctor(0, 1, 0);
        ctor_set(empty, 0, lean_rt::prims::array::mk_array(&[bx(2); 32]));
        let mut maps = [empty, empty];
        inc(empty);
        // Each separately allocated variable has pointer identity even for repeated names.
        let exprs: Vec<_> = (0..64).map(|i| {
            let var = alloc_ctor(1, 1, 8);
            ctor_set(var, 0, lean_rt::images::mk_name(&format!("x{}", i % 5)));
            var
        }).collect();
        let mut versions = Vec::new();
        for i in 0..128 {
            let key = exprs[i % 62];
            let rep = exprs[(i / 3) % 11];
            let node = alloc_ctor(0, 3, 0);
            for (j, e) in [key, key, rep].into_iter().enumerate() {
                inc(e);
                ctor_set(node, j, e);
            }
            inc(key);
            inc(node);
            maps[0] = rt.call(reference[0], &[maps[0] as u64, key as u64, node as u64]).unwrap() as O;
            inc(key);
            maps[1] = (insert::<Native>().typed().imp)(rt, &[maps[1] as u64, key as u64, node as u64]).unwrap() as O;
            if i % 9 == 0 {
                for map in maps { inc(map); }
                versions.push(maps);
            }
        }
        versions.push(maps);
        for [expected, actual] in versions {
            for (i, &e) in exprs.iter().enumerate() {
                let lookup = rt.call_borrowing(reference[1], &[expected as u64, e as u64]).unwrap() as O;
                let value = if is_scalar(lookup) { None } else { Some(ctor_get(lookup, 0)) };
                assert_eq!(entry::<GrindENode>(Ref::from_raw(actual).cast(), Ref::from_raw(e).cast()).map(Ref::raw), value);
                dec(lookup);
                let hash = rt.call_borrowing(reference[2], &[expected as u64, e as u64]).unwrap();
                assert_eq!((hash_root::<Native>().typed().imp)(rt, &[actual as u64, e as u64]).unwrap(), hash);
                for &other in &[e, exprs[(i + 1) % exprs.len()], exprs[63]] {
                    let same = rt.call_borrowing(reference[3], &[expected as u64, e as u64, other as u64]).unwrap();
                    assert_eq!((same_root::<Native>().typed().imp)(rt, &[actual as u64, e as u64, other as u64]).unwrap(), same);
                }
            }
            dec(expected);
            dec(actual);
        }
        for e in exprs { dec(e); }
    }).unwrap().join().unwrap();
}
