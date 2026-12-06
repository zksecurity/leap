use super::*;
use lean_rt::interp::Own;

unsafe fn unique(o: O) -> O {
    unsafe { if is_exclusive(o) { o } else { let copy = copy_ctor(o); dec(o); copy } }
}

const E_NODE_MAP: usize = 1;
const PARENTS: usize = 3;
const EMATCH: usize = 12;
const NODE_TIME: usize = 9;

// Use the missing expression as the exception payload to observe the order of a failed walk.
fn lookup<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    unsafe {
        let state = ctor_get(a[0] as O, 0);
        let key = a[1] as O;
        let entry = nodes::entry::<lean::GrindENode>(Ref::from_raw(ctor_get(state, E_NODE_MAP)).cast(), Ref::from_raw(key).cast());
        let payload = entry.map_or(key, Ref::raw);
        let result = alloc_ctor(u8::from(entry.is_none()), 1, 0);
        inc(payload);
        ctor_set(result, 0, payload);
        Ok(result as u64)
    }
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn modification_times_match_ir_on_shared_cyclic_parent_lists() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| unsafe {
        type Native = crate::meta::Meta;
        use super::super::super as boundary;
        boundary::set_imports(&["Lean".into()]);
        let mut layer = boundary::Meta::<Native>::load().expect("meta image");
        let rt = &mut layer.rt;
        let visit = boundary::fun(rt, "_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.updateMT");
        rt.fns[visit as usize].kind = lean_rt::interp::Kind::Ir;
        rt.fns[visit as usize].host = false;

        let get = boundary::fun(rt, "Lean.Meta.Grind.Goal.getENode");
        rt.fns[get as usize].kind = lean_rt::interp::Kind::Prim(lookup, Own::Borrow);
        let init_goal = boundary::fun(rt, "Lean.Meta.Grind.instInhabitedGoal");
        let init_node = boundary::fun(rt, "Lean.Meta.Grind.instInhabitedENode");
        let prototype = rt.call(init_node, &[]).unwrap() as O;
        let insert = |map, key: O, value| {
            inc(key);
            nodes::insert_entry(Obj::from_raw(map).cast(), Obj::from_raw(key).cast(), Obj::from_raw(value).cast()).into_raw()
        };
        let keys: Vec<_> = (0..30).map(|i| {
            let var = alloc_ctor(1, 1, 8);
            ctor_set(var, 0, lean_rt::images::mk_name(&format!("Timestamps.x{i}")));
            var
        }).collect();
        for (time, incomplete) in [(bx(0), false), (bx(3), false), (lean_rt::prims::num::mk_nat_u64(u64::MAX), false), (bx(3), true)] {
            let original = unique(rt.call(init_goal, &[]).unwrap() as O);
            let state = unique(ctor_get(original, 0));
            ctor_set(original, 0, state);
            let mut nodes = ctor_get(state, E_NODE_MAP);
            let mut parents = ctor_get(state, PARENTS);
            for (i, &key) in keys.iter().enumerate() {
                let node = copy_ctor(prototype);
                for field in 0..4 {
                    dec(ctor_get(node, field));
                    inc(key);
                    ctor_set(node, field, key);
                }
                dec(ctor_get(node, NODE_TIME));
                ctor_set(node, NODE_TIME, bx(i % 5));
                if incomplete && matches!(i, 2 | 7) { dec(node); }
                else { nodes = insert(nodes, key, node); }
                let mut list = bx(0);
                for j in [i + 1, i + 3, i + 1, 2 * i] {
                    let cons = alloc_ctor(1, 2, 0);
                    let parent = keys[j % keys.len()];
                    inc(parent);
                    ctor_set(cons, 0, parent);
                    ctor_set(cons, 1, list);
                    list = cons;
                }
                parents = insert(parents, key, list);
            }
            ctor_set(state, E_NODE_MAP, nodes);
            ctor_set(state, PARENTS, parents);
            let ematch = unique(ctor_get(state, EMATCH));
            ctor_set(state, EMATCH, ematch);
            dec(ctor_get(ematch, 1));
            ctor_set(ematch, 1, time);
            inc(original);
            inc(original);
            let [actual, expected] = std::array::from_fn(|_| alloc_cell(REF, original, bx(0)));
            let mut failures = 0;
            for &root in &keys {
                let mut args = [bx(0) as u64; 12];
                args[0] = root as u64;
                args[1] = expected as u64;
                args[11] = 0;
                let reference = rt.call_borrowing(visit, &args).unwrap() as O;
                args[1] = actual as u64;
                let result = (update::<Native>().typed().imp)(rt, &args).unwrap() as O;
                assert_eq!(tag(result), tag(reference));
                assert_eq!(ctor_get(result, 0), ctor_get(reference, 0));
                failures += usize::from(tag(result) != 0);
                dec(reference);
                dec(result);
                for (i, &key) in keys.iter().enumerate() {
                    let stamp = |goal| nodes::entry::<lean::GrindENode>(Ref::from_raw(ctor_get(ctor_get(goal, 0), E_NODE_MAP)).cast(), Ref::from_raw(key).cast()).map(|node| node.mt().raw());
                    assert_eq!(stamp(*cell_val(actual)), stamp(*cell_val(expected)));
                    assert_eq!(stamp(original), (!(incomplete && matches!(i, 2 | 7))).then(|| bx(i % 5)));
                }
            }
            assert_eq!(failures > 0, incomplete);
            dec(actual);
            dec(expected);
            dec(original);
        }
        dec(prototype);
        for key in keys { dec(key); }
    }).unwrap().join().unwrap();
}
