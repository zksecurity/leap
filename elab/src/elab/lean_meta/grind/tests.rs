    use crate::elab::lean_meta::lend::Lend as _;
    use super::*;
    use super::super::env::State;

    unsafe fn same(a: O, b: O) {
        unsafe {
            if a == b { return; }
            assert!(!is_scalar(a) && !is_scalar(b));
            assert_eq!(tag(a), tag(b));
            if tag(a) == ARRAY {
                assert_eq!(array_size(a), array_size(b));
                for j in 0..array_size(a) { same(array_get(a, j), array_get(b, j)); }
            } else if tag(a) == CLOSURE {
                assert_eq!(closure_fun(a), closure_fun(b));
                assert_eq!(closure_arity(a), closure_arity(b));
                assert_eq!(closure_fixed(a), closure_fixed(b));
                for j in 0..closure_fixed(a) { same(*closure_args(a).add(j), *closure_args(b).add(j)); }
            } else if tag(a) == STRING {
                assert_eq!(str_bytes(a), str_bytes(b));
            } else {
                assert!(tag(a) <= MAX_CTOR_TAG);
                assert_eq!(ctor_num_objs(a), ctor_num_objs(b));
                for j in 0..ctor_num_objs(a) { same(ctor_get(a, j), ctor_get(b, j)); }
            }
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn annotation_predicates_match_lean_on_exact_partial_and_metadata_spines() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let names = ["isSimpMatchDiscrsOnly", "isPreMatchCond", "isMatchCond"];
            let callbacks: [[lean_rt::typed::Typed<H<Native>>; 2]; 3] = [
                [simp_match_discrs_only::<Native>().typed(), simp_match_discrs_only_boxed::<Native>().typed()],
                [pre_match_cond::<Native>().typed(), pre_match_cond_boxed::<Native>().typed()],
                [match_cond::<Native>().typed(), match_cond_boxed::<Native>().typed()],
            ];
            let functions = names.map(|name| ["", "._boxed"].map(|suffix|
                super::super::fun(rt, &format!("Lean.Meta.Grind.{name}{suffix}"))));
            let argument = super::super::env::State(rt.call(rt.host.hs.expr_ctor[0], &[bx(0) as u64]).unwrap() as O);
            for name in ["Lean.Grind.simpMatchDiscrsOnly", "Lean.Grind.PreMatchCond", "Lean.Grind.MatchCond",
                "Other.Grind.PreMatchCond", "Lean.Other.MatchCond", "Lean.Grind.PreMatchCond.child"] {
                let name = lean_rt::images::mk_name(name);
                let mut nodes = vec![super::super::env::State(rt.call(rt.host.hs.expr_ctor[4], &[name as u64, bx(0) as u64]).unwrap() as O)];
                for _ in 0..5 {
                    let head = nodes.last().unwrap().0;
                    nodes.push(super::super::env::State(rt.call_borrowing(rt.host.hs.expr_ctor[5], &[head as u64, argument.0 as u64]).unwrap() as O));
                }
                for node in nodes {
                    let metadata = super::super::env::State(rt.call_borrowing(rt.host.hs.expr_ctor[10], &[bx(0) as u64, node.0 as u64]).unwrap() as O);
                    for input in [node.0, metadata.0] {
                        for i in 0..3 { for j in 0..2 {
                            let f = functions[i][j];
                            if !rt.fns[f as usize].head.as_ref().unwrap().params[0].borrow { inc(input); }
                            let expected = rt.call_ir(f, &[input as u64]).unwrap();
                            let callback = callbacks[i][j];
                            if callback.sig.params[0] == lean_rt::typed::Pass::Owned { inc(input); }
                            assert_eq!((callback.imp)(rt, &[input as u64]).unwrap(), expected, "{}", names[i]);
                        } }
                    }
                }
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn argument_spine_matching_preserves_choices_and_reference_counts() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let f = super::super::fun(rt, "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.matchArgs?");
            let dontcare = lean_rt::images::mk_name("[grind_dontcare]");
            let dontcare = rt.call(rt.host.hs.expr_ctor[4], &[dontcare as u64, bx(0) as u64]).unwrap() as O;
            let choice = unsafe { alloc_ctor(0, 4, 0) };
            unsafe { for i in 0..4 { ctor_set(choice, i, bx(0)); } }
            let mut pattern = dontcare;
            inc(pattern);
            let mut term = rt.call(rt.host.hs.expr_ctor[3], &[bx(0) as u64]).unwrap() as O;
            for _ in 0..64 {
                let mut args = vec![bx(0) as u64; rt.arity(f).unwrap()];
                args[0] = choice as u64; args[1] = pattern as u64; args[2] = term as u64;
                let actual = rt.call_borrowing(f, &args).unwrap() as O;
                for (p, &arg) in rt.fns[f as usize].head.as_ref().unwrap().params.iter().zip(&args) {
                    if p.ty.is_obj() && !p.borrow { inc(arg as O); }
                }
                let expected = rt.call_ir(f, &args).unwrap() as O;
                unsafe {
                    assert_eq!(tag(actual), 0); assert_eq!(tag(expected), 0);
                    assert_eq!(ctor_get(ctor_get(actual, 0), 0), choice);
                    assert_eq!(ctor_get(ctor_get(expected, 0), 0), choice);
                }
                dec(actual); dec(expected);
                unsafe { assert_eq!(ref_count(choice), 1); }
                inc(dontcare);
                pattern = rt.call(rt.host.hs.expr_ctor[5], &[pattern as u64, dontcare as u64]).unwrap() as O;
                inc(dontcare);
                term = rt.call(rt.host.hs.expr_ctor[5], &[term as u64, dontcare as u64]).unwrap() as O;
            }
            dec(pattern); dec(term); dec(dontcare); dec(choice);
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn completed_simprocs_match_lean_and_follow_environment_inputs() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let f = super::super::fun(rt, "Lean.Meta.Grind.getSimprocs._redArg");
            let env_root = super::super::env::environment(rt, crate::name::Name::ANON).unwrap();
            let env = env_root.0;
            let options = rt.call(rt.host.fns.options_empty, &[]).unwrap() as O;
            unsafe {
                let state = alloc_ctor(0, 9, 0);
                for i in 0..9 { ctor_set(state, i, bx(0)); }
                inc(env); ctor_set(state, 0, env);
                let core_state = alloc_cell(REF, state, bx(0));
                let cold = alloc_ctor(0, 12, 0);
                for i in 0..12 { ctor_set(cold, i, bx(0)); }
                ctor_set(cold, 2, options); ctor_set(cold, 3, bx(1000));
                let ctx = alloc_ctor(0, 3, 2);
                ctor_set(ctx, 0, cold); ctor_set(ctx, 1, bx(0)); ctor_set(ctx, 2, bx(0));
                let args = [ctx as u64, core_state as u64, 0];
                let expected = rt.call_ir(f, &args).unwrap() as O;
                assert_eq!(tag(expected), 0);
                let first = rt.call_borrowing(f, &args).unwrap() as O;
                same(expected, first);
                let repeated = rt.call_borrowing(f, &args).unwrap() as O;
                assert_eq!(ctor_get(first, 0), ctor_get(repeated, 0));
                dec(repeated);
                rt.host.hs.end_declaration();
                rt.host.exts.end_declaration();
                let repeated = rt.call_borrowing(f, &args).unwrap() as O;
                assert_eq!(ctor_get(first, 0), ctor_get(repeated, 0));
                dec(repeated);
                let mut previous = first;
                for change in 0..4 {
                    match change {
                        0 => { let old = ctor_get(cold, 2); ctor_set(cold, 2, copy_ctor(old)); dec(old); }
                        1 => { let old = ctor_get(state, 0); ctor_set(state, 0, copy_ctor(old)); dec(old); }
                        2 => {
                            let helper = super::super::fun(rt, "Lean.Meta.Simp.builtinSimprocDeclsRef");
                            let cell = rt.call(helper, &[]).unwrap() as O;
                            let old = *cell_val(cell); *cell_val(cell) = copy_ctor(old); dec(old);
                        }
                        _ => {
                            let old = rt.host.grind_simprocs.last.as_ref().unwrap().declarations.borrow().raw();
                            let copy = copy_ctor(old); mark_persistent(copy);
                            let idx = *rt.host.exts.base.iter().find(|(_, value)| value.0 == old).unwrap().0;
                            rt.host.exts.base.insert(idx, State(copy));
                        }
                    }
                    let next = rt.call_borrowing(f, &args).unwrap() as O;
                    same(expected, next);
                    if change == 1 { assert_eq!(ctor_get(previous, 0), ctor_get(next, 0), "identical constant bindings"); }
                    else { assert_ne!(ctor_get(previous, 0), ctor_get(next, 0), "input {change}"); }
                    let repeated = rt.call_borrowing(f, &args).unwrap() as O;
                    assert_eq!(ctor_get(next, 0), ctor_get(repeated, 0));
                    dec(repeated); dec(previous); previous = next;
                }
                let read = rt.host.grind_simprocs.last.as_ref().unwrap().constants.iter().find(|read| read.value.is_none()).expect("builtin simproc without a native declaration").name.clone();
                let name = super::super::syntax::native_name(&mut rt.host, read.borrow().raw());
                let ty = rt.elab().m.st.prop();
                rt.elab().m.add_const(crate::env::Const { name, lparams: vec![], ty, kind: crate::env::Kind::Axiom, unsafe_: false }, crate::modules::Exported::AsIs);
                super::super::env::added_constants(rt, &[name], core_state);
                let next = rt.call_borrowing(f, &args).unwrap() as O;
                same(expected, next);
                assert_ne!(ctor_get(previous, 0), ctor_get(next, 0), "a queried constant binding changed");
                dec(previous); previous = next;
                let state = *cell_val(core_state);
                let recent = ctor_get(state, 0);
                inc(env); ctor_set(state, 0, env); dec(recent);
                let next = rt.call_borrowing(f, &args).unwrap() as O;
                same(expected, next);
                assert_ne!(ctor_get(previous, 0), ctor_get(next, 0), "the environment hides the new binding");
                dec(previous); previous = next;
                rt.host.grind_simprocs.clear();
                dec(previous); dec(expected); dec(ctx); dec(core_state);
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn parent_registration_preserves_lean_maps_lists_and_shared_goals() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let f = super::super::fun(rt, "Lean.Meta.Grind.registerParent._redArg");
            rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[f as usize].host = false;
            let init = super::super::fun(rt, "Lean.Meta.Grind.instInhabitedGoal");
            let goal = rt.call(init, &[]).unwrap() as O;
            unsafe {
                inc(goal);
                let expected = alloc_cell(REF, goal, bx(0));
                let actual = alloc_cell(REF, goal, bx(0));
                let mut pool = Vec::new();
                for i in 0..64 {
                    let name = lean_rt::images::mk_name(&format!("Parents.x{}", i % 17));
                    pool.push(rt.call(rt.host.hs.expr_ctor[1], &[name as u64]).unwrap() as O);
                }
                let mut versions = Vec::new();
                for i in 0..800 {
                    let parent = pool[(i * 7 + i / 13) % pool.len()];
                    let child = pool[(i * 11 + i / 7) % pool.len()];
                    let result = rt.call_borrowing(f, &[parent as u64, child as u64, expected as u64, 0]).unwrap() as O;
                    dec(result);
                    inc(parent); inc(child);
                    let result = (register_parent::<Native>().typed().imp)(rt, &[parent as u64, child as u64, actual as u64, 0]).unwrap() as O;
                    dec(result);
                    same(*cell_val(expected), *cell_val(actual));
                    if i % 31 == 0 {
                        let (a, b) = (*cell_val(expected), *cell_val(actual));
                        inc(a); inc(b); versions.push((a, b));
                    }
                }
                for (a, b) in versions { same(a, b); dec(a); dec(b); }
                for p in pool { dec(p); }
                dec(actual); dec(expected);
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
