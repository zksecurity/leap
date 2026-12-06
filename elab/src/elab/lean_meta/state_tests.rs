use super::*;
use lean_rt::typed::Value;
use crate::elab::Elab;
use crate::env::{Env, Store};
use crate::info::Info;

/// The one declaration of context `m`.
/// The object `o` of the test, borrowed, as the Lean type its use names.
fn typed_ref<'a, T>(o: O) -> Ref<'a, T> {
    // SAFETY: each test object is of the type its use names, and the test holds it while the reference is used.
    unsafe { Ref::from_raw(o).cast() }
}

fn declaration(m: Ref<'_, lean::MetavarContext>) -> Ref<'_, lean::MetavarDecl> {
    let mut entries = Vec::new();
    super::super::phm::phm_all(m.decls(), &mut entries);
    assert_eq!(entries.len(), 1);
    entries[0].1
}

/// Synchronize the engine with context `m`.
fn sync_to<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Ref<'_, lean::MetavarContext>) -> R<()> {
    sync(rt, m.raw())
}

/// `m` with declaration `decl` under `name`, inserted by Lean's `PersistentHashMap.insert`.
fn with_decl<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Ref<'_, lean::MetavarContext>, name: O, decl: Obj<lean::MetavarDecl>) -> Obj<lean::MetavarContext> {
    let f = rt.host.sync.f;
    let (beq, hash) = (call(rt, f.beq_mvar, &[]).unwrap(), call(rt, f.hash_mvar, &[]).unwrap());
    let map = call(rt, f.phm_insert, &[bx(0) as u64, bx(0) as u64, beq as u64, hash as u64, m.decls().to_owned().into_raw() as u64, name as u64, decl.into_raw() as u64]).unwrap();
    let mut m = m.to_owned().into_mut();
    // SAFETY: `PersistentHashMap.insert`'s owned map.
    m.set_decls(unsafe { Obj::from_raw(map).cast() });
    m.into_obj()
}

#[test]
fn context_maps_release_each_owned_reference_at_declaration_end() {
    use lean_rt::view::Opt;
    let mut sync = Sync::<crate::meta::Meta>::new(Fns::default());
    // A `LocalContext` with one declaration slot, in its `decls` array's tail.
    let x = Obj::<lean::Name>::of_str("x");
    let decl = Obj::<lean::LocalDecl>::cdecl(Obj::small(0), x.clone(), x, Obj::<lean::Expr>::bvar_impl(0, Obj::small(0)), 0, 0);
    let slot = Obj::<Opt<lean::LocalDecl>>::some(decl);
    let decls = Obj::<lean::PersistentArray<Opt<lean::LocalDecl>>>::new(
        Obj::<lean::PersistentArrayNode<Opt<lean::LocalDecl>>>::node(Obj::<Array<_>>::empty()),
        Obj::<Array<_>>::array_of(std::iter::once(slot.clone())), Obj::small(1), 5, Obj::small(0));
    let lctx = Obj::<lean::LocalContext>::new(super::super::metam::testing::empty_map(), decls, Obj::<lean::TreeImpl<_, _>>::leaf());
    let (s, none) = (slot.borrow(), Obj::<Opt<lean::LocalDecl>>::none());
    sync.cache_context(lctx.borrow(), Ctx(1));
    assert_eq!(sync.converted_prefix(&[s]), Some((1, Ctx(1))));
    assert_eq!(sync.converted_prefix(&[s, s]), Some((1, Ctx(1))));
    assert_eq!(sync.converted_prefix(&[none.borrow(), s]), None);
    assert!(!lctx.is_exclusive(), "the reverse map holds the context");
    sync.cache_context(lctx.borrow(), Ctx(2));
    assert_eq!(sync.ctx_of[&lctx.borrow().addr()].1, Ctx(2));
    sync.lctx_of.insert(2, lctx.clone());
    sync.end_declaration();
    assert!(lctx.is_exclusive(), "ending the declaration releases both maps' references");
    assert!(sync.ctx_of.is_empty());
    assert_eq!(sync.converted_prefix(&[s]), None);
    sync.end_declaration();
    assert!(lctx.is_exclusive());
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn fresh_and_retyped_goal_tags_survive_round_trip() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(check_goal_tags).unwrap().join().unwrap();
}

fn check_goal_tags() {
    type Native = crate::meta::Meta;
    super::super::set_imports(&["Lean".into()]);
    let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
    let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
    layer.rt.host.set_test_elab(&mut elab);
    let rt = &mut layer.rt;
    let ty = elab.m.st.prop();
    let level = elab.m.st.lv.succ(crate::level::Level(0));
    let other_ty = elab.m.st.sort(level);
    let name = lean_rt::images::mk_name("tagTest.goal");
    mark_persistent(name);
    let tag = lean_rt::images::mk_name("branch.x");
    mark_persistent(tag);
    let base = initial(rt, &[]).unwrap();
    let f = rt.host.sync.f;
    let lctx = lean_lctx(rt, elab.m.lctx()).unwrap().into_raw();
    let insts = lean_insts(rt, elab.m.lctx()).unwrap().into_raw();
    let ty_obj = expr(&mut rt.host, ty).into_raw();
    let fresh = call(rt, f.add_mvar_decl, &[base.clone().into_raw() as u64, name as u64, tag as u64, lctx as u64, insts as u64, ty_obj as u64, kind_byte(MKind::SyntheticOpaque), bx(0) as u64]).unwrap();
    // SAFETY: `addExprMVarDecl`'s owned context.
    let fresh: Obj<lean::MetavarContext> = unsafe { Obj::from_raw(fresh).cast() };
    sync_to(rt, fresh.borrow()).unwrap();
    let first = rt.host.hs.mvar_bindings()[&NameKey(name)];
    let x = elab.n("branch.x");
    assert_eq!(elab.m.mdecl(first).user_name, x);
    assert_eq!(elab.m.mdecl(first).ty, ty);
    let first_version = rt.host.sync.versions.len() - 1;

    // Changing only the local context leaves both the target object and the goal ID intact.
    let local_name = elab.n("p");
    let _local = elab.m.push_local_raw(local_name, ty, None, crate::expr::BI::Default);
    let extended = elab.m.lctx();
    let mut decl = declaration(fresh.borrow()).to_owned().into_mut();
    decl.set_lctx(lean_lctx(rt, extended).unwrap());
    let context_only = add_decl_of(fresh.clone(), typed_ref(name), decl.into_obj());
    sync_to(rt, context_only.borrow()).unwrap();
    assert_eq!(elab.m.mdecl(first).lctx, extended);
    sync_to(rt, fresh.borrow()).unwrap();
    assert_eq!(elab.m.mdecl(first).lctx, Ctx(0));
    drop(context_only);

    // Replace the type at the same Lean name and declaration index, as a restored context may do.
    let y = elab.n("branch.y");
    let mut decl = declaration(fresh.borrow()).to_owned().into_mut();
    decl.set_user_name(super::super::syntax::lean_name_owned(&mut rt.host, y));
    decl.set_type(super::super::handles::term(&mut rt.host, other_ty));
    let changed = with_decl(rt, fresh.borrow(), name, decl.into_obj());
    // The declaration keeps the index the engine metavariable was made for: the same metavariable, redeclared in place.
    sync_to(rt, changed.borrow()).unwrap();
    let second = rt.host.hs.mvar_bindings()[&NameKey(name)];
    assert_eq!(second, first);
    assert_eq!(elab.m.mdecl(second).user_name, y);
    assert_eq!(elab.m.mdecl(second).ty, other_ty);

    // Re-emit native declarations into a new Lean context, rather than reusing Lean's original records.
    let goal = elab.m.st.mvar(second);
    let round_trip = initial(rt, &[goal]).unwrap();
    assert_eq!(declaration(round_trip.borrow()).user_name().to_string(), "branch.y");
    assert!(declaration(round_trip.borrow()).index_().same(declaration(fresh.borrow()).index_()));
    restore_version(rt, first_version);
    assert_eq!(rt.host.hs.mvar_bindings()[&NameKey(name)], first);
    assert_eq!(elab.m.mdecl(first).user_name, x);
    assert_eq!(elab.m.mdecl(first).ty, ty);

    // Another index at the same name is another metavariable (a restarted name generator's): a new engine one.
    let mut decl = declaration(changed.borrow()).to_owned().into_mut();
    let index = decl.get().index_().small().expect("a small declaration index");
    decl.set_index(Obj::<Nat>::small(index + 1000));
    let other = with_decl(rt, changed.borrow(), name, decl.into_obj());
    sync_to(rt, other.borrow()).unwrap();
    let third = rt.host.hs.mvar_bindings()[&NameKey(name)];
    assert_ne!(third, first);
    assert_eq!(elab.m.mdecl(third).user_name, y);
    drop((other, round_trip, changed, fresh, base));
    rt.host.sync.end_declaration();
    rt.host.hs.end_declaration();
    rt.host.set_test_elab(std::ptr::null_mut());
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn binding_detects_replaced_local_declarations() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(check_binding_context).unwrap().join().unwrap();
}

fn check_binding_context() {
    type Native = crate::meta::Meta;
    super::super::set_imports(&["Lean".into()]);
    let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
    let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
    layer.rt.host.set_test_elab(&mut elab);
    let rt = &mut layer.rt;
    let f = rt.host.sync.f;
    let empty = call(rt, f.lctx_empty, &[]).unwrap();
    let id = lean_rt::images::mk_name("bindingTest.x");
    let user = lean_rt::images::mk_name("x");
    mark_persistent(id);
    mark_persistent(user);
    let prop = elab.m.st.prop();
    let one = elab.m.st.lv.succ(crate::level::Level(0));
    let ty0 = elab.m.st.sort(one);
    let two = elab.m.st.lv.succ(one);
    let ty1 = elab.m.st.sort(two);
    let mut contexts = Vec::new();
    for ty in [ty0, ty1] {
        inc(empty);
        let ty = expr(&mut rt.host, ty).into_raw();
        contexts.push(call(rt, f.mk_local_decl, &[empty as u64, id as u64, user as u64, ty as u64, 0, 0]).unwrap());
    }
    to_ctx(rt, unsafe { Ref::from_raw(contexts[0]) }).unwrap();
    let x = rt.host.hs.fvar_of[&NameKey(id)];
    // The same ID under another user name (`MVarId.rename`) is the same variable, named so in that context only.
    inc(empty);
    let ty = expr(&mut rt.host, ty0).into_raw();
    let w = lean_rt::images::mk_name("w");
    mark_persistent(w);
    let renamed = call(rt, f.mk_local_decl, &[empty as u64, id as u64, w as u64, ty as u64, 0, 0]).unwrap();
    let c = to_ctx(rt, unsafe { Ref::from_raw(renamed) }).unwrap();
    let w_native = elab.m.st.names.of("w");
    assert_eq!(elab.m.ctx_named(c), vec![(x, w_native)]);
    assert_eq!(elab.m.ctx_find_name(c, w_native), Some(x));
    let x_native = elab.m.st.names.of("x");
    assert_eq!(elab.m.fdecl(x).name, x_native);
    dec(renamed);
    // The same ID with another type (`replaceLocalDeclDefEq`) is another declaration in the replaced context.
    to_ctx(rt, unsafe { Ref::from_raw(contexts[1]) }).unwrap();
    let y = rt.host.hs.fvar_of[&NameKey(id)];
    assert_ne!(y, x);
    assert_eq!(elab.m.fdecl(y).ty, ty1);
    // Expr.equal and Expr.eqv observe the FVarId of nested occurrences.
    let [left, right] = [x, y].map(|id| {
        let local = elab.m.st.fvar(id);
        let app = elab.m.st.app(local, prop);
        expr(&mut rt.host, app)
    });
    // SAFETY: `handles::expr` gives `Expr`s.
    let (l, r) = unsafe { (left.borrow().cast::<lean_rt::views::Expr>(), right.borrow().cast::<lean_rt::views::Expr>()) };
    for binders in [true, false] {
        assert!(super::super::terms::expr_eq(rt, l, r, binders).unwrap());
    }
    let left_ctx = to_ctx(rt, unsafe { Ref::from_raw(contexts[0]) }).unwrap();
    let right_ctx = to_ctx(rt, unsafe { Ref::from_raw(contexts[1]) }).unwrap();
    let moved = FxHashMap::default();
    assert_eq!(to_expr_moved(rt, left_ctx, right.borrow(), &moved).unwrap(), to_expr(&mut rt.host, left.borrow()).unwrap());
    assert_eq!(to_expr_moved(rt, right_ctx, left.borrow(), &moved).unwrap(), to_expr(&mut rt.host, right.borrow()).unwrap());
    // Each context names its own declaration.
    to_ctx(rt, unsafe { Ref::from_raw(contexts[0]) }).unwrap();
    assert_eq!(rt.host.hs.fvar_of[&NameKey(id)], x);
    to_ctx(rt, unsafe { Ref::from_raw(contexts[1]) }).unwrap();
    assert_eq!(rt.host.hs.fvar_of[&NameKey(id)], y);
    // Binding in the replaced context abstracts over its domain.
    let fvar = elab.m.st.fvar(y);
    let fvar = expr(&mut rt.host, fvar).into_raw();
    let xs = lean_rt::prims::array::mk_array(&[fvar]);
    let body = expr(&mut rt.host, prop).into_raw();
    let binding = rt.find(lean_rt::images::mk_name("Lean.LocalContext.mkBinding")).unwrap();
    inc(contexts[1]);
    let result = call(rt, binding, &[0, contexts[1] as u64, xs as u64, body as u64, 1, 1]).unwrap();
    let result_expr = to_expr(&mut rt.host, unsafe { Ref::from_raw(result) }).unwrap();
    assert!(matches!(elab.m.st_ref().get(result_expr), E::Pi(_, _, domain, _) if domain == ty1));
    dec(result);

    let let_id = lean_rt::images::mk_name("bindingTest.let");
    mark_persistent(let_id);
    let other = elab.m.st.pi(crate::name::Name::ANON, crate::expr::BI::Default, prop, prop);
    let mut lets = Vec::new();
    for value in [prop, other] {
        inc(empty);
        let ty = expr(&mut rt.host, ty0).into_raw();
        let value = expr(&mut rt.host, value).into_raw();
        lets.push(call(rt, f.mk_let_decl, &[empty as u64, let_id as u64, user as u64, ty as u64, value as u64, 0, 0]).unwrap());
    }
    to_ctx(rt, unsafe { Ref::from_raw(lets[0]) }).unwrap();
    to_ctx(rt, unsafe { Ref::from_raw(lets[1]) }).unwrap();
    let v = rt.host.hs.fvar_of[&NameKey(let_id)];
    assert_eq!(elab.m.fdecl(v).val, Some(other));
    to_ctx(rt, unsafe { Ref::from_raw(lets[0]) }).unwrap();
    for l in contexts.into_iter().chain(lets).chain([empty]) { dec(l); }
    rt.host.sync.end_declaration();
    rt.host.hs.end_declaration();
    rt.host.set_test_elab(std::ptr::null_mut());
}

#[test]
fn id_set_ranges_share_words_and_restore_membership() {
    let mut bitmap = IdSet::default();
    let mut expected = FxHashSet::default();
    for (start, end) in [(0, 0), (0, 63), (63, 64), (64, 65), (127, 257), (1023, 5000)] {
        bitmap.insert_range(start, end);
        expected.extend(start..end);
        assert_eq!(bitmap.len(), expected.len());
        let saved = bitmap.clone();
        for id in (0..5100).step_by(3) {
            assert_eq!(bitmap.remove(&id), expected.contains(&id));
        }
        for id in 0..5100 {
            assert_eq!(bitmap.contains(&id), expected.contains(&id) && id % 3 != 0);
            assert_eq!(saved.contains(&id), expected.contains(&id));
        }
        assert_eq!(bitmap.len(), expected.iter().filter(|&&id| id % 3 != 0).count());
        bitmap = saved;
    }
    let saved = bitmap.clone();
    bitmap.insert_range(0, 65537);
    for id in [0, 63, 64, 4095, 4096, 65535, 65536] {
        assert!(bitmap.contains(&id));
        assert_eq!(saved.contains(&id), expected.contains(&id));
    }
    assert!(!bitmap.contains(&65537));
    assert_eq!(bitmap.len(), 65537);
    assert_eq!(saved.len(), expected.len());
}

/// A set starts at its lowest word: one made with a high ID holds no words below it, and lower IDs, ranges across its
/// start and removals keep membership and order.
#[test]
fn id_set_starts_at_its_lowest_word() {
    let mut set = IdSet::default();
    assert!(set.insert(1_000_000));
    assert_eq!(set.words.len(), 1);
    assert!(set.insert(999_000) && !set.insert(999_000));
    set.insert_range(998_990, 999_010);
    assert!(set.insert(1_000_200));
    assert!(set.remove(&999_005) && !set.remove(&5) && !set.contains(&5));
    let mut want: Vec<u32> = (998_990..999_010).filter(|&i| i != 999_005).collect();
    want.extend([1_000_000, 1_000_200]);
    assert_eq!(set.iter().collect::<Vec<_>>(), want);
    assert_eq!(set.len(), want.len());
    assert!(want.iter().all(|i| set.contains(i)) && !set.contains(&999_005) && !set.contains(&1_000_201));
}

#[test]
fn id_set_inserts_and_iterates_in_order() {
    let mut set = IdSet::default();
    let ids = [5000u32, 3, 64, 0, 63, 129, 4999, 3];
    for &id in &ids {
        let fresh = !set.contains(&id);
        assert_eq!(set.insert(id), fresh);
    }
    let saved = set.clone();
    assert_eq!(set.iter().collect::<Vec<_>>(), vec![0, 3, 63, 64, 129, 4999, 5000]);
    assert_eq!(set.len(), 7);
    assert!(set.remove(&64));
    assert!(!set.remove(&64));
    assert!(!set.remove(&70000));
    assert!(set.insert(70000));
    assert_eq!(set.iter().collect::<Vec<_>>(), vec![0, 3, 63, 129, 4999, 5000, 70000]);
    assert_eq!(set.len(), 7);
    assert_eq!(saved.iter().collect::<Vec<_>>(), vec![0, 3, 63, 64, 129, 4999, 5000]);
    assert_eq!(IdSet::default().iter().count(), 0);
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn declaration_indices_survive_partial_and_nested_projections() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        layer.rt.host.set_test_elab(&mut elab);
        let rt = &mut layer.rt;
        let hole = |m: &mut Native| {
            let u = m.new_lmvar();
            let ty = m.st.sort(u);
            m.new_mvar(ty, MKind::Natural)
        };
        let outer_hole = hole(&mut elab.m);
        // The outer hole arrives with its index. The next native hole is undone before projection.
        rt.host.sync.expr_indices.set(0, 0);
        rt.host.sync.level_indices.set(0, 0);
        let saved = elab.m.save();
        hole(&mut elab.m);
        elab.m.restore(saved);
        elab.m.enter_depth();
        let holes = [outer_hole, hole(&mut elab.m)];
        let outer = initial(rt, &[holes[1]]).unwrap();
        for (index, native_id) in [(1, 2), (0, 0), (1, 2)] {
            let caller = rt.host.sync.suspend();
            let ctx = initial(rt, &[holes[index]]).unwrap();
            let c = ctx.borrow();
            let expr_decl = declaration(c);
            // SAFETY: the Lean name the engine keeps for its universe metavariable.
            let id: Ref<'_, lean::Name> = unsafe { Ref::from_raw(rt.host.hs.lmvar_name[&native_id]).cast() };
            let level_decl = super::super::phm::id_value(c.l_decls(), id).unwrap();
            let small = |n: Ref<'_, Nat>| n.small().unwrap();
            assert_eq!(meta_depth(c.depth()).unwrap(), 1);
            assert_eq!(small(expr_decl.depth()), index);
            assert_eq!(small(nat_field(level_decl, 0).unwrap()), index);
            assert_eq!(small(expr_decl.index_()), index);
            assert_eq!(small(nat_field(level_decl, 1).unwrap()), index);
            assert_eq!(small(c.mvar_counter()), 2);
            assert_eq!(small(c.lmvar_counter()), 2);
            drop(ctx);
            rt.host.sync.resume(caller);
        }
        drop(outer);
        elab.m.exit_depth();
        rt.host.set_test_elab(std::ptr::null_mut());
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn read_only_writeback_follows_term_delayed_and_level_assignments_and_restores() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let ty = elab.m.st.sort(one);
        let roots: Vec<_> = (0..3).map(|_| elab.m.new_mvar(ty, MKind::Natural)).collect();
        let ids: Vec<_> = roots.iter().map(|&e| match elab.m.st.get(e) { E::MVar(i) => i, _ => unreachable!() }).collect();
        let universe = elab.m.new_lmvar();
        let universe_id = match elab.m.st.lv.get(universe) { crate::level::LNode::MVar(i) => i, _ => unreachable!() };
        let sort = elab.m.st.sort(universe);
        layer.rt.host.set_test_elab(&mut elab);
        let rt = &mut layer.rt;
        let universe_name = super::super::handles::lmvar_name(&mut rt.host, universe_id);
        let mut all = roots.clone(); all.push(sort);
        let base = initial(rt, &all).unwrap();
        let version = rt.host.sync.versions.len() - 1;
        let get_expr = super::super::fun(rt, "Lean.MetavarContext.getExprAssignmentCore?");
        let get_delayed = super::super::fun(rt, "Lean.MetavarContext.getDelayedMVarAssignmentCore?");
        let get_level = super::super::fun(rt, "Lean.getLevelMVarAssignmentExp");
        for kind in [0, 1, 2, 2, 0, 1] {
            restore_version(rt, version);
            for _ in 0..3 {
                let quiet = write_back(rt, base.clone(), &[]).unwrap();
                assert!(quiet.borrow().same(base.borrow()));
            }
            match kind {
                0 => elab.m.assign(ids[0], prop),
                1 => elab.m.assign_delayed(ids[1], Vec::new(), ids[2]),
                _ => elab.m.lassign_set(universe_id, crate::level::Level(0)),
            }
            let out = write_back(rt, base.clone(), &[]).unwrap();
            let (query, name) = match kind {
                0 => (get_expr, mvar_name(&mut rt.host, ids[0]).erase()),
                1 => (get_delayed, mvar_name(&mut rt.host, ids[1]).erase()),
                _ => (get_level, universe_name.clone().erase()),
            };
            let value = rt.call_values(query, vec![Value::Obj(out.clone().erase()), Value::Obj(name)]).unwrap();
            let value = value.borrow().downcast::<Opt<Any>>().unwrap().to_owned();
            let value = value.borrow().get().expect("an assignment");
            match kind {
                0 => assert_eq!(to_expr(&mut rt.host, value).unwrap(), prop),
                1 => assert!(lean_rt::name::name_eq(value.field(1), mvar_name(&mut rt.host, ids[2]).borrow().erase())),
                _ => assert_eq!(super::super::handles::to_level(&mut rt.host, value).unwrap(), crate::level::Level(0)),
            }
        }
        drop(base);
        rt.host.sync.end_declaration();
        rt.host.hs.end_declaration();
        rt.host.set_test_elab(std::ptr::null_mut());
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn lazy_native_terms_declare_reachable_universes_before_returning_to_lean() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        layer.rt.host.set_test_elab(&mut elab);
        let rt = &mut layer.rt;
        let empty = initial(rt, &[]).unwrap().into_raw();
        let u = rt.elab().m.new_lmvar();
        let sort = rt.elab().m.st.sort(u);
        assert!(rt.host.hs.named_levels.log.is_empty());
        let ctx = hand_over(rt, unsafe { Obj::from_raw(empty).cast() }, &[sort]).unwrap().into_raw();
        assert_eq!(rt.host.sync.versions.last().unwrap().lmvars.len(), 1);
        let returned = expr(&mut rt.host, sort).into_raw();
        let level = super::super::handles::proj(rt, unsafe { Ref::from_raw(returned) }, 0).unwrap().raw();
        let name = super::super::handles::proj(rt, unsafe { Ref::from_raw(level) }, 0).unwrap().raw();
        let f = rt.find(lean_rt::images::mk_name("Lean.MetavarContext.getLevelDecl")).unwrap();
        let decl = rt.call_borrowing(f, &[ctx as u64, name as u64]).unwrap() as O;
        assert!(!is_scalar(decl));
        dec(decl);
        // A metavariable's type and its assignment can expose universes without projecting their handles.
        let v = rt.elab().m.new_lmvar();
        let ty = rt.elab().m.st.sort(v);
        let term = rt.elab().m.new_mvar(ty, MKind::Natural);
        let ctx = hand_over(rt, unsafe { Obj::from_raw(ctx).cast() }, &[term]).unwrap().into_raw();
        assert_eq!(rt.host.sync.versions.last().unwrap().lmvars.len(), 2);
        let w = rt.elab().m.new_lmvar();
        let crate::level::LNode::MVar(i) = rt.elab().m.st.lv.get(u) else { unreachable!() };
        rt.elab().m.lassign_set(i, w);
        let ctx = hand_over(rt, unsafe { Obj::from_raw(ctx).cast() }, &[]).unwrap().into_raw();
        assert_eq!(rt.host.sync.versions.last().unwrap().lmvars.len(), 3);
        dec(ctx);
        rt.host.set_test_elab(std::ptr::null_mut());
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn released_sync_contexts_are_collected_and_pinned_contexts_restore() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let ty = elab.m.st.sort(one);
        let root = elab.m.new_mvar(ty, MKind::Natural);
        let E::MVar(id) = elab.m.st.get(root) else { unreachable!() };
        layer.rt.host.set_test_elab(&mut elab);
        let rt = &mut layer.rt;
        let base = initial(rt, &[root]).unwrap().into_raw();
        let pinned = rt.host.sync.versions.len() - 1;
        inc(base);
        // Retain the base checkpoint just as a callback holding a version index does.
        let pin = base;
        elab.m.assign(id, prop);
        let assigned = write_back(rt, unsafe { Obj::from_raw(base).cast() }, &[root]).unwrap().into_raw();
        let released = rt.host.sync.versions.len() - 1;
        let other = elab.m.new_mvar(ty, MKind::Natural);
        let mut current = hand_over(rt, unsafe { Obj::from_raw(assigned).cast() }, &[other]).unwrap().into_raw();
        // Cross the periodic collection boundary while Lean retains a rollback checkpoint.
        for _ in 0..4096 { current = hand_over(rt, unsafe { Obj::from_raw(current).cast() }, &[]).unwrap().into_raw(); }
        assert!(rt.host.sync.versions[pinned].point.is_some());
        assert!(rt.host.sync.versions[released].point.is_none());
        assert!(rt.host.sync.versions[released].obj.is_none());
        assert!(rt.host.sync.versions.last().unwrap().point.is_some());
        restore_version(rt, pinned);
        assert!(elab.m.assignment(id).is_none());
        dec(current);
        dec(pin);
        rt.host.sync.end_declaration();
        rt.host.hs.end_declaration();
        rt.host.set_test_elab(std::ptr::null_mut());
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn undeclared_variables_translate_and_are_declared_in_place() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        layer.rt.host.set_test_elab(&mut elab);
        let rt = &mut layer.rt;
        let f = rt.host.sync.f;
        // A free variable Lean code made (`withLocalDecl`) that no context the engine was given declares.
        let id = lean_rt::images::mk_name("_uniq.4242");
        mark_persistent(id);
        let lean_fvar = rt.call(rt.host.hs.expr_ctor[1], &[id as u64]).unwrap() as O;
        let e = to_expr(&mut rt.host, unsafe { Ref::from_raw(lean_fvar) }).unwrap();
        let E::FVar(x) = elab.m.st_ref().get(e) else { panic!("a free variable") };
        assert_eq!(elab.m.fdecl(x).home, crate::meta::UNDECLARED);
        // Looking its declaration up is Lean's error, under Lean's display of the variable.
        match elab.m.infer(e) {
            Err(ex) if ex.is_error() => assert_eq!(ex.error_msg().unwrap().native_text(), "unknown free variable `_fvar.4242`"),
            r => panic!("{r:?}"),
        }
        // It is Lean's variable back: its ID names it.
        assert_eq!(rt.host.hs.fvar_name.get(&x).copied(), Some(id));
        // A context declaring it gives the same engine variable its declaration.
        let empty = call(rt, f.lctx_empty, &[]).unwrap();
        let user = lean_rt::images::mk_name("h");
        mark_persistent(user);
        let prop = elab.m.st.prop();
        let ty = expr(&mut rt.host, prop).into_raw();
        let l = call(rt, f.mk_local_decl, &[empty as u64, id as u64, user as u64, ty as u64, 0, 0]).unwrap();
        let c = to_ctx(rt, unsafe { Ref::from_raw(l) }).unwrap();
        assert_eq!(elab.m.ctx_fvars(c), vec![x]);
        assert_eq!(elab.m.fdecl(x).ty, prop);
        let prior = elab.m.lctx;
        elab.m.lctx = c;
        assert_eq!(elab.m.infer(e).ok(), Some(prop));
        elab.m.lctx = prior;
        dec(l);
        dec(lean_fvar);
        rt.host.sync.end_declaration();
        rt.host.hs.end_declaration();
        rt.host.set_test_elab(std::ptr::null_mut());
    }).unwrap().join().unwrap();
}

/// Whether `a` and `b` are the same Lean value: scalars and names equal, strings equal, arrays and constructors
/// field by field (a constructor's first scalar byte too: the metavariable kind).
fn same_value(a: O, b: O) -> bool {
    if a == b { return true; }
    if is_scalar(a) || is_scalar(b) { return false; }
    unsafe {
        if tag(a) != tag(b) { return false; }
        match tag(a) {
            STRING => str_ref(a) == str_ref(b),
            ARRAY => array_size(a) == array_size(b) && (0..array_size(a)).all(|i| same_value(array_get(a, i), array_get(b, i))),
            t if t <= MAX_CTOR_TAG => {
                let n = ctor_num_objs(a);
                n == ctor_num_objs(b) && (*a).cs_sz == (*b).cs_sz
                    && (0..n).all(|i| same_value(ctor_get(a, i), ctor_get(b, i)))
                    && ((*a).cs_sz as usize <= 8 + 8 * n || *ctor_scalar(a, n, 0) == *ctor_scalar(b, n, 0))
            }
            _ => false,
        }
    }
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn native_metavariable_context_updates_match_lean() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(check_native_updates).unwrap().join().unwrap();
}

fn check_native_updates() {
    type Native = crate::meta::Meta;
    super::super::set_imports(&["Lean".into()]);
    let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
    let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
    layer.rt.host.set_test_elab(&mut elab);
    let rt = &mut layer.rt;
    let f = rt.host.sync.f;
    let base = initial(rt, &[]).unwrap().into_raw();
    let lctx = lean_lctx(rt, elab.m.lctx()).unwrap().into_raw();
    let insts = lean_insts(rt, elab.m.lctx()).unwrap().into_raw();
    let ty = expr(&mut rt.host, elab.m.st.prop()).into_raw();
    let level = super::super::handles::level(&mut rt.host, crate::level::Level(0)).into_raw();
    let (mut lean, mut native) = (base, base);
    inc(base);
    // Enough keys for the maps' inner nodes and collision-free paths of several levels.
    for i in 0..300usize {
        let id = lean_rt::images::mk_name(&format!("native.mvar{i}"));
        mark_persistent(id);
        let user = if i % 3 == 0 { bx(0) } else { lean_rt::images::mk_name(&format!("user{}", i % 7)) };
        if !is_scalar(user) { mark_persistent(user); }
        let kind = (i % 3) as u64;
        for o in [lctx, insts, ty, user] { inc(o); }
        lean = call(rt, f.add_mvar_decl, &[lean as u64, id as u64, user as u64, lctx as u64, insts as u64, ty as u64, kind, bx(i % 2) as u64]).unwrap();
        let decl = expr_decl(typed_ref(user).to_owned(), typed_ref(lctx).to_owned(), typed_ref(insts).to_owned(), typed_ref(ty).to_owned(), kind as u8, i % 2, 0, i);
        native = add_expr_decl(unsafe { Obj::from_raw(native).cast() }, typed_ref(id), decl).into_raw();
        let lid = lean_rt::images::mk_name(&format!("native.lmvar{i}"));
        mark_persistent(lid);
        lean = call(rt, f.add_lmvar_decl, &[lean as u64, lid as u64]).unwrap();
        native = add_level_decl(unsafe { Obj::from_raw(native).cast() }, typed_ref(lid), 0, i).into_raw();
        native = with_counters(unsafe { Obj::from_raw(native).cast() }, i + 1, i + 1).into_raw();
        if i % 2 == 0 {
            inc(ty);
            lean = call(rt, f.assign, &[lean as u64, id as u64, ty as u64]).unwrap();
            native = assign_expr(unsafe { Obj::from_raw(native).cast() }, typed_ref(id), typed_ref(ty).to_owned()).into_raw();
            inc(level);
            lean = call(rt, f.assign_level, &[lean as u64, lid as u64, level as u64]).unwrap();
            native = assign_level(unsafe { Obj::from_raw(native).cast() }, typed_ref(lid), typed_ref(level).to_owned()).into_raw();
        }
        assert!(same_value(lean, native), "contexts differ after update {i}");
    }
    dec(lean);
    dec(native);
    dec(lctx);
    dec(insts);
    dec(ty);
    rt.host.sync.end_declaration();
    rt.host.hs.end_declaration();
    rt.host.set_test_elab(std::ptr::null_mut());
}

/// A newer context Lean holds comes back with the engine's state after Lean restored an earlier one, also the
/// assignments of metavariables only the engine has, and back and forth.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn held_contexts_restore_after_an_earlier_one() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let ty = elab.m.st.sort(one);
        let root = elab.m.new_mvar(ty, MKind::Natural);
        let E::MVar(id) = elab.m.st.get(root) else { unreachable!() };
        layer.rt.host.set_test_elab(&mut elab);
        let rt = &mut layer.rt;
        let base = initial(rt, &[root]).unwrap().into_raw();
        inc(base);
        elab.m.assign(id, prop);
        let assigned = write_back(rt, unsafe { Obj::from_raw(base).cast() }, &[root]).unwrap().into_raw();
        let hidden = elab.m.new_mvar(ty, MKind::Natural);
        let E::MVar(hidden) = elab.m.st.get(hidden) else { unreachable!() };
        elab.m.assign(hidden, prop);
        let newer = hand_over(rt, unsafe { Obj::from_raw(assigned).cast() }, &[]).unwrap().into_raw();
        for _ in 0..2 {
            sync(rt, base).unwrap();
            assert_eq!((elab.m.assignment(id), elab.m.assignment(hidden)), (None, None));
            sync(rt, newer).unwrap();
            assert_eq!((elab.m.assignment(id), elab.m.assignment(hidden)), (Some(prop), Some(prop)));
        }
        dec(base);
        dec(newer);
        rt.host.sync.end_declaration();
        rt.host.set_test_elab(std::ptr::null_mut());
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn imported_declarations_start_without_native_assignments() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let ty = elab.m.st.sort(one);
        let mut new_id = || {
            let e = elab.m.new_mvar(ty, MKind::Natural);
            let E::MVar(id) = elab.m.st.get(e) else { unreachable!() };
            id
        };
        let (solved, delayed, pending) = (new_id(), new_id(), new_id());
        elab.m.assign(solved, prop);
        elab.m.assign_delayed(delayed, vec![], pending);
        layer.rt.host.set_test_elab(&mut elab);
        let rt = &mut layer.rt;
        let base = record_base(rt).unwrap();
        let solved_name = mvar_name(&mut rt.host, solved);
        let delayed_name = mvar_name(&mut rt.host, delayed);
        let imported = add_decl(rt, base, solved, 0).unwrap();
        let imported = add_decl(rt, imported, delayed, 1).unwrap();
        sync(rt, imported.borrow().raw()).unwrap();
        let top = rt.host.sync.versions.last().unwrap();
        for (original, name) in [(solved, solved_name), (delayed, delayed_name)] {
            let id = rt.host.hs.mvar_bindings()[&NameKey(name.borrow().raw())];
            assert_ne!(id, original);
            assert!(top.open.contains(&id));
            assert!(elab.m.assignment(id).is_none());
            assert!(elab.m.delayed(id).is_none());
        }
        assert_eq!(elab.m.assignment(solved), Some(prop));
        assert!(elab.m.delayed(delayed).is_some());
        drop(imported);
        rt.host.sync.end_declaration();
        rt.host.hs.end_declaration();
        rt.host.set_test_elab(std::ptr::null_mut());
    }).unwrap().join().unwrap();
}

/// `Version::declared` against the set of skipped metavariables it stands for, through the updates synchronization
/// and write-back make: a base that declares nothing, write-backs that declare what Lean's terms reach, and
/// synchronizations that declare what Lean declared, the metavariables they make included.
#[test]
fn declared_metavariables_stand_for_the_skipped_ones() {
    let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next = |n: u64| { state ^= state << 13; state ^= state >> 7; state ^= state << 17; state % n.max(1) };
    let (mut mvars, mut declared, mut skipped_ids) = (0usize, IdSet::default(), FxHashSet::default());
    for step in 0..4000 {
        let n = mvars + next(200) as usize;
        match next(4) {
            // `record_base`.
            0 => { declared = IdSet::default(); skipped_ids = (0..n as u32).collect(); }
            // `record_now`: the metavariables made since are skipped.
            1 => { skipped_ids.extend(mvars as u32..n as u32); }
            // `write_back`: the reached ones declared.
            2 => {
                skipped_ids.extend(mvars as u32..n as u32);
                for _ in 0..next(20) {
                    let j = next(n as u64) as u32;
                    declared.insert(j);
                    skipped_ids.remove(&j);
                }
            }
            // `sync`: Lean's declarations below the count, and the metavariables it makes.
            _ => {
                skipped_ids.extend(mvars as u32..n as u32);
                for _ in 0..next(20) {
                    let j = next(n as u64) as u32;
                    declared.insert(j);
                    skipped_ids.remove(&j);
                }
                let made = n + next(30) as usize;
                declared.insert_range(n as u32, made as u32);
                mvars = made;
                assert!((0..mvars as u32 + 64).all(|j| skipped(mvars, &declared, j) == skipped_ids.contains(&j)), "step {step}");
                continue;
            }
        }
        mvars = n;
        assert!((0..mvars as u32 + 64).all(|j| skipped(mvars, &declared, j) == skipped_ids.contains(&j)), "step {step}");
    }
}

/// A native simp callback continues the last one's frame while the engine only grew since: its context has what the
/// engine assigned between the two and the declarations of the last one, the last context is no version of it, and
/// after a restore below the last version the callback has a frame of its own.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn callback_frames_continue_while_the_engine_grew() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let ty = elab.m.st.sort(one);
        let id_of = |elab: &mut Elab<Native>, e: Expr| { let E::MVar(i) = elab.m.st.get(e) else { unreachable!() }; i };
        let first = elab.m.new_mvar(ty, MKind::Natural);
        let other = elab.m.new_mvar(ty, MKind::Natural);
        let (a, b) = (id_of(&mut elab, first), id_of(&mut elab, other));
        layer.rt.host.set_test_elab(&mut elab);
        let rt = &mut layer.rt;
        let has = |rt: &mut Rt<MetaHost<Native>>, m: O, field: usize, i: u32| {
            let name = mvar_name(&mut rt.host, i);
            super::super::phm::id_value::<Any>(unsafe { Ref::from_raw(ctor_get(m, field)).cast() }, unsafe { name.borrow().cast() }).is_some()
        };
        let outer = rt.host.sync.suspend();
        let c1 = callback_context(rt, &[first, other]).unwrap().into_raw();
        assert!(!has(rt, c1, mctx::EASSIGNMENT, a));
        sync(rt, c1).unwrap();
        stash_callback(rt, outer);
        elab.m.assign(a, prop);
        let outer = rt.host.sync.suspend();
        let c2 = callback_context(rt, &[first]).unwrap().into_raw();
        assert!(has(rt, c2, mctx::EASSIGNMENT, a), "the assignment the engine made between the callbacks");
        assert!(has(rt, c2, mctx::DECLS, b), "the last callback's declaration");
        assert_eq!(rt.host.sync.versions.len(), 2);
        // Lean code that kept the last callback's context gives it as one made from nothing: the engine keeps its state.
        sync(rt, c1).unwrap();
        assert_eq!(elab.m.assignment(a), Some(prop));
        stash_callback(rt, outer);
        let saved = elab.m.save();
        let third = elab.m.new_mvar(ty, MKind::Natural);
        let c = id_of(&mut elab, third);
        elab.m.assign(c, prop);
        let outer = rt.host.sync.suspend();
        let c3 = callback_context(rt, &[third]).unwrap().into_raw();
        assert!(has(rt, c3, mctx::DECLS, b));
        stash_callback(rt, outer);
        elab.m.restore(saved);
        let outer = rt.host.sync.suspend();
        let c4 = callback_context(rt, &[first]).unwrap().into_raw();
        assert!(!has(rt, c4, mctx::DECLS, b), "a frame of its own declares what its roots reach");
        assert!(has(rt, c4, mctx::EASSIGNMENT, a));
        stash_callback(rt, outer);
        let scope = elab.m.enter_depth_scope();
        let temporary = elab.m.new_mvar(ty, MKind::Natural);
        let temporary_id = id_of(&mut elab, temporary);
        let outer = rt.host.sync.suspend();
        let inner = callback_context(rt, &[temporary]).unwrap().into_raw();
        assert!(has(rt, inner, mctx::DECLS, temporary_id));
        stash_callback(rt, outer);
        elab.m.exit_depth_scope(scope);
        let sibling = elab.m.enter_depth_scope();
        let outer = rt.host.sync.suspend();
        let next = callback_context(rt, &[first]).unwrap().into_raw();
        assert!(!has(rt, next, mctx::DECLS, temporary_id), "sibling depth scopes do not share declarations");
        assert!(has(rt, next, mctx::EASSIGNMENT, a));
        stash_callback(rt, outer);
        elab.m.exit_depth_scope(sibling);
        for o in [c1, c2, c3, c4, inner, next] { dec(o); }

        let entry = initial(rt, &[first]).unwrap().into_raw();
        run_entered(rt, 0);
        let advanced = hand_over(rt, unsafe { Obj::from_raw(entry).cast() }, &[first]).unwrap().into_raw();
        dec(advanced);
        rt.host.sync.collect_versions();
        let resumed = run_left(rt, 0);
        assert_eq!(resumed.borrow().raw(), entry, "the run keeps its entry context through version collection");
        drop(resumed);

        run_entered(rt, 1);
        let scope = elab.m.enter_depth_scope();
        let (first_context, checkpoint) = run_callback_context(rt, 1, &[first]).unwrap();
        let made = elab.m.new_mvar(ty, MKind::Natural);
        drop(hand_over(rt, first_context, &[made]).unwrap());
        run_callback_left(rt, 1, checkpoint, true);
        assert_eq!(rt.host.sync.depth, 0);
        let (continued, checkpoint) = run_callback_context(rt, 1, &[first]).unwrap();
        assert_eq!(rt.host.sync.depth, elab.m.mctx_depth() as usize,
            "continuing a callback's context at its current depth synchronizes the engine depth");
        drop(continued);
        run_callback_left(rt, 1, checkpoint, true);
        drop(run_left(rt, 1));
        elab.m.exit_depth_scope(scope);

        rt.host.sync.end_declaration();
        rt.host.set_test_elab(std::ptr::null_mut());
    }).unwrap().join().unwrap();
}

/// An isolated context reads its caller's indices and numbers only the declarations past them, in an overlay of its
/// own: the caller numbers its declarations afterwards as if the isolated context had not run.
#[test]
fn isolated_indices_leave_the_callers_numbering() {
    let mut caller = DeclarationIndices::default();
    assert_eq!(caller.reserve(3, 0, |_| false), 3);
    let mut isolated = caller.isolated(3, &crate::meta::Undone::default());
    assert_eq!(isolated.get(2), Some(2));
    assert_eq!(isolated.reserve(5, isolated.next, |id| id == 3), 4);
    assert_eq!((isolated.get(3), isolated.get(4)), (Some(2), Some(3)));
    isolated.set(1, 7);
    assert_eq!(isolated.get(1), Some(7));
    // The caller has none of the isolated context's indices.
    assert_eq!((caller.get(1), caller.get(3), caller.get(4)), (Some(1), None, None));
    assert_eq!(caller.reserve(5, 10, |_| false), 12);
    assert_eq!((caller.get(3), caller.get(4)), (Some(10), Some(11)));
}

/// Lean's empty context is one shared object that every independent `MetaM` run starts from (a reserved name's
/// realization, run again for a memoized one), so an empty version can be on the path when Lean goes on with a context
/// of an earlier lineage. Every context extends the empty one: the later context continues from the version it extends,
/// which keeps its metavariables as they were there, never from the empty one.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn the_shared_empty_context_is_a_branch_made_from_nothing() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let ty = elab.m.st.sort(one);
        let id_of = |elab: &mut Elab<Native>, e: Expr| { let E::MVar(i) = elab.m.st.get(e) else { unreachable!() }; i };
        let root = elab.m.new_mvar(ty, MKind::Natural);
        let other = elab.m.new_mvar(ty, MKind::Natural);
        let (id, other) = (id_of(&mut elab, root), id_of(&mut elab, other));
        layer.rt.host.set_test_elab(&mut elab);
        let rt = &mut layer.rt;
        let base = initial(rt, &[root]).unwrap();
        elab.m.assign(id, prop);
        let assigned = write_back(rt, base.clone(), &[root]).unwrap();
        let empty = rt.host.sync.f.empty_mctx();
        sync_to(rt, empty.borrow()).unwrap();
        sync_to(rt, assigned.borrow()).unwrap();
        sync_to(rt, empty.borrow()).unwrap();
        let name = mvar_name(&mut rt.host, id);
        let later = add_decl(rt, base.clone(), other, 1).unwrap();
        sync_to(rt, later.borrow()).unwrap();
        assert_eq!(rt.host.hs.known_mvar(name.borrow(), false), Some(id), "the metavariable keeps its binding");
        assert_eq!(elab.m.assignment(id), None, "the context continues from the version before the assignment");
        drop((base, assigned, empty, later, name));
        rt.host.sync.end_declaration();
        rt.host.hs.end_declaration();
        rt.host.set_test_elab(std::ptr::null_mut());
    }).unwrap().join().unwrap();
}

/// A universe metavariable is its name, as an expression metavariable is: Lean declaring a name again after it went
/// back to a context without it (a restore retired the name's binding) gives the name its engine universe
/// metavariable again, which the engine's terms made through the name mention, and Lean's assignment reaches it.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn a_redeclared_universe_name_keeps_its_engine_metavariable() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let ty = elab.m.st.sort(one);
        // A base that declares something: Lean going back to it is a restore, not a branch made from nothing.
        let root = elab.m.new_mvar(ty, MKind::Natural);
        layer.rt.host.set_test_elab(&mut elab);
        let rt = &mut layer.rt;
        let base = initial(rt, &[root]).unwrap();
        let name = lean_rt::images::mk_name("lean.lmvar");
        mark_persistent(name);
        let declared = add_level_decl(base.clone(), typed_ref(name), 0, 0);
        sync_to(rt, declared.borrow()).unwrap();
        let j = rt.host.hs.lmvar_bindings()[&NameKey(name)];
        sync_to(rt, base.borrow()).unwrap();
        assert_eq!(rt.host.hs.retired_lmvar(name), Some(j), "going back to the base retires the name's binding");
        // The engine goes on making universe metavariables, so a fresh one for the name would not take its index.
        elab.m.new_lmvar();
        let zero = super::super::handles::level(&mut rt.host, crate::level::Level(0));
        let again = assign_level(add_level_decl(base.clone(), typed_ref(name), 0, 0), typed_ref(name), zero);
        sync_to(rt, again.borrow()).unwrap();
        assert_eq!(rt.host.hs.lmvar_bindings()[&NameKey(name)], j, "the name keeps its engine universe metavariable");
        assert_eq!(elab.m.lassignment(j), Some(crate::level::Level(0)), "Lean's assignment reaches it");
        drop((base, declared, again));
        rt.host.sync.end_declaration();
        rt.host.hs.end_declaration();
        rt.host.set_test_elab(std::ptr::null_mut());
    }).unwrap().join().unwrap();
}
