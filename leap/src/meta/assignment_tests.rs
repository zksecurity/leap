use super::*;

fn setup() -> (Meta, u32, Expr, [Expr; 3]) {
    let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
    let prop = m.st.prop();
    let values = std::array::from_fn(|_| m.push_local_raw(Name::ANON, prop, None, BI::Default));
    let mv = m.new_mvar(prop, MKind::Natural);
    let E::MVar(id) = m.st.get(mv) else { unreachable!() };
    (m, id, mv, values)
}

#[test]
fn overwrite_restores_prior_assignment_and_invalidates_cached_instantiation() {
    let (mut m, id, mv, [p, q, _]) = setup();
    let empty = m.save();
    m.assign(id, p);
    assert_eq!(m.instantiate_mvars(mv), p);
    assert_eq!(m.whnf(mv).unwrap(), p);
    let assigned = m.save();
    let (epoch, undo) = (m.assign_epoch, m.undo_epoch);
    m.assign(id, q);
    assert!(m.assign_epoch > epoch && m.undo_epoch > undo);
    assert_eq!(m.instantiate_mvars(mv), q);
    assert_eq!(m.whnf(mv).unwrap(), q);
    m.restore(assigned);
    assert_eq!(m.assignment(id), Some(p));
    assert_eq!(m.instantiate_mvars(mv), p);
    assert_eq!(m.whnf(mv).unwrap(), p);
    m.restore(empty);
    assert_eq!(m.assignment(id), None);
}

#[test]
fn overwrite_snapshot_replay_invalidates_parent_caches() {
    let (mut m, id, mv, [p, q, r]) = setup();
    m.assign(id, p);
    let base = m.save();
    m.assign(id, q);
    let parent = m.snapshot(&base);
    m.goto(&base, &parent);
    m.assign(id, r);
    let child = m.snapshot(&base);
    m.goto(&base, &parent);
    assert_eq!(m.instantiate_mvars(mv), q);
    assert_eq!(m.whnf(mv).unwrap(), q);
    let (epoch, undo) = (m.assign_epoch, m.undo_epoch);
    // The parent is already active: replaying the child does not restore any trail entries first.
    m.goto(&base, &child);
    assert!(m.assign_epoch > epoch && m.undo_epoch > undo);
    assert_eq!(m.instantiate_mvars(mv), r);
    assert_eq!(m.whnf(mv).unwrap(), r);
    m.restore(base);
    assert_eq!(m.assignment(id), Some(p));
    assert_eq!(m.instantiate_mvars(mv), p);
}

#[test]
fn applied_instantiation_tracks_assignments_and_restores_shared_prefixes() {
    let (mut m, id, mv, [f, p, q]) = setup();
    let prefix = m.st.app(f, mv);
    let applied = m.st.app(prefix, prefix);
    let base = m.save();
    for value in [p, q] {
        m.assign(id, value);
        let prefix = m.st.app(f, value);
        let expected = m.st.app(prefix, prefix);
        assert_eq!(m.instantiate_mvars(applied), expected);
    }
    m.restore(base);
    assert_eq!(m.instantiate_mvars(applied), applied);
    let arg = m.st.app(mv, p);
    let prop = m.st.prop();
    let body = m.st.bvar(0);
    let identity = m.st.lam(Name::ANON, BI::Default, prop, body);
    m.assign(id, identity);
    assert_eq!(m.instantiate_mvars(arg), p);
}

#[test]
fn later_assignments_restart_instantiation_at_the_original_application() {
    let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
    let prop = m.st.prop();
    let a = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let zero = m.st.bvar(0);
    let identity = m.st.lam(Name::ANON, BI::Default, prop, zero);
    let arrow = m.st.pi(Name::ANON, BI::Default, prop, prop);
    let argument = m.new_mvar(arrow, MKind::Natural);
    let function_type = m.st.pi(Name::ANON, BI::Default, arrow, arrow);
    let function = m.new_mvar(function_type, MKind::Natural);
    let E::MVar(function_id) = m.st.get(function) else { unreachable!() };
    let outer_identity = m.st.lam(Name::ANON, BI::Default, arrow, zero);
    m.assign(function_id, outer_identity);
    let original = m.st.apps(function, &[argument, a]);
    let first = m.st.app(argument, a);
    assert_eq!(m.instantiate_mvars(original), first);
    let E::MVar(argument_id) = m.st.get(argument) else { unreachable!() };
    m.assign(argument_id, identity);
    let expected = m.st.app(identity, a);
    assert_eq!(m.instantiate_mvars(original), expected);
    assert_eq!(m.instantiate_mvars(first), a);
}

#[test]
fn assignments_since_a_save_survive_undoing_below_it() {
    let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
    let prop = m.st.prop();
    let ids: Vec<u32> = (0..4).map(|_| {
        let e = m.new_mvar(prop, MKind::Natural);
        let E::MVar(i) = m.st.get(e) else { unreachable!() };
        i
    }).collect();
    m.assign(ids[0], prop);
    let early = m.save();
    m.assign(ids[1], prop);
    let saved = m.save();
    assert_eq!(m.assigned_since(&saved, usize::MAX), Some(vec![]));
    m.assign(ids[2], prop);
    assert_eq!(m.assigned_since(&saved, usize::MAX), Some(vec![ids[2]]));
    // Undoing below the save point: what is assigned now is still on the trail past the lowest point.
    m.restore(early);
    m.assign(ids[3], prop);
    let since = m.assigned_since(&saved, usize::MAX).unwrap();
    assert!(since.contains(&ids[3]) && !since.contains(&ids[2]));
    assert_eq!(m.assigned_since(&saved, 0), None);
}

#[test]
fn inferred_pi_sort_tracks_assignments_in_the_domain_declaration() {
    let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
    let u = m.new_lmvar();
    let LNode::MVar(id) = m.st.lv.get(u) else { unreachable!() };
    let sort = m.st.sort(u);
    let alpha = m.push_local_raw(Name::ANON, sort, None, BI::Default);
    let prop = m.st.prop();
    let pi = m.st.pi(Name::ANON, BI::Default, alpha, prop);
    let saved = m.save();
    let one = m.st.lv.one();
    let two = m.st.lv.succ(one);
    m.lassign_set(id, two);
    // `inferForallType` normalizes the level without substituting level assignments.
    let level = m.get_level(pi).unwrap();
    assert!(m.st.lv.has_mvar(level));
    assert_eq!(m.normalize_level(level), two);
    m.restore(saved);
    m.lassign_set(id, one);
    let level = m.get_level(pi).unwrap();
    assert_eq!(m.normalize_level(level), one);
    // A function whose declared type is assigned differently on each branch.
    let ty = m.st.sort(one);
    let t = m.new_mvar(ty, MKind::Natural);
    let E::MVar(t_id) = m.st.get(t) else { unreachable!() };
    let f = m.push_local_raw(Name::ANON, t, None, BI::Default);
    let app = m.st.app(f, prop);
    let saved = m.save();
    let to_prop = m.st.pi(Name::ANON, BI::Default, ty, prop);
    m.assign(t_id, to_prop);
    assert_eq!(m.infer(app).unwrap(), prop);
    m.restore(saved);
    let to_type = m.st.pi(Name::ANON, BI::Default, ty, ty);
    m.assign(t_id, to_type);
    assert_eq!(m.infer(app).unwrap(), ty);
}

#[test]
fn named_hole_reuses_tactic_metavariable_and_restores_shadowed_names() {
    let (mut m, _, _, [p, q, _]) = setup();
    let prop = m.st.prop();
    let name = m.st.names.of("x");
    let empty = m.save();
    let x = m.new_mvar_in(prop, m.lctx, MKind::Natural, name);
    let E::MVar(id) = m.st.get(x) else { unreachable!() };
    m.assign(id, p);
    assert_eq!(m.synthetic_hole(name, None).unwrap(), x);
    let original = m.save();
    let y = m.new_mvar_in(prop, m.lctx, MKind::Natural, name);
    let E::MVar(yid) = m.st.get(y) else { unreachable!() };
    m.assign(yid, q);
    let later = m.snapshot(&original);
    m.restore(original.clone());
    assert_eq!(m.find_user_mvar(name), Some(id));
    m.goto(&original, &later);
    assert_eq!(m.find_user_mvar(name), Some(yid));
    m.restore(empty);
    assert_eq!(m.find_user_mvar(name), None);
}

#[test]
fn named_hole_in_a_smaller_context_reuses_only_well_formed_assignments() {
    let (mut m, _, _, [outer, _, _]) = setup();
    let prop = m.st.prop();
    let parent = m.lctx;
    let inner = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let child = m.lctx;
    let name = m.n("h");
    let hole = m.synthetic_hole(name, Some(prop)).unwrap();
    let E::MVar(id) = m.st.get(hole) else { unreachable!() };
    let open = m.save();
    m.assign(id, outer);
    m.lctx = parent;
    assert_eq!(m.synthetic_hole(name, None).unwrap(), outer);
    m.restore(open.clone());
    m.assign(id, inner);
    assert!(m.synthetic_hole(name, None).is_err());
    m.restore(open);
    let replacement = m.synthetic_hole(name, Some(prop)).unwrap();
    assert_ne!(hole, replacement);
    assert_eq!(m.assignment(id), Some(replacement));
    m.lctx = child;
    assert_eq!(m.synthetic_hole(name, None).unwrap(), replacement);
}

#[test]
fn named_hole_lookup_follows_case_tags_across_backtracking() {
    let (mut m, first, _, _) = setup();
    let tag = m.n("branch");
    let prop = m.st.prop();
    m.set_mvar_user_name(first, tag);
    let second = m.new_mvar_in(prop, m.lctx, MKind::SyntheticOpaque, tag);
    let E::MVar(second) = m.st.get(second) else { unreachable!() };
    let saved = m.save();
    m.set_mvar_user_name(first, tag);
    assert_eq!(m.find_user_mvar(tag), Some(first));
    m.set_mvar_user_name(first, Name::ANON);
    let closed = m.snapshot(&saved);
    assert_eq!(m.find_user_mvar(tag), None);
    m.restore(saved.clone());
    assert_eq!(m.mdecl(first).user_name, tag);
    assert_eq!(m.find_user_mvar(tag), Some(second));
    m.goto(&saved, &closed);
    assert_eq!(m.mdecl(first).user_name, Name::ANON);
    assert_eq!(m.find_user_mvar(tag), None);
}

#[test]
fn occurs_check_follows_delayed_chains_and_visits_assigned_arguments() {
    let (mut m, needle, argument, [p, _, _]) = setup();
    let prop = m.st.prop();
    let arrow = m.st.pi(Name::ANON, BI::Default, prop, prop);
    let function = m.new_mvar(arrow, MKind::Natural);
    let E::MVar(fid) = m.st.get(function) else { unreachable!() };
    let constant = m.st.lam(Name::ANON, BI::Default, prop, p);
    m.assign(fid, constant);
    let application = m.st.app(function, argument);
    assert_eq!(m.instantiate_mvars(application), p);
    assert!(m.occurs_mvar(needle, application));

    let [first, second, third] = std::array::from_fn(|_| {
        let e = m.new_mvar(prop, MKind::SyntheticOpaque);
        let E::MVar(id) = m.st.get(e) else { unreachable!() };
        id
    });
    let root = m.st.mvar(first);
    m.assign_delayed(first, vec![], second);
    m.assign_delayed(second, vec![], third);
    let saved = m.save();
    m.assign(third, application);
    assert!(m.occurs_mvar(needle, root));
    m.restore(saved);
    assert!(!m.occurs_mvar(needle, root));
    assert!(m.occurs_mvar(third, root));
}

#[test]
fn captured_universe_binding_replays_before_and_after_assignment() {
    let (mut m, ..) = setup();
    let u = m.new_lmvar();
    let LNode::MVar(id) = m.st.lv.get(u) else { unreachable!() };
    let sort = m.st.sort(u);
    let one = m.st.lv.one();
    let ty = m.st.sort(one);
    m.lassign_set(id, one);
    let assigned = m.save();
    m.set_level_assignment(id, None);
    let open = m.snapshot(&assigned);
    assert_eq!(m.instantiate_mvars(sort), sort);
    m.goto(&assigned, &open);
    m.lassign_set(id, Level(0));
    let zero = m.snapshot(&assigned);
    m.goto(&assigned, &open);
    assert_eq!(m.instantiate_mvars(sort), sort);
    m.goto(&assigned, &zero);
    let prop = m.st.prop();
    assert_eq!(m.instantiate_mvars(sort), prop);
    m.restore(assigned);
    assert_eq!(m.instantiate_mvars(sort), ty);
}

/// A held point comes back after the trail left it, however often and from whichever branch: from an earlier state, a
/// later one on another branch, and its own descendant; a dropped one is not kept.
#[test]
fn held_points_return_after_the_trail_leaves_them() {
    let (mut m, id, mv, [p, q, r]) = setup();
    let prop = m.st.prop();
    let other = m.new_mvar(prop, MKind::Natural);
    let E::MVar(other) = m.st.get(other) else { unreachable!() };
    let start = m.point();
    m.assign(id, p);
    let first = m.point();
    m.assign(other, q);
    let second = m.point();
    let dropped = m.point();
    drop(dropped);
    // Back to the start: the later points become branches.
    assert!(!m.goto_point(&start));
    assert_eq!((m.assignment(id), m.assignment(other)), (None, None));
    assert_eq!(m.points.len(), 1);
    m.assign(id, r);
    let third = m.point();
    assert!(m.goto_point(&second));
    assert_eq!((m.assignment(id), m.assignment(other)), (Some(p), Some(q)));
    assert_eq!(m.instantiate_mvars(mv), p);
    // The branch the trail left for `second` comes back too.
    assert!(m.goto_point(&third));
    assert_eq!((m.assignment(id), m.assignment(other)), (Some(r), None));
    assert!(m.goto_point(&first));
    assert_eq!((m.assignment(id), m.assignment(other)), (Some(p), None));
    // A state the trail holds again restores by a save point.
    let again = m.point();
    m.assign(other, r);
    assert!(!m.goto_point(&again));
    assert_eq!((m.assignment(id), m.assignment(other)), (Some(p), None));
    assert!(m.goto_point(&second));
    assert_eq!((m.assignment(id), m.assignment(other)), (Some(p), Some(q)));
    let origin = m.origin();
    m.restore(origin);
    assert!(m.goto_point(&third));
    assert_eq!(m.assignment(id), Some(r));
}

/// A restore undoes the metavariables made since its save point; returning to a held point does not.
#[test]
fn restores_undo_the_metavariables_made_since() {
    let (mut m, _, _, _) = setup();
    let prop = m.st.prop();
    let new_id = |m: &mut Meta| { let e = m.new_mvar(prop, MKind::Natural); let E::MVar(i) = m.st.get(e) else { unreachable!() }; i };
    let kept = new_id(&mut m);
    let saved = m.save();
    let point = m.point();
    let a = new_id(&mut m);
    let b = new_id(&mut m);
    m.restore(saved);
    assert!(!m.undone.0.contains(kept) && m.undone.0.contains(a) && m.undone.0.contains(b));
    let c = new_id(&mut m);
    m.goto_point(&point);
    assert!(!m.undone.0.contains(c));
    let saved = m.save();
    let d = new_id(&mut m);
    m.restore(saved);
    assert!(m.undone.0.contains(d) && !m.undone.0.contains(c) && m.undone.0.contains(a));
}

/// A state grew since a saved one when it only made metavariables and assigned some anew; undoing, assigning one of
/// the saved state's again or renaming one is not growing, nor is a restore that undid one of its metavariables
/// without going below its trail.
#[test]
fn growth_since_a_saved_state_is_new_metavariables_and_assignments() {
    let (mut m, _, _, _) = setup();
    let prop = m.st.prop();
    let new_id = |m: &mut Meta| { let e = m.new_mvar(prop, MKind::Natural); let E::MVar(i) = m.st.get(e) else { unreachable!() }; i };
    let before = m.save();
    let made = new_id(&mut m);
    let s = m.save();
    let undone = m.undone_below(&s);
    assert!(m.grew_since(&s, &undone));
    let a = new_id(&mut m);
    m.assign(made, prop);
    m.assign(a, prop);
    assert!(m.grew_since(&s, &undone));
    let fresh = m.st.names.of("fresh");
    m.set_mvar_user_name(a, fresh);
    assert!(m.grew_since(&s, &undone));
    let t = m.save();
    let renamed = m.st.names.of("renamed");
    m.set_mvar_user_name(made, renamed);
    assert!(!m.grew_since(&s, &undone));
    m.restore(t.clone());
    let other = m.st.sort(crate::level::Level(0));
    m.reassign_pub(made, other);
    assert!(!m.grew_since(&s, &undone));
    m.restore(t);
    assert!(m.grew_since(&s, &undone));
    m.restore(s.clone());
    assert!(m.grew_since(&s, &undone));
    // Back to before `made`, with no assignment between: the trail stays, the metavariable goes.
    m.restore(before);
    assert!(!m.grew_since(&s, &undone));
}

/// Going to a branch's snapshot (an overloaded alternative chosen after the restores that tried the others) brings
/// back its metavariables, as Lean's restored context has them: those it made are no longer undone, while those a
/// restore inside it undid and those of a later branch stay undone.
#[test]
fn goto_a_snapshot_brings_back_its_metavariables() {
    let (mut m, _, _, _) = setup();
    let prop = m.st.prop();
    let new_id = |m: &mut Meta| { let e = m.new_mvar(prop, MKind::Natural); let E::MVar(i) = m.st.get(e) else { unreachable!() }; i };
    let base = m.save();
    let first = new_id(&mut m);
    m.restore(base.clone());
    let kept = new_id(&mut m);
    let inner = m.save();
    let dropped = new_id(&mut m);
    m.restore(inner);
    let assigned = new_id(&mut m);
    m.assign(assigned, prop);
    let snap = m.snapshot(&base);
    m.restore(base.clone());
    let later = new_id(&mut m);
    m.restore(base.clone());
    assert!([first, kept, dropped, assigned, later].iter().all(|&i| m.undone.0.contains(i)));
    m.goto(&base, &snap);
    assert!(!m.undone.0.contains(kept) && !m.undone.0.contains(assigned) && m.is_assigned(assigned));
    assert!(m.undone.0.contains(first) && m.undone.0.contains(dropped) && m.undone.0.contains(later));
}

/// Going on to a snapshot undoes nothing, but can bring a longer assignment back to a pending goal.
#[test]
fn a_replayed_longer_assignment_is_normalized_again() {
    let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
    let prop = m.st.prop();
    let unary = m.st.pi(Name::ANON, BI::Default, prop, prop);
    let x = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let y = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let (a, d, p) = (m.new_mvar(prop, MKind::Natural), m.new_mvar(unary, MKind::SyntheticOpaque), m.new_mvar(prop, MKind::SyntheticOpaque));
    let (E::MVar(a_id), E::MVar(d_id), E::MVar(p_id)) = (m.st.get(a), m.st.get(d), m.st.get(p)) else { unreachable!() };
    m.assign(a_id, x);
    m.assign_delayed(d_id, vec![m.fvar_id(x)], p_id);
    m.assign(p_id, x);
    let e = m.st.app(d, y);
    let base = m.save();
    m.reassign_given(p_id, a);
    let longer = m.snapshot(&base);
    m.restore(base.clone());
    assert_eq!(m.instantiate_direct_pass1(e), (e, true));
    m.goto(&base, &longer);
    assert_eq!(m.assignment(p_id), Some(a));
    // Within another term: the instantiation of a term doesn't read the memo at its root.
    let outer = m.st.pi(Name::ANON, BI::Default, e, prop);
    let expected = m.st.pi(Name::ANON, BI::Default, y, prop);
    assert_eq!(m.instantiate_mvars(outer), expected);
}

/// Setting the undone IDs of a span keeps the ranges outside it and joins those that touch it.
#[test]
fn undone_span_replaces_only_its_ids() {
    let mut u = Undone::default();
    u.undo(2, 4);
    u.undo(6, 12);
    u.undo(14, 16);
    u.set_span(&UndoneSpan { lo: 3, hi: 10, undone: vec![(5, 7)] });
    assert_eq!(u.0, vec![(2, 3), (5, 7), (10, 12), (14, 16)]);
    u.set_span(&UndoneSpan { lo: 3, hi: 5, undone: vec![(3, 5)] });
    assert_eq!(u.0, vec![(2, 7), (10, 12), (14, 16)]);
    assert_eq!(u.span(4, 11).undone, vec![(4, 7), (10, 11)]);
}

#[test]
fn two_pass_normalizes_direct_assignments_without_compressing_delayed() {
    let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
    let prop = m.st.prop();
    let p_to_p = m.st.pi(Name::ANON, BI::Default, prop, prop);
    let bin_ty = m.st.pi(Name::ANON, BI::Default, prop, p_to_p);
    let f = m.push_local_raw(Name::ANON, bin_ty, None, BI::Default);
    let a = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let b = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let x = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let E::FVar(x_id) = m.st.get(x) else { unreachable!() };
    let u_name = m.st.names.of("u");
    let u_let = m.push_local_raw(u_name, prop, Some(a), BI::Default);
    let E::FVar(u_id) = m.st.get(u_let) else { unreachable!() };

    let m_direct = m.new_mvar(prop, MKind::Natural);
    let E::MVar(direct_id) = m.st.get(m_direct) else { unreachable!() };
    m.assign(direct_id, a);

    let d_inner = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(d_inner_id) = m.st.get(d_inner) else { unreachable!() };
    let p_inner = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(p_inner_id) = m.st.get(p_inner) else { unreachable!() };
    m.assign_delayed(d_inner_id, vec![x_id], p_inner_id);
    m.assign(p_inner_id, x);

    let d_app = m.st.app(d_inner, b);
    let m_outer = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(outer_id) = m.st.get(m_outer) else { unreachable!() };
    let raw_body = m.st.apps(f, &[d_app, m_direct]);
    m.assign(outer_id, raw_body);

    let saved = m.save();
    let inst = m.instantiate_mvars(m_outer);
    let exp_ba = m.st.apps(f, &[b, a]);
    let exp_da = m.st.apps(f, &[d_app, a]);
    assert_eq!(inst, exp_ba);
    // Pass 1 wrote back the direct assignment `?m_direct -> a`, while Pass 2 suppressed write-back
    // of the delayed application `?d_inner b` so `m_outer`'s stored assignment retains `?d_inner`.
    assert_eq!(m.assignment(outer_id), Some(exp_da));

    // `mk_binding_vars` (`used_let_only: true`) still sees the delayed syntheticOpaque MVar inside
    // `m_outer`'s stored assignment and therefore preserves `let u := a`, matching stock Lean.
    let kept = m
        .mk_binding_vars(
            &[crate::meta::binding::Bound::FVar(u_id)],
            m_outer,
            crate::meta::binding::BindingOpts {
                lambda: false,
                used_only: false,
                used_let_only: true,
                eta_reduce: false,
                generalize_nondep: true,
                mvar_bi: BI::Implicit,
            },
            &[],
        )
        .unwrap();
    assert!(matches!(m.st.get(kept), E::Let(..)), "expected unused let to be preserved across delayed syntheticOpaque mvar");

    // `restore` rolls back Pass 1 write-back and invalidates `imv_memo`.
    m.restore(saved);
    assert_eq!(m.assignment(outer_id), Some(raw_body));
    m.assign(direct_id, b);
    let exp_bb = m.st.apps(f, &[b, b]);
    let exp_db = m.st.apps(f, &[d_app, b]);
    assert_eq!(m.instantiate_mvars(m_outer), exp_bb);
    assert_eq!(m.assignment(outer_id), Some(exp_db));
}

#[test]
fn pass2_outer_mode_writes_back_non_resolvable_delayed_pending_while_inner_suppresses() {
    let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
    let prop = m.st.prop();
    let un_ty = m.st.pi(Name::ANON, BI::Default, prop, prop);
    let bin_ty = m.st.pi(Name::ANON, BI::Default, prop, un_ty);
    let f = m.push_local_raw(Name::ANON, bin_ty, None, BI::Default);
    let g = m.push_local_raw(Name::ANON, un_ty, None, BI::Default);
    let a = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let x = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let y = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let E::FVar(x_id) = m.st.get(x) else { unreachable!() };
    let E::FVar(y_id) = m.st.get(y) else { unreachable!() };

    // Resolvable inner delayed MVar: `?d_inner [y] := ?p_inner`, `?p_inner := g y`.
    let d_inner = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(d_inner_id) = m.st.get(d_inner) else { unreachable!() };
    let p_inner = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(p_inner_id) = m.st.get(p_inner) else { unreachable!() };
    m.assign_delayed(d_inner_id, vec![y_id], p_inner_id);
    let gy = m.st.app(g, y);
    m.assign(p_inner_id, gy);

    // 1. Non-resolvable outer delayed MVar (contains unassigned `?u`): Pass 2 runs in outer mode
    // (`MutualDef.mkInitialUsedFVarsMap` pattern) and writes back resolved `?d_inner a -> g a` into `?p_outer`.
    let unassigned = m.new_mvar(prop, MKind::Natural);
    let d_outer = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(d_outer_id) = m.st.get(d_outer) else { unreachable!() };
    let p_outer = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(p_outer_id) = m.st.get(p_outer) else { unreachable!() };
    m.assign_delayed(d_outer_id, vec![x_id], p_outer_id);
    let d_inner_a = m.st.app(d_inner, a);
    let p_outer_orig = m.st.apps(f, &[d_inner_a, unassigned]);
    m.assign(p_outer_id, p_outer_orig);

    let saved = m.save();
    let outer_app = m.st.app(d_outer, a);
    assert_eq!(m.instantiate_mvars(outer_app), outer_app);
    let ga = m.st.app(g, a);
    let exp_outer_wb = m.st.apps(f, &[ga, unassigned]);
    assert_eq!(
        m.assignment(p_outer_id),
        Some(exp_outer_wb),
        "Pass 2 outer mode must write back resolved inner delayed MVar into non-resolvable pending goal"
    );
    m.restore(saved);
    assert_eq!(m.assignment(p_outer_id), Some(p_outer_orig));

    // 2. Resolvable outer delayed MVar: Pass 2 enters inner mode (`fvar_subst` non-empty) and
    // suppresses write-back on both `?p_res` and `?p_inner`.
    let d_res = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(d_res_id) = m.st.get(d_res) else { unreachable!() };
    let p_res = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(p_res_id) = m.st.get(p_res) else { unreachable!() };
    m.assign_delayed(d_res_id, vec![x_id], p_res_id);
    let d_inner_x = m.st.app(d_inner, x);
    let p_res_orig = m.st.apps(f, &[d_inner_x, x]);
    m.assign(p_res_id, p_res_orig);

    let res_app = m.st.app(d_res, a);
    let exp_res = m.st.apps(f, &[ga, a]);
    assert_eq!(m.instantiate_mvars(res_app), exp_res);
    assert_eq!(m.assignment(p_res_id), Some(p_res_orig), "inner mode must not write back into resolvable pending goal");
    assert_eq!(m.assignment(p_inner_id), Some(gy), "inner mode must not write back into nested pending goal");
}

#[test]
fn pass2_shared_and_nested_delayed_under_two_substitutions_binders_and_memo_hits() {
    let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
    let prop = m.st.prop();
    let un_ty = m.st.pi(Name::ANON, BI::Default, prop, prop);
    let bin_ty = m.st.pi(Name::ANON, BI::Default, prop, un_ty);
    let pair = m.push_local_raw(Name::ANON, bin_ty, None, BI::Default);
    let g = m.push_local_raw(Name::ANON, un_ty, None, BI::Default);
    let a = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let b = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let x = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let y = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let E::FVar(x_id) = m.st.get(x) else { unreachable!() };
    let E::FVar(y_id) = m.st.get(y) else { unreachable!() };

    // Shared inner delayed MVar `?d_mid [y] := ?p_mid`, `?p_mid := g y`.
    let d_mid = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(d_mid_id) = m.st.get(d_mid) else { unreachable!() };
    let p_mid = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(p_mid_id) = m.st.get(p_mid) else { unreachable!() };
    m.assign_delayed(d_mid_id, vec![y_id], p_mid_id);
    let gy = m.st.app(g, y);
    m.assign(p_mid_id, gy);

    // Outer delayed MVar `?d_outer [x] := ?p_outer`, `?p_outer := pair (?d_mid x) (fun (_ : Prop) => ?d_mid x)`.
    let d_outer = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(d_outer_id) = m.st.get(d_outer) else { unreachable!() };
    let p_outer = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(p_outer_id) = m.st.get(p_outer) else { unreachable!() };
    m.assign_delayed(d_outer_id, vec![x_id], p_outer_id);
    let d_mid_x = m.st.app(d_mid, x);
    let under_lam = m.st.lam(Name::ANON, BI::Default, prop, d_mid_x);
    let p_outer_val = m.st.apps(pair, &[d_mid_x, under_lam]);
    m.assign(p_outer_id, p_outer_val);

    // Evaluate `?d_outer` under TWO distinct substitutions (including a loose `BVar(0)` under a binder)
    // in one shared expression so `ScopeCache` and `LiftCache` are both exercised.
    let b0 = m.st.bvar(0);
    let b1 = m.st.bvar(1);
    let call_a = m.st.app(d_outer, a);
    let call_b = m.st.app(d_outer, b);
    let call_b0 = m.st.app(d_outer, b0);
    let call_bvar = m.st.lam(Name::ANON, BI::Default, prop, call_b0);
    let two_calls = m.st.apps(pair, &[call_a, call_b]);
    let root = m.st.apps(pair, &[two_calls, call_bvar]);

    let ga = m.st.app(g, a);
    let gb = m.st.app(g, b);
    let lam_ga = m.st.lam(Name::ANON, BI::Default, prop, ga);
    let lam_gb = m.st.lam(Name::ANON, BI::Default, prop, gb);
    let exp_a = m.st.apps(pair, &[ga, lam_ga]);
    let exp_b = m.st.apps(pair, &[gb, lam_gb]);
    let gb0 = m.st.app(g, b0);
    let gb1 = m.st.app(g, b1);
    let lam_gb1 = m.st.lam(Name::ANON, BI::Default, prop, gb1);
    let pair_gb = m.st.apps(pair, &[gb0, lam_gb1]);
    let exp_bvar = m.st.lam(Name::ANON, BI::Default, prop, pair_gb);
    let exp_ab = m.st.apps(pair, &[exp_a, exp_b]);
    let expected = m.st.apps(pair, &[exp_ab, exp_bvar]);

    // First call computes Pass 1 + Pass 2 and populates `imv_memo` with `used_delayed = true`.
    assert_eq!(m.instantiate_mvars(root), expected);
    // Second call hits `imv_memo` directly.
    assert_eq!(m.instantiate_mvars(root), expected);
    assert_eq!(m.assignment(p_outer_id), Some(p_outer_val));
    assert_eq!(m.assignment(p_mid_id), Some(gy));

    // Verify `imv_memo` entry with `used_delayed = true` is NOT reused by Pass 1 when `m1` is
    // referenced inside another direct MVar `m2`, and verify `TCache` hit on shared DAG subterm `shared`.
    let m1 = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(m1_id) = m.st.get(m1) else { unreachable!() };
    let d_mid_a = m.st.app(d_mid, a);
    m.assign(m1_id, d_mid_a);
    assert_eq!(m.instantiate_mvars(m1), ga);
    assert_eq!(m.assignment(m1_id), Some(d_mid_a));

    let m_dir = m.new_mvar(prop, MKind::Natural);
    let E::MVar(m_dir_id) = m.st.get(m_dir) else { unreachable!() };
    m.assign(m_dir_id, b);

    let shared = m.st.apps(pair, &[m1, m_dir]);
    let m2 = m.new_mvar(prop, MKind::SyntheticOpaque);
    let E::MVar(m2_id) = m.st.get(m2) else { unreachable!() };
    let m2_orig = m.st.apps(pair, &[shared, shared]);
    m.assign(m2_id, m2_orig);

    let shared_norm = m.st.apps(pair, &[d_mid_a, b]);
    let shared_res = m.st.apps(pair, &[ga, b]);
    let exp_m2_res = m.st.apps(pair, &[shared_res, shared_res]);
    let exp_m2_wb = m.st.apps(pair, &[shared_norm, shared_norm]);
    assert_eq!(m.instantiate_mvars(m2), exp_m2_res);
    // Pass 1 normalized `?m_dir -> b` and expanded direct `?m1 -> ?d_mid a`, while preserving `?d_mid a`!
    assert_eq!(m.assignment(m2_id), Some(exp_m2_wb));
}



#[test]
fn set_assignment_opt_and_clear_delayed_replay_and_rollback() {
    let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
    let prop = m.st.prop();
    let one = m.st.lv.succ(Level(0));
    let two = m.st.lv.succ(one);
    let type1 = m.st.sort(two);

    let e1 = m.new_mvar(type1, MKind::Natural);
    let e2 = m.new_mvar(type1, MKind::Natural);
    let pend = m.new_mvar(type1, MKind::Natural);
    let E::MVar(m1) = m.st.get(e1) else { unreachable!() };
    let E::MVar(m2) = m.st.get(e2) else { unreachable!() };
    let E::MVar(mp) = m.st.get(pend) else { unreachable!() };

    m.assign(m1, prop);
    m.assign_delayed(m2, vec![], mp);
    let base_trail = m.trail_len();
    let base_pt = m.point();
    let base_saved = m.save();
    let base_undone = m.undone_below(&base_saved);

    // Clear direct assignment and delayed assignment; verify epochs and grew_since.
    let ep0 = m.assignment_revision();
    m.set_assignment_opt(m1, None);
    assert_eq!(m.assignment(m1), None);
    assert!(m.assignment_revision() > ep0);
    assert!(!m.grew_since(&base_saved, &base_undone));

    m.clear_delayed(m2);
    assert!(m.dassign.get(&m2).is_none());

    // Capture snap_entries across clear, then rewind to base and replay 1:1.
    let cleared_pt = m.point();
    let entries = m.snap_entries(base_trail);

    m.goto_point(&base_pt);
    assert_eq!(m.assignment(m1), Some(prop));
    assert_eq!(m.dassign.get(&m2).map(|d| d.pending), Some(mp));

    for entry in &entries {
        m.replay(entry);
    }
    assert_eq!(m.assignment(m1), None);
    assert!(m.dassign.get(&m2).is_none());

    // Going back to `cleared_pt` via branch rollback and back to `base_pt` restores original values.
    m.goto_point(&cleared_pt);
    assert_eq!(m.assignment(m1), None);
    assert!(m.dassign.get(&m2).is_none());
    m.goto_point(&base_pt);
    assert_eq!(m.assignment(m1), Some(prop));
    assert_eq!(m.dassign.get(&m2).map(|d| d.pending), Some(mp));
}

#[test]
fn undeclare_mvar_and_lmvar_assignability_and_lsolve_errors() {
    let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
    let one = m.st.lv.succ(Level(0));
    let type0 = m.st.sort(one);
    let uname = m.st.names.str(Name::ANON, "my_goal");
    let e = m.new_mvar_in(type0, m.lctx, MKind::Natural, uname);
    let E::MVar(id) = m.st.get(e) else { unreachable!() };
    let u = m.new_lmvar();
    let LNode::MVar(uid) = m.st.lv.get(u) else { unreachable!() };
    let u2 = m.new_lmvar();
    let LNode::MVar(u2id) = m.st.lv.get(u2) else { unreachable!() };

    assert!(m.mdecl(id).declared());
    assert!(m.is_assignable(id));
    assert_eq!(m.user_names.get(&uname).copied(), Some(id));
    assert!(m.is_lassignable(uid));

    let before = m.point();
    // The diagnostic name of an undeclared variable can coincide with its user name.
    m.undeclare_mvar(id, uname);
    assert_eq!(m.find_user_mvar(uname), None);
    m.goto_point(&before);
    assert_eq!(m.find_user_mvar(uname), Some(id));
    let diag = m.st.names.str(Name::ANON, "_erased_goal");
    m.undeclare_mvar(id, diag);
    m.redeclare_lmvar(uid, u32::MAX, super::NO_INDEX);

    assert!(!m.mdecl(id).declared());
    assert!(!m.is_assignable(id));
    assert_eq!(m.user_names.get(&uname).copied(), None);
    assert!(!m.is_lassignable(uid));

    // `is_level_defeq` must throw `unknown universe metavariable` on lhs, rhs, and dec_level.
    let err_lhs = format!("{:?}", m.is_level_defeq(u, one).unwrap_err());
    assert!(err_lhs.contains("unknown universe metavariable"), "unexpected lhs error: {err_lhs}");
    let err_rhs = format!("{:?}", m.is_level_defeq(u2, u).unwrap_err());
    assert!(err_rhs.contains("unknown universe metavariable"), "unexpected rhs error: {err_rhs}");
    assert_eq!(m.lassignment(uid), None);
    assert_eq!(m.lassignment(u2id), None);
    let max_u_0 = m.st.lv.max(u, Level(0));
    let err_dec = format!("{:?}", m.is_level_defeq(one, max_u_0).unwrap_err());
    assert!(err_dec.contains("unknown universe metavariable"), "unexpected dec error: {err_dec}");

    // Rollback restores both declarations and assignability.
    m.goto_point(&before);
    assert!(m.mdecl(id).declared());
    assert!(m.is_assignable(id));
    assert_eq!(m.user_names.get(&uname).copied(), Some(id));
    assert!(m.is_lassignable(uid));
    assert!(m.is_level_defeq(u, one).unwrap());
    assert_eq!(m.lassignment(uid), Some(one));
}

#[test]
fn depth_scope_restores_dropped_depth_without_underflow() {
    let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
    assert_eq!(m.depth, 0);
    let outer = m.enter_depth_scope();
    assert_eq!(m.depth, 1);
    let inner = m.enter_depth_scope();
    assert_eq!(m.depth, 2);
    // Simulate a callback synchronizing an older depth-0 context as its last state.
    m.depth = 0;
    m.exit_depth_scope(inner);
    assert_eq!(m.depth, 1);
    m.depth = 0;
    m.exit_depth_scope(outer);
    assert_eq!(m.depth, 0);
}

#[test]
fn diagnostic_state_tracks_cleared_assignments_and_undeclares() {
    let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
    let prop = m.st.prop();
    let one = m.st.lv.succ(Level(0));
    let type0 = m.st.sort(one);
    let x = m.push_local(Name::ANON, prop, None, BI::Default, false);
    let e = m.new_mvar(prop, MKind::Natural);
    let d = m.new_mvar(type0, MKind::Natural);
    let p = m.new_mvar(type0, MKind::Natural);
    let u = m.new_lmvar();
    let E::MVar(id) = m.st.get(e) else { unreachable!() };
    let E::MVar(did) = m.st.get(d) else { unreachable!() };
    let E::MVar(pid) = m.st.get(p) else { unreachable!() };
    let LNode::MVar(uid) = m.st.lv.get(u) else { unreachable!() };

    m.assign(id, x);
    m.assign_delayed(did, vec![], pid);
    m.set_level_assignment(uid, Some(one));
    let t_assigned = m.trail_len();
    let v_assigned = m.diagnostic_versions.capture(t_assigned);
    let pt_assigned = m.point();

    m.set_assignment_opt(id, None);
    m.clear_delayed(did);
    m.undeclare_mvar(pid, Name::ANON);
    m.redeclare_lmvar(uid, u32::MAX, super::NO_INDEX);
    let t_cleared = m.trail_len();
    let v_cleared = m.diagnostic_versions.capture(t_cleared);

    // Check historical snapshot while current state is cleared.
    let b_assigned = v_assigned.bindings(&m);
    assert_eq!(b_assigned.assignments.get(&id).copied().flatten(), Some(x));
    assert!(b_assigned.delayed.get(&did).and_then(|o| o.as_ref()).is_some());
    assert_eq!(b_assigned.level_decls.get(&uid).map(|d| d.depth), Some(0));

    let mut history = diagnostic_state::History::default();
    assert!(v_assigned.written_between(&v_cleared, &m).contains(&diagnostic_state::Variable::Expr(id)));
    assert_eq!(v_assigned.indexed(&m, &mut history).assignment(&m, id), Some(x));
    assert_eq!(v_cleared.indexed(&m, &mut history).assignment(&m, id), None);

    // Roll back to assigned state and verify cleared snapshot still reflects the cleared state.
    m.goto_point(&pt_assigned);
    let b_cleared = v_cleared.bindings(&m);
    assert_eq!(b_cleared.assignments.get(&id).copied(), Some(None));
    assert_eq!(b_cleared.delayed.get(&did).and_then(|o| o.as_ref()).map(|d| d.pending), None);
    assert_eq!(b_cleared.decls.get(&pid).map(|d| d.depth), Some(u32::MAX));
    assert_eq!(b_cleared.level_decls.get(&uid).map(|d| d.depth), Some(u32::MAX));
}

#[test]
fn assign_overwrite_invalidates_grew_since_and_restores_prior_value() {
    let (mut m, id, mv, [p, q, _]) = setup();
    let empty = m.save();
    m.assign(id, p);
    let assigned = m.save();
    let undone = m.undone_below(&assigned);

    // Re-assigning the identical value is a no-op and keeps `grew_since` true.
    m.assign(id, p);
    assert!(m.grew_since(&assigned, &undone));
    assert_eq!(m.assignment(id), Some(p));

    // Overwriting with a new value invalidates `grew_since` and restores `p` on rollback.
    m.assign(id, q);
    assert!(!m.grew_since(&assigned, &undone));
    assert_eq!(m.assignment(id), Some(q));
    assert_eq!(m.instantiate_mvars(mv), q);

    m.restore(assigned);
    assert_eq!(m.assignment(id), Some(p));
    assert_eq!(m.instantiate_mvars(mv), p);

    m.restore(empty);
    assert_eq!(m.assignment(id), None);
}

#[test]
fn pass2_tracks_aliases_through_shadowing_and_sibling_scopes() {
    fn delayed(m: &mut Meta, param: Expr, body: Expr) -> Expr {
        let prop = m.st.prop();
        let ty = m.st.pi(Name::ANON, BI::Default, prop, prop);
        let d = m.new_mvar(ty, MKind::SyntheticOpaque);
        let p = m.new_mvar(prop, MKind::SyntheticOpaque);
        let E::MVar(id) = m.st.get(d) else { unreachable!() };
        let E::MVar(pending) = m.st.get(p) else { unreachable!() };
        m.assign_delayed(id, vec![m.fvar_id(param)], pending);
        m.assign(pending, body);
        d
    }
    let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
    let prop = m.st.prop();
    let unary = m.st.pi(Name::ANON, BI::Default, prop, prop);
    let binary = m.st.pi(Name::ANON, BI::Default, prop, unary);
    let pair = m.push_local_raw(Name::ANON, binary, None, BI::Default);
    let g = m.push_local_raw(Name::ANON, unary, None, BI::Default);
    let a = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let b = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let x = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let gx = m.st.app(g, x);
    let original = m.lctx;
    let alias = m.push_local_alias(original, m.fvar_id(x), prop, None, false);
    let ga = m.st.app(g, alias);
    let y = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let both = m.st.apps(pair, &[gx, ga]);
    // The term is newer than y, but its cached bound shows that every free variable is older.
    assert!(gx.0 < alias.0 && y.0 < both.0);
    assert_eq!(m.abstract_fvars_newer(both, &[m.fvar_id(y)]), both);
    assert!(m.fvbound_get(both).unwrap() < y.0);
    for (outer, inner) in [(x, alias), (alias, x)] {
        let independent = delayed(&mut m, y, both);
        let independent_b = m.st.app(independent, b);
        let shadow = delayed(&mut m, inner, both);
        let shadow_b = m.st.app(shadow, b);
        // Inherit the outer result before shadowing it. Check it again in a fresh sibling.
        let independent_a = m.st.app(independent, a);
        let after = m.st.apps(pair, &[shadow_b, independent_a]);
        let children = m.st.apps(pair, &[independent_b, after]);
        let body = m.st.apps(pair, &[both, children]);
        let d = delayed(&mut m, outer, body);
        let call = m.st.app(d, a);
        let g_a = m.st.app(g, a);
        let g_b = m.st.app(g, b);
        let left = m.st.apps(pair, &[g_a, g_a]);
        let right = m.st.apps(pair, &[g_b, g_b]);
        let tail = m.st.apps(pair, &[right, left]);
        let nested = m.st.apps(pair, &[left, tail]);
        let expected = m.st.apps(pair, &[left, nested]);
        assert_eq!(m.instantiate_mvars(call), expected);
        assert_eq!(m.instantiate_mvars(call), expected);
    }

    // With only y in scope, the cached bound lets us skip the entire term.
    let independent = delayed(&mut m, y, both);
    let unchanged = m.st.app(independent, b);
    // The receiving context then maps both occurrences back to the original x.
    let original_body = m.st.apps(pair, &[gx, gx]);
    assert_eq!(m.instantiate_mvars_in(original, unchanged), original_body);

    // Substituting a second alias must reach the first, lifting the open argument
    // under the inner binder even when the same term was just visited outside it.
    let second = m.push_local_alias(m.lctx, m.fvar_id(alias), prop, None, false);
    let under = m.st.pi(Name::ANON, BI::Default, prop, ga);
    let body = m.st.apps(pair, &[ga, under]);
    let d = delayed(&mut m, second, body);
    let b0 = m.st.bvar(0);
    let b1 = m.st.bvar(1);
    let call = m.st.app(d, b0);
    let input = m.st.pi(Name::ANON, BI::Default, prop, call);
    let g0 = m.st.app(g, b0);
    let g1 = m.st.app(g, b1);
    let inner = m.st.pi(Name::ANON, BI::Default, prop, g1);
    let result = m.st.apps(pair, &[g0, inner]);
    let expected = m.st.pi(Name::ANON, BI::Default, prop, result);
    assert_eq!(m.instantiate_mvars(input), expected);
}

/// Random nested delayed assignments among direct ones, against a substitution that keeps nothing between its visits:
/// many instantiations in one state, some of pass 1 alone and some undone.
#[test]
fn pass2_equals_plain_substitution() {
    type Subst = Vec<(u32, Expr, u32)>;
    fn plain(m: &mut Meta, e: Expr, subst: &Subst, depth: u32) -> Expr {
        match m.st.get(e) {
            E::FVar(x) => match subst.iter().rev().find(|s| s.0 == x) {
                Some(&(_, value, at)) => m.st.lift_loose(value, 0, depth - at),
                None => e,
            },
            E::MVar(x) => {
                let value = m.assignment(x).unwrap();
                plain(m, value, subst, depth)
            }
            E::Pi(x, bi, t, b) => {
                let (t, b) = (plain(m, t, subst, depth), plain(m, b, subst, depth + 1));
                m.st.pi(x, bi, t, b)
            }
            E::App(f, a) => {
                let a = plain(m, a, subst, depth);
                if let E::MVar(d) = m.st.get(f) {
                    let d = m.dassign.get(&d).unwrap().clone();
                    let mut inner = subst.clone();
                    inner.push((d.fvars[0], a, depth));
                    let value = m.assignment(d.pending).unwrap();
                    return plain(m, value, &inner, depth);
                }
                let f = plain(m, f, subst, depth);
                m.st.app(f, a)
            }
            _ => e,
        }
    }
    /// The size of the result as a tree, which `plain` walks.
    fn size(m: &mut Meta, e: Expr, memo: &mut rustc_hash::FxHashMap<Expr, u64>) -> u64 {
        if let Some(&n) = memo.get(&e) { return n; }
        let n = match m.st.get(e) {
            E::Pi(_, _, a, b) | E::App(a, b) => size(m, a, memo).saturating_add(size(m, b, memo)),
            E::MVar(x) => {
                let x = m.dassign.get(&x).map_or(x, |d| d.pending);
                let value = m.assignment(x).unwrap();
                size(m, value, memo)
            }
            _ => 1,
        };
        memo.insert(e, n);
        n
    }
    let mut compared = 0;
    for seed in 0..200u64 {
        let mut state = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        let mut pick = move |n: usize| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state >> 20) as usize % n
        };
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
        let prop = m.st.prop();
        let unary = m.st.pi(Name::ANON, BI::Default, prop, prop);
        let binary = m.st.pi(Name::ANON, BI::Default, prop, unary);
        let pair = m.push_local_raw(Name::ANON, binary, None, BI::Default);
        let vars: Vec<Expr> = (0..6).map(|_| m.push_local_raw(Name::ANON, prop, None, BI::Default)).collect();
        // Closed but for free variables. Later terms are made of earlier ones, so they share a lot.
        let mut terms = vars.clone();
        for _ in 0..60 {
            let (a, b) = (terms[pick(terms.len())], terms[pick(terms.len())]);
            let e = match pick(6) {
                0 | 1 => m.st.apps(pair, &[a, b]),
                2 => {
                    // A binder, whose variable goes into a delayed assignment or stands beside a term.
                    let v = m.st.bvar(0);
                    let body = match m.st.get(a) {
                        E::App(f, _) if matches!(m.st.get(f), E::MVar(_)) => m.st.app(f, v),
                        _ => m.st.apps(pair, &[v, a]),
                    };
                    m.st.pi(Name::ANON, BI::Default, prop, body)
                }
                3 => {
                    let x = m.new_mvar(prop, MKind::Natural);
                    let E::MVar(id) = m.st.get(x) else { unreachable!() };
                    m.assign(id, a);
                    m.st.apps(pair, &[x, b])
                }
                _ => {
                    let (d, p) = (m.new_mvar(unary, MKind::SyntheticOpaque), m.new_mvar(prop, MKind::SyntheticOpaque));
                    let (E::MVar(id), E::MVar(pending)) = (m.st.get(d), m.st.get(p)) else { unreachable!() };
                    m.assign_delayed(id, vec![m.fvar_id(vars[pick(vars.len())])], pending);
                    m.assign(pending, a);
                    m.st.app(d, b)
                }
            };
            terms.push(e);
        }
        // One result for each term, in one instantiation, so that its caches serve all of them.
        let all = terms[50..].iter().fold(prop, |l, &r| m.st.apps(pair, &[l, r]));
        if size(&mut m, all, &mut Default::default()) > 100_000 { continue; }
        compared += 1;
        let expected = plain(&mut m, all, &Vec::new(), 0);
        for _ in 0..20 {
            let e = terms[pick(terms.len())];
            let one = plain(&mut m, e, &Vec::new(), 0);
            let saved = m.save();
            if pick(2) == 0 { m.instantiate_direct_pass1(e); }
            if pick(2) == 0 { assert_eq!(m.instantiate_mvars(e), one, "seed {seed}"); }
            if pick(3) == 0 { m.restore(saved); }
        }
        assert_eq!(m.instantiate_mvars(all), expected, "seed {seed}");
    }
    assert!(compared > 100, "{compared}");
}

#[test]
fn pass2_writes_back_pending_and_resolves_on_next_call() {
    fn delayed(m: &mut Meta, param: Expr, body: Expr) -> (Expr, u32) {
        let prop = m.st.prop();
        let ty = m.st.pi(Name::ANON, BI::Default, prop, prop);
        let d = m.new_mvar(ty, MKind::SyntheticOpaque);
        let p = m.new_mvar(prop, MKind::SyntheticOpaque);
        let E::MVar(id) = m.st.get(d) else { unreachable!() };
        let E::MVar(pending) = m.st.get(p) else { unreachable!() };
        m.assign_delayed(id, vec![m.fvar_id(param)], pending);
        m.assign(pending, body);
        (d, pending)
    }

    let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
    let prop = m.st.prop();
    let unary = m.st.pi(Name::ANON, BI::Default, prop, prop);
    let f = m.push_local_raw(Name::ANON, unary, None, BI::Default);
    let a = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let b = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let u = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let x = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let y = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let hole = m.new_mvar(prop, MKind::Natural);

    // 1. Single-level: `inner` drops `u` (applied to unassigned `hole`). Matching stock
    //    `instantiate_mvars.cpp:734-746`, the first call leaves `outer a` unexpanded while
    //    normalizing and writing back `outer_pending := f x`; the second call resolves `outer a`.
    let fx = m.st.app(f, x);
    let (inner, _) = delayed(&mut m, u, fx);
    let inner_hole = m.st.app(inner, hole);
    let (outer, outer_pending) = delayed(&mut m, x, inner_hole);
    let call = m.st.app(outer, a);
    let expected = m.st.app(f, a);
    let once = m.instantiate_mvars(call);
    assert_eq!(once, call, "first instantiate_mvars matches stock: writes back pending without re-checking");
    assert_eq!(m.assignment(outer_pending), Some(fx));
    assert_eq!(m.instantiate_mvars(once), expected, "second instantiate_mvars resolves outer after write-back");

    // 2. Shared pending: a second delayed mvar sharing `outer_pending` now resolves immediately
    //    because `outer_pending` was written back to `f x`.
    let ty = m.st.pi(Name::ANON, BI::Default, prop, prop);
    let outer2 = m.new_mvar(ty, MKind::SyntheticOpaque);
    let E::MVar(outer2_id) = m.st.get(outer2) else { unreachable!() };
    m.assign_delayed(outer2_id, vec![m.fvar_id(x)], outer_pending);
    let call2 = m.st.app(outer2, b);
    assert_eq!(m.instantiate_mvars(call2), m.st.app(f, b));

    // 3. Two-level nesting: `top` -> `mid a` -> `inner2 hole`. First call writes back `mid_pending := f y`
    //    while leaving `top b` unexpanded; on the second call `is_resolvable_expr(mid a)` is now true,
    //    so `top b` resolves completely to `f b`.
    let fy = m.st.app(f, y);
    let (inner2, _) = delayed(&mut m, u, fy);
    let inner2_hole = m.st.app(inner2, hole);
    let (mid, mid_pending) = delayed(&mut m, x, inner2_hole);
    let mid_a = m.st.app(mid, a);
    let (top, _) = delayed(&mut m, y, mid_a);
    let top_call = m.st.app(top, b);
    let t1 = m.instantiate_mvars(top_call);
    assert_eq!(t1, top_call);
    assert_eq!(m.assignment(mid_pending), Some(fy));
    assert_eq!(m.instantiate_mvars(t1), m.st.app(f, b));

    // 4. Genuine unresolvable case: `inner_keep` actually uses `u`, so `hole` survives
    //    normalization and `outer_keep` stays unexpanded across calls.
    let fu = m.st.app(f, u);
    let (inner_keep, _) = delayed(&mut m, u, fu);
    let inner_keep_hole = m.st.app(inner_keep, hole);
    let (outer_keep, keep_pending) = delayed(&mut m, x, inner_keep_hole);
    let keep_call = m.st.app(outer_keep, a);
    assert_eq!(m.instantiate_mvars(keep_call), keep_call);
    assert_eq!(m.assignment(keep_pending), Some(m.st.app(f, hole)));
    assert_eq!(m.instantiate_mvars(keep_call), keep_call);
}

/// What was found out while a metavariable of Lean's was declared doesn't hold after going back to before it, also with
/// path compressions in between, and what was known before it still holds after it.
#[test]
fn answers_about_a_retired_lean_metavariable_go_with_it() {
    let (mut m, _, _, _) = setup();
    let prop = m.st.prop();
    let hole = m.new_mvar(prop, MKind::Natural);
    let E::MVar(hole) = m.st.get(hole) else { unreachable!() };
    m.assign(hole, prop);
    m.reassign_pub(hole, prop);
    let before = m.save();
    let arrow = m.st.pi(Name::ANON, BI::Default, prop, prop);
    let known = m.state_id();
    let f = m.new_mvar(arrow, MKind::Natural);
    let E::MVar(i) = m.st.get(f) else { unreachable!() };
    let name = m.st.names.of("f");
    m.lean_mvar_made(i, name);
    assert_eq!(m.state_id(), known);
    let falsity = m.new_mvar(prop, MKind::Natural);
    let app = m.st.app(f, falsity);
    assert_eq!(m.infer(app).unwrap(), prop);
    m.restore(before);
    assert!(m.state_id() != known && !m.mdecl(i).declared());
    assert!(m.infer(app).is_err());
}
