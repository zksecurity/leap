//! A check of the metavariable contexts that Lean code starts from, which tests ask for (LEAP_TEST_CHECK_CONTEXTS): what a
//! context must have is worked out from the engine alone, as for one made from nothing, without what is known of earlier
//! contexts. So a context that was continued wrongly stops the run where it is made, and not only where its error shows.
use super::*;
use crate::meta::{MVarDecl, projection::Reach};

pub(super) fn enabled() -> bool {
    static ENABLED: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var_os("LEAP_TEST_CHECK_CONTEXTS").is_some());
    *ENABLED
}

/// Panic unless the top version's context, in which code runs in `lctx`, has every metavariable that `roots` and the locals
/// reach, and each of its entries is the engine's now.
pub(super) fn frame<C: Core>(rt: &mut Rt<MetaHost<C>>, what: &str, roots: &[Expr], lctx: Ctx) {
    if let Err(difference) = difference(rt, roots, lctx, true) { panic!("LEAP_TEST_CHECK_CONTEXTS: {what}: {difference}"); }
}

/// Panic unless the top version's context has every metavariable that `roots` and the locals of `lctx` reach.
pub(super) fn reach<C: Core>(rt: &mut Rt<MetaHost<C>>, what: &str, roots: &[Expr], lctx: Ctx) {
    if let Err(difference) = difference(rt, roots, lctx, false) { panic!("LEAP_TEST_CHECK_CONTEXTS: {what}: {difference}"); }
}

/// What is wrong with the top version's context. `exact` contexts are the engine's own; in others, Lean code can have
/// another term for a type or value that the engine knows.
pub(super) fn difference<C: Core>(rt: &mut Rt<MetaHost<C>>, roots: &[Expr], lctx: Ctx, exact: bool) -> Result<(), String> {
    // Conversions ask for universes, which the next write-back would declare.
    let inputs = std::mem::take(&mut rt.host.sync.inputs);
    let found = find(rt, roots, lctx, exact);
    rt.host.sync.inputs = inputs;
    found
}

fn find<C: Core>(rt: &mut Rt<MetaHost<C>>, roots: &[Expr], lctx: Ctx, exact: bool) -> Result<(), String> {
    let (context, declared, lmvars, open, lopen) = {
        let top = rt.host.sync.versions.last().expect("the context to check");
        (top.context().to_owned(), top.declared.clone(), top.lmvars.clone(), top.open.clone(), top.lopen.clone())
    };
    let context = context.borrow();
    let mut terms = roots.to_vec();
    local_roots(&rt.elab().m, lctx, |term| terms.push(term));
    let Reach { exprs, levels, .. } = crate::meta::projection::reachable(&mut rt.elab().m, terms, &[], |_| true, |_| false);
    for &i in &exprs {
        if !declared.contains(&i) { return Err(format!("no declaration of {}", named(rt, i))); }
    }
    for &i in &levels {
        if rt.elab().m.lmvar_depth(i) != u32::MAX && !lmvars.contains(&i) { return Err(format!("no declaration of universe {i}")); }
    }
    if !exact { return Ok(()); }

    for i in declared.iter() {
        // A context made from nothing has one that was undone only when a root still mentions it.
        if rt.elab().m.undone_mvar(i) && !exprs.contains(&i) { return Err(format!("{} was undone", named(rt, i))); }
        entry(rt, context, i).map_err(|wrong| format!("{}: {wrong}", named(rt, i)))?;
        let el = &rt.elab().m;
        if open.contains(&i) != (el.assignment(i).is_none() && el.delayed(i).is_none()) { return Err(format!("whether {} is open", named(rt, i))); }
    }
    for i in lmvars.iter() {
        if rt.elab().m.undone_lmvar(i) && !levels.contains(&i) { return Err(format!("universe {i} was undone")); }
        level_entry(rt, context, i).map_err(|wrong| format!("universe {i}: {wrong}"))?;
        if lopen.contains(&i) != rt.elab().m.lassignment(i).is_none() { return Err(format!("whether universe {i} is open")); }
    }
    // Every entry belongs to one of them.
    let count = |map: Ref<'_, PhmNode<lean::Name, Any>>| { let mut all = Vec::new(); super::super::phm::phm_all(map, &mut all); all.len() };
    let any = |field: usize| context.erase().field(field).downcast::<PhmNode<lean::Name, Any>>().expect("a metavariable map");
    if count(any(mctx::DECLS)) != declared.len() { return Err(format!("{} declarations of {} metavariables", count(any(mctx::DECLS)), declared.len())); }
    if count(any(mctx::LDECLS)) != lmvars.len() { return Err(format!("{} declarations of {} universes", count(any(mctx::LDECLS)), lmvars.len())); }
    for field in [mctx::EASSIGNMENT, mctx::DASSIGNMENT] {
        let mut all = Vec::new();
        super::super::phm::phm_all(any(field), &mut all);
        for (id, _) in all {
            if !rt.host.hs.known_mvar(id, false).is_some_and(|i| declared.contains(&i)) { return Err("an assignment of a metavariable it doesn't have".into()); }
        }
    }
    Ok(())
}

fn named<C: Core>(rt: &mut Rt<MetaHost<C>>, i: u32) -> String {
    let d = rt.elab().m.mdecl(i).clone();
    let (name, ty) = (rt.elab().m.st_ref().names.display(d.user_name).to_string(), if d.declared() { rt.elab().show(d.ty) } else { "undeclared".into() });
    format!("?{i} {name} : {ty}")
}

/// What is wrong with the entries of metavariable `i`.
fn entry<C: Core>(rt: &mut Rt<MetaHost<C>>, context: Ref<'_, lean::MetavarContext>, i: u32) -> Result<(), String> {
    use super::super::phm::{id_value, name_value};
    let decl: MVarDecl = rt.elab().m.mdecl(i).clone();
    if !decl.declared() { return Err("without a declaration in the engine".into()); }
    let Some(id) = rt.host.hs.mvar_name.get(&i).map(|key| key.clone().into_inner()) else { return Err("without a Lean name".into()) };
    let id = id.borrow();
    if rt.host.hs.known_mvar(id, false) != Some(i) { return Err("its Lean name is another's".into()); }
    let Some(d) = id_value(context.decls(), id) else { return Err("declared, but not in the map".into()) };
    let name = native_name_ref(&mut rt.host, d.user_name());
    if name != decl.user_name { return Err("its user name".into()); }
    if !name.is_anon() {
        let holder = name_value(context.user_names(), d.user_name()).and_then(|id| rt.host.hs.known_mvar(id, false));
        let declared = &rt.host.sync.versions.last().expect("the context").declared;
        let engine = rt.host.elab_ref().m.find_user_mvar(name).filter(|j| declared.contains(j));
        if engine.is_some_and(|j| holder != Some(j)) || holder.is_none_or(|j| engine.is_none() && j < i) { return Err(format!("its user name means {holder:?} for {engine:?}")); }
    }
    if d.kind() != kind_byte(decl.kind) as u8 { return Err("its kind".into()); }
    if d.depth().to_machine::<u32>() != Some(decl.depth) { return Err("its depth".into()); }
    if num_scope_args(d).ok() != Some(decl.num_scope_args) { return Err("its scope arguments".into()); }
    same_context(rt, d.lctx(), decl.lctx)?;
    same_term(rt, d.type_(), decl.ty, decl.lctx, "its type")?;
    let (value, delayed) = (rt.elab().m.assignment(i), rt.elab().m.delayed(i).cloned());
    match (id_value(context.e_assignment(), id), value) {
        (None, None) => {}
        (Some(v), Some(value)) => same_term(rt, v, value, decl.lctx, "its value")?,
        (v, _) => return Err(format!("assigned: {}, in the engine: {}", v.is_some(), value.is_some())),
    }
    match (id_value(context.d_assignment(), id), delayed) {
        (None, None) => {}
        (Some(v), Some(d)) => {
            let pending = rt.host.hs.known_mvar(v.mvar_id_pending(), false);
            if pending != Some(d.pending) || v.fvars().iter().count() != d.fvars.len() { return Err("its delayed assignment".into()); }
        }
        (v, d) => return Err(format!("delayed: {}, in the engine: {}", v.is_some(), d.is_some())),
    }
    Ok(())
}

fn level_entry<C: Core>(rt: &mut Rt<MetaHost<C>>, context: Ref<'_, lean::MetavarContext>, i: u32) -> Result<(), String> {
    use super::super::phm::id_value;
    let Some(id) = rt.host.hs.lmvar_name.get(&i).map(|key| key.clone().into_inner()) else { return Err("without a Lean name".into()) };
    let id = id.borrow();
    let Some(d) = id_value(context.l_decls(), id) else { return Err("declared, but not in the map".into()) };
    let depth = nat_field(d.erase(), 0).ok().and_then(|n| n.to_machine::<u32>());
    if depth != Some(rt.elab().m.lmvar_depth(i)) { return Err("its depth".into()); }
    let value = rt.elab().m.lassignment(i);
    let known = match id_value(context.l_assignment(), id) {
        None => None,
        Some(l) => Some(super::super::handles::to_level(&mut rt.host, l.erase()).map_err(|Trap(t)| t)?),
    };
    if known != value { return Err("its value".into()); }
    Ok(())
}

fn same_term<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref<'_, lean::Expr>, e: Expr, c: Ctx, what: &str) -> Result<(), String> {
    let found = to_expr(&mut rt.host, c, o.erase()).map_err(|Trap(t)| t)?;
    if found == e { return Ok(()); }
    Err(format!("{what} is {} for {}", rt.elab().show(found), rt.elab().show(e)))
}

/// Whether Lean's local context `l` has the locals of engine context `c`: their IDs, user names and types.
fn same_context<C: Core>(rt: &mut Rt<MetaHost<C>>, l: Ref<'_, lean::LocalContext>, c: Ctx) -> Result<(), String> {
    if rt.host.sync.locals.lctx_of.get(&c.0).is_some_and(|known| known.borrow().same(l)) { return Ok(()); }
    let mut slots = Vec::new();
    pa_elems(l.decls(), &mut slots);
    let decls: Vec<_> = slots.into_iter().filter_map(|slot| slot.get()).collect();
    let locals = rt.elab().m.ctx_named(c);
    if decls.len() != locals.len() { return Err(format!("{} locals for {}", decls.len(), locals.len())); }
    for (d, (x, name)) in decls.into_iter().zip(locals) {
        let parts = decl_parts(d);
        if !fvar_name(&mut rt.host, x).borrow().eq(parts.id) { return Err("another local".into()); }
        if native_name_ref(&mut rt.host, parts.user_name) != name { return Err("a local's user name".into()); }
        let ty = rt.elab().m.fdecl(x).ty;
        same_term(rt, parts.ty, ty, c, "a local's type")?;
    }
    Ok(())
}
