//! A check of the metavariable contexts that Lean code starts from, which tests ask for (LEAP_TEST_CHECK_CONTEXTS): what a
//! context must have is worked out from the engine alone, as for one made from nothing, without what is known of earlier
//! contexts. So a context that was continued wrongly stops the run where it is made, and not only where its error shows.
use super::*;
use super::super::phm::{id_value, phm_all};
use crate::meta::projection::Reach;
use std::collections::BTreeSet;

pub(super) fn enabled() -> bool {
    static ENABLED: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var_os("LEAP_TEST_CHECK_CONTEXTS").is_some());
    *ENABLED
}

/// Panic unless `context`, which a frame starts with in `lctx`, has every metavariable that `roots` and the locals reach,
/// and each of its entries is the engine's now.
pub(super) fn frame<C: Core>(rt: &mut Rt<MetaHost<C>>, context: Ref<'_, lean::MetavarContext>, roots: &[Expr], lctx: Ctx, continued: bool) {
    if let Err(difference) = difference(rt, context, roots, lctx, true) {
        panic!("LEAP_TEST_CHECK_CONTEXTS: a frame's context, {}: {difference}", if continued { "continued" } else { "made from nothing" });
    }
}

/// Panic unless `context`, which a callback starts with in `lctx`, has every metavariable that `roots` and the locals
/// reach. Lean code can have given the others another value than the engine's.
pub(super) fn callback<C: Core>(rt: &mut Rt<MetaHost<C>>, context: Ref<'_, lean::MetavarContext>, roots: &[Expr], lctx: Ctx) {
    if let Err(difference) = difference(rt, context, roots, lctx, false) { panic!("LEAP_TEST_CHECK_CONTEXTS: a callback's context: {difference}"); }
}

/// What is wrong with `context`, the top version's: all its entries have to be the engine's when it is `exact`.
pub(super) fn difference<C: Core>(rt: &mut Rt<MetaHost<C>>, context: Ref<'_, lean::MetavarContext>, roots: &[Expr], lctx: Ctx, exact: bool) -> Result<(), String> {
    // Conversions ask for universes, which the next write-back would declare.
    let inputs = std::mem::take(&mut rt.host.sync.inputs);
    let top = rt.host.sync.versions.last().expect("the context to check").retained();
    let found = Check { context, top, contexts: FxHashSet::default() }.run(rt, roots, lctx, exact);
    rt.host.sync.inputs = inputs;
    found
}

struct Check<'a, P> {
    context: Ref<'a, lean::MetavarContext>,
    top: Version<P>,
    /// Lean's local contexts that were compared, each with its engine context.
    contexts: FxHashSet<(usize, Ctx)>,
}

fn ensure(holds: bool, what: impl FnOnce() -> String) -> Result<(), String> {
    if holds { Ok(()) } else { Err(what()) }
}

fn trapped<T>(r: R<T>) -> Result<T, String> {
    r.map_err(|Trap(t)| t)
}

impl<P: Clone> Check<'_, P> {
    fn run<C: Core<Point = P>>(&mut self, rt: &mut Rt<MetaHost<C>>, roots: &[Expr], lctx: Ctx, exact: bool) -> Result<(), String> {
        let context = self.context;
        ensure(same_maps(self.top.context(), context), || "not the top version's".into())?;
        let depths = (context.depth().to_machine::<u32>(), context.level_assign_depth().to_machine::<u32>());
        let el = &rt.elab().m;
        ensure(depths == (Some(el.mctx_depth()), Some(el.level_floor())), || format!("depths {depths:?}"))?;

        let mut terms = roots.to_vec();
        local_roots(&rt.elab().m, lctx, |term| terms.push(term));
        let Reach { exprs, levels, .. } = crate::meta::projection::reachable(&mut rt.elab().m, terms, &[], |_| true, |_| false);
        for &i in &exprs {
            let id = rt.host.hs.mvar_name.get(&i).map(|key| key.clone().into_inner());
            let has = self.top.declared.contains(&i) && id.is_some_and(|id| id_value(context.decls(), id.borrow()).is_some());
            ensure(has, || format!("no declaration of {}", named(rt, i)))?;
        }
        for &i in &levels {
            if rt.elab().m.lmvar_depth(i) == u32::MAX { continue; }
            let id = rt.host.hs.lmvar_name.get(&i).map(|key| key.clone().into_inner());
            let has = self.top.lmvars.contains(&i) && id.is_some_and(|id| id_value(context.l_decls(), id.borrow()).is_some());
            ensure(has, || format!("no declaration of universe {i}"))?;
        }
        if !exact { return Ok(()); }

        // Each variable's entries. One that was undone is there only when a root still mentions it.
        let (mut open, mut lopen, mut names) = (Vec::new(), Vec::new(), BTreeSet::new());
        for i in self.top.declared.clone().iter() {
            ensure(!rt.elab().m.undone_mvar(i) || exprs.contains(&i), || format!("{} was undone", named(rt, i)))?;
            self.expr(rt, i).map_err(|wrong| format!("{}: {wrong}", named(rt, i)))?;
            let el = &rt.elab().m;
            if el.assignment(i).is_none() && el.delayed(i).is_none() { open.push(i); }
            let name = el.mdecl(i).user_name;
            if !name.is_anon() { names.insert(name); }
        }
        for i in self.top.lmvars.clone().iter() {
            ensure(!rt.elab().m.undone_lmvar(i) || levels.contains(&i), || format!("universe {i} was undone"))?;
            self.level(rt, i).map_err(|wrong| format!("universe {i}: {wrong}"))?;
            if rt.elab().m.lassignment(i).is_none() { lopen.push(i); }
        }
        ensure(self.top.open.iter().eq(open), || "the open metavariables".into())?;
        ensure(self.top.lopen.iter().eq(lopen), || "the open universes".into())?;

        // And no others: a user name is the engine's variable of that name, or one that has it when the context lacks that.
        let mut found = Vec::new();
        phm_all(context.user_names(), &mut found);
        ensure(found.len() == names.len(), || format!("{} user names for {}", found.len(), names.len()))?;
        for (name, id) in found {
            let (name, holder) = (native_name_ref(&mut rt.host, name), rt.host.hs.known_mvar(id, false));
            let el = &rt.elab().m;
            let engine = el.find_user_mvar(name).filter(|i| self.top.declared.contains(i));
            let right = holder.is_some_and(|i| engine.map_or(self.top.declared.contains(&i) && el.mdecl(i).user_name == name, |engine| i == engine));
            ensure(right, || format!("a user name means {holder:?}, in the engine {engine:?}"))?;
        }
        let keys = |field: usize| {
            let map = context.erase().field(field).downcast::<PhmNode<lean::Name, Any>>().expect("a metavariable map");
            let mut all = Vec::new();
            phm_all(map, &mut all);
            all.into_iter().map(|(id, _)| id).collect::<Vec<_>>()
        };
        for (field, level) in [(mctx::DECLS, false), (mctx::EASSIGNMENT, false), (mctx::DASSIGNMENT, false), (mctx::LDECLS, true), (mctx::LASSIGNMENT, true)] {
            let ids = if level { &self.top.lmvars } else { &self.top.declared };
            for id in keys(field) {
                ensure(rt.host.hs.known_mvar(id, level).is_some_and(|i| ids.contains(&i)), || format!("an entry of field {field} that is no variable's"))?;
            }
        }
        Ok(())
    }

    /// What is wrong with the entries of metavariable `i`.
    fn expr<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, i: u32) -> Result<(), String> {
        let context = self.context;
        let decl = rt.elab().m.mdecl(i).clone();
        ensure(decl.declared(), || "without a declaration in the engine".into())?;
        let id = rt.host.hs.mvar_name.get(&i).map(|key| key.clone().into_inner()).ok_or("without a Lean name")?;
        let id = id.borrow();
        ensure(rt.host.hs.known_mvar(id, false) == Some(i), || "its Lean name is another's".into())?;
        let d = id_value(context.decls(), id).ok_or("declared, but not in the map")?;
        ensure(native_name_ref(&mut rt.host, d.user_name()) == decl.user_name, || "its user name".into())?;
        ensure(d.kind() == kind_byte(decl.kind) as u8, || "its kind".into())?;
        ensure(d.depth().to_machine::<u32>() == Some(decl.depth), || "its depth".into())?;
        ensure(num_scope_args(d).ok() == Some(decl.num_scope_args), || "its scope arguments".into())?;
        let index = d.index_().to_machine::<usize>();
        ensure(index.is_some() && index == rt.host.sync.expr_indices.index(i, decl.index), || format!("its index {index:?}"))?;
        ensure(index < context.mvar_counter().to_machine::<usize>(), || "its index is past the counter".into())?;
        self.locals(rt, d.lctx(), decl.lctx)?;
        same_term(rt, d.type_(), decl.ty, decl.lctx, "its type")?;
        match (id_value(context.e_assignment(), id), rt.elab().m.assignment(i)) {
            (None, None) => {}
            (Some(v), Some(value)) => same_term(rt, v, value, decl.lctx, "its value")?,
            (v, value) => return Err(format!("assigned: {}, in the engine: {}", v.is_some(), value.is_some())),
        }
        let delayed = rt.elab().m.delayed(i).cloned();
        match (id_value(context.d_assignment(), id), delayed) {
            (None, None) => {}
            (Some(v), Some(d)) => {
                ensure(rt.host.hs.known_mvar(v.mvar_id_pending(), false) == Some(d.pending), || "its delayed assignment's goal".into())?;
                // A local's other declaration in the goal's context has the same Lean name.
                let fvars = v.fvars();
                ensure(fvars.len() == d.fvars.len(), || "its delayed assignment's variables".into())?;
                for (x, &expected) in fvars.iter().zip(d.fvars.iter()) {
                    let expected = fvar_name(&mut rt.host, expected);
                    let lean::ExprView::Fvar(x) = trapped(x.view(rt))? else { return Err("its delayed assignment's variables".into()) };
                    ensure(trapped(x.fvar_id(rt))?.eq(expected.borrow()), || "its delayed assignment's variables".into())?;
                }
            }
            (v, d) => return Err(format!("delayed: {}, in the engine: {}", v.is_some(), d.is_some())),
        }
        Ok(())
    }

    fn level<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, i: u32) -> Result<(), String> {
        let context = self.context;
        let id = rt.host.hs.lmvar_name.get(&i).map(|key| key.clone().into_inner()).ok_or("without a Lean name")?;
        let id = id.borrow();
        ensure(rt.host.hs.known_mvar(id, true) == Some(i), || "its Lean name is another's".into())?;
        let d = id_value(context.l_decls(), id).ok_or("declared, but not in the map")?.erase();
        let lean = rt.elab().m.lmvar_decl(i).index;
        ensure(trapped(nat_field(d, 0))?.to_machine::<u32>() == Some(rt.elab().m.lmvar_depth(i)), || "its depth".into())?;
        let index = trapped(nat_field(d, 1))?.to_machine::<usize>();
        ensure(index.is_some() && index == rt.host.sync.level_indices.index(i, lean), || format!("its index {index:?}"))?;
        ensure(index < context.lmvar_counter().to_machine::<usize>(), || "its index is past the counter".into())?;
        let known = match id_value(context.l_assignment(), id) {
            None => None,
            Some(l) => Some(trapped(super::super::handles::to_level(&mut rt.host, l.erase()))?),
        };
        ensure(known == rt.elab().m.lassignment(i), || "its value".into())
    }

    /// Whether Lean's local context `l` has the locals of engine context `c`, as they are now.
    fn locals<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, l: Ref<'_, lean::LocalContext>, c: Ctx) -> Result<(), String> {
        if !self.contexts.insert((l.addr(), c)) { return Ok(()); }
        let mut slots = Vec::new();
        pa_elems(l.decls(), &mut slots);
        let decls: Vec<_> = slots.into_iter().filter_map(|slot| slot.get()).collect();
        let locals = rt.elab().m.ctx_named(c);
        ensure(decls.len() == locals.len(), || format!("{} locals for {}", decls.len(), locals.len()))?;
        // From the last one, as the engine's contexts are linked.
        let mut at = c;
        for (d, (x, name)) in decls.into_iter().zip(locals).rev() {
            let parts = decl_parts(d);
            ensure(fvar_name(&mut rt.host, x).borrow().eq(parts.id), || "another local".into())?;
            ensure(native_name_ref(&mut rt.host, parts.user_name) == name, || "a local's user name".into())?;
            let (ty, val) = { let d = rt.elab().m.fdecl(x); (d.ty, d.val) };
            same_term(rt, parts.ty, ty, at, "a local's type")?;
            match (parts.val, val) {
                (None, None) => ensure(parts.bi == rt.elab().m.local_bi(at, x), || "a local's binder".into())?,
                (Some(v), Some(val)) => same_term(rt, v, val, at, "a local's value")?,
                (v, _) => return Err(format!("a local with a value: {}", v.is_some())),
            }
            at = rt.elab().m.ctx_tail(at).expect("a local's context").0;
        }
        Ok(())
    }
}

fn same_term<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref<'_, lean::Expr>, e: Expr, c: Ctx, what: &str) -> Result<(), String> {
    let found = trapped(to_expr(&mut rt.host, c, o.erase()))?;
    if found == e { return Ok(()); }
    // The same local can have several declarations in the engine.
    let m = &mut rt.elab().m;
    let (found, e) = (m.fvars_in_context(c, found), m.fvars_in_context(c, e));
    let Some((a, b)) = first_difference(m.st_ref(), found, e) else { return Ok(()) };
    let nodes = format!("{:?} for {:?}", m.st_ref().get(a), m.st_ref().get(b));
    Err(format!("{what} has {nodes}: {} for {}", rt.elab().show(a), rt.elab().show(b)))
}

/// The innermost subterms at one place where the two terms differ.
fn first_difference(st: &crate::env::Store, a: Expr, b: Expr) -> Option<(Expr, Expr)> {
    if a == b { return None; }
    let pairs = match (st.get(a), st.get(b)) {
        (E::App(f, x), E::App(g, y)) => vec![(f, g), (x, y)],
        (E::Lam(n, i, t, v), E::Lam(k, j, u, w)) | (E::Pi(n, i, t, v), E::Pi(k, j, u, w)) if (n, i) == (k, j) => vec![(t, u), (v, w)],
        (E::Let(n, t, v, x, i), E::Let(k, u, w, y, j)) if (n, i) == (k, j) => vec![(t, u), (v, w), (x, y)],
        (E::Proj(n, i, x), E::Proj(k, j, y)) if (n, i) == (k, j) => vec![(x, y)],
        (E::MData(k, x), E::MData(l, y)) if k == l => vec![(x, y)],
        _ => vec![],
    };
    pairs.into_iter().find_map(|(a, b)| first_difference(st, a, b)).or(Some((a, b)))
}

fn named<C: Core>(rt: &mut Rt<MetaHost<C>>, i: u32) -> String {
    let d = rt.elab().m.mdecl(i).clone();
    let (name, ty) = (rt.elab().m.st_ref().names.display(d.user_name), if d.declared() { rt.elab().show(d.ty) } else { "undeclared".into() });
    format!("?{i} {name} : {ty}")
}
