//! Command scopes between the native elaborator and Lean code. A command Lean code runs sees the scopes of the code that
//! runs it and leaves its changes there (`Command.State.scopes`, innermost first): the native scope stack goes to
//! Lean's list in a command's frame, and Lean's list replaces the native stack while a command Lean code runs is
//! elaborated (`enter_state`, `leave_state`) and when a Lean command returns. The fields Lean's scopes do not hold
//! (active namespaces, local instances and attribute entries, local macros) are the environment's: they stay the native
//! scope's of the same depth, or are the enclosing scope's for a new one.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::{syntax, MetaHost};
use crate::core::Core;
use crate::elab::{Elab, OpenDecl, Scope, command::OuterScope};
use crate::shared::Shared;
use crate::name::Name;
use lean_rt::{interp::{R, Rt}, obj::{Obj, Ref}, view::{Array, List, StRef, Str}, views::{self as lean, OpenDeclView}};

type H<C> = MetaHost<C>;

/// A scope around the current one with Lean's object of it and the list that starts there: its identity and header.
pub(super) type OuterList = (u64, Name, Obj<lean::CommandScope>, Obj<List<lean::CommandScope>>);

fn name_list<C: Core>(h: &mut H<C>, ns: &[Name]) -> Obj<List<lean::Name>> {
    ns.iter().rev().fold(Obj::list_of(std::iter::empty()), |l, &n| Obj::<List<lean::Name>>::cons(syntax::lean_name_owned(h, n), l))
}

/// Lean's `openDecls` (newest first) of the native `opens` (oldest first).
pub(super) fn open_decls<C: Core>(h: &mut H<C>, opens: &[OpenDecl]) -> Obj<List<lean::OpenDecl>> {
    let mut l = Obj::list_of(std::iter::empty());
    for o in opens {
        let d = match o {
            OpenDecl::Simple(ns, exs) => Obj::simple(syntax::lean_name_owned(h, *ns), name_list(h, exs)),
            OpenDecl::Explicit(id, decl) => Obj::explicit(syntax::lean_name_owned(h, *id), syntax::lean_name_owned(h, *decl)),
        };
        l = Obj::<List<lean::OpenDecl>>::cons(d, l);
    }
    l
}

/// Lean's `openDecls` (newest first) of the native `opens` (oldest first), cached by `std::sync::Arc` identity.
pub(super) fn open_decls_cached<C: Core>(h: &mut H<C>, opens: &std::sync::Arc<Vec<OpenDecl>>) -> Obj<List<lean::OpenDecl>> {
    if let Some((cached, list)) = &h.open_decls_cache && std::sync::Arc::ptr_eq(cached, opens) {
        return list.clone();
    }
    let list = open_decls(h, opens);
    h.open_decls_cache = Some((opens.clone(), list.clone()));
    list
}

/// The names of the Lean `List Name` `l` (borrowed).
pub(super) fn names_of<C: Core>(h: &mut H<C>, l: Ref<List<lean::Name>>) -> Vec<Name> {
    l.iter().map(|n| syntax::native_name_ref(h, n)).collect()
}

/// The header a scope was opened with as Lean has it: the component (`namespace A.B` opens `A`, then `B`).
fn header_string<C: Core>(h: &mut H<C>, header: Name) -> String {
    h.elab_held().m.st_ref().names.last_str(header).unwrap_or("").to_string()
}

/// Lean's `Scope` of the native `scope`, opened with `header`.
fn to_lean<C: Core>(rt: &mut Rt<H<C>>, header: Name, scope: &Scope) -> R<Obj<lean::CommandScope>> {
    let h = header_string(&mut rt.host, header);
    let opts = super::options::of_scope(rt, &scope.options)?;
    let ns = syntax::lean_name_owned(&mut rt.host, scope.ns);
    let opens = open_decls_cached(&mut rt.host, &scope.opens);
    let levels = scope.univs.iter().fold(Obj::list_of(std::iter::empty()), |l, &n| Obj::<List<lean::Name>>::cons(syntax::lean_name_owned(&mut rt.host, n), l));
    let (decls, uids) = super::frame::section_variables_of(rt, &scope.var_decls, &scope.var_uids);
    let included = name_list(&mut rt.host, &scope.includes);
    let omitted = name_list(&mut rt.host, &scope.omits);
    lean_rt::calls::mk_scope(rt, Obj::<Str>::string_of(&h), opts, ns, opens, levels, decls, uids, included, omitted,
        scope.noncomputable, scope.public, scope.meta, scope.expose)
}

/// The header of the native current scope.
fn current_header<C: Core>(rt: &mut Rt<H<C>>) -> Name {
    rt.elab().command.scopes.last().map_or(Name::ANON, |o| o.header)
}

/// The current native scope's header as Lean has it.
pub(super) fn current_header_string<C: Core>(rt: &mut Rt<H<C>>) -> String {
    let h = current_header(rt);
    header_string(&mut rt.host, h)
}

/// The scopes around the native current one, innermost first: the tail of Lean's `scopes`. Reuses the cached prefix
/// across pushes, pops, and unchanged outer scopes.
pub(super) fn outer<C: Core>(rt: &mut Rt<H<C>>) -> R<Obj<List<lean::CommandScope>>> {
    let keys: Vec<(u64, Name)> = {
        let e = rt.elab();
        (0..e.command.scopes.len())
            .map(|d| (e.command.scopes[d].id, if d == 0 { Name::ANON } else { e.command.scopes[d - 1].header }))
            .collect()
    };
    let keep = rt.host.outer_scopes.iter().zip(&keys).take_while(|(c, (id, header))| c.0 == *id && c.1 == *header).count();
    rt.host.outer_scopes.truncate(keep);
    if keep == keys.len() {
        return Ok(rt.host.outer_scopes.last().map_or_else(|| Obj::list_of(std::iter::empty()), |c| c.3.clone()));
    }
    let tail_scopes: Vec<(u64, Name, Shared<Scope>)> = {
        let e = rt.elab();
        (keep..keys.len()).map(|d| (keys[d].0, keys[d].1, e.command.scopes[d].saved.clone())).collect()
    };
    let mut l = rt.host.outer_scopes.last().map_or_else(|| Obj::list_of(std::iter::empty()), |c| c.3.clone());
    for (id, header, scope) in &tail_scopes {
        let s = to_lean(rt, *header, scope)?;
        l = Obj::<List<lean::CommandScope>>::cons(s.clone(), l);
        rt.host.outer_scopes.push((*id, *header, s, l.clone()));
    }
    Ok(l)
}

/// Lean's `scopes` of the native stack, innermost first.
pub(super) fn all<C: Core>(rt: &mut Rt<H<C>>) -> R<Obj<List<lean::CommandScope>>> {
    let header = current_header(rt);
    let scope = rt.elab().command.scope.clone();
    let current = to_lean(rt, header, &scope)?;
    let rest = outer(rt)?;
    Ok(Obj::<List<lean::CommandScope>>::cons(current, rest))
}

/// A native scope stack: the current scope and those around it, and what the outermost one is (`OuterScope::opening`).
type Stack = (Shared<Scope>, Shared<Vec<OuterScope>>, u64);

fn stack<C: Core>(elab: &Elab<C>) -> Stack {
    (elab.command.scope.clone(), elab.command.scopes.clone(), elab.command.outermost_opening)
}

fn install<C: Core>(elab: &mut Elab<C>, stack: Stack) {
    (elab.command.scope, elab.command.scopes, elab.command.outermost_opening) = stack;
}

/// The scopes of the running top-level command, by what they are (`OuterScope::opening`), whatever list of Lean's they
/// are in: Lean keeps their local entries in the environment (`ScopedEnvExtension`'s state stack), so an environment
/// that Lean code goes back to has them again, also under another list of scopes, or under one that was changed since.
#[derive(Default)]
pub(super) struct Opened {
    /// Each with the local entries of all environments that have it, those of the selected one visible.
    scopes: rustc_hash::FxHashMap<u64, Shared<Scope>>,
}

/// Which of the scopes open in an environment a native stack has.
enum Innermost {
    /// The innermost ones. Its list can have more scopes than the environment: Lean code changes them separately.
    Environments,
    /// Those from the stack's own innermost one, if the environment has it. Lean code that opened others in it since
    /// has no native scopes of them, and Lean's environment says what they add.
    Own,
}

/// Keep the native scopes as they are now, before the native stack becomes another one.
pub(super) fn keep<C: Core>(rt: &mut Rt<H<C>>) {
    let (current, outer, mut opening) = stack(rt.elab());
    let scopes = &mut rt.host.opened.scopes;
    for o in outer.iter() {
        scopes.insert(opening, o.saved.clone());
        opening = o.opening;
    }
    scopes.insert(opening, current);
}

/// Give the native stack the scopes open in the environment `env`: which they are and their local entries.
fn follow_environment<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, innermost: Innermost) {
    let open = super::env::open_scopes(rt, env);
    let visibility: rustc_hash::FxHashMap<_, _> = super::env::record_layer_visibility(rt).into_iter().collect();
    let (mut current, mut outer, mut outermost) = stack(rt.elab());
    let own = outer.last().map_or(outermost, |o| o.opening);
    let len = match innermost {
        Innermost::Environments => open.len(),
        Innermost::Own => open.iter().rposition(|&o| o == own).map_or(open.len(), |i| i + 1),
    };
    let (scopes, beyond) = (&rt.host.opened.scopes, &rt.host.elab_ref().environment_scopes.beyond);
    let entries = |scope: &mut Shared<Scope>, at: usize| {
        // One that no command ran in yet starts with the entries of the scope around it.
        let Some(kept) = open[..=at].iter().rev().find_map(|opening| scopes.get(opening).or_else(|| beyond.get(opening))) else { return };
        if Shared::ptr_eq(scope, kept) { return; }
        scope.take_local_entries(kept);
        scope.select_layers(&|layer| visibility.get(&layer).copied());
    };
    let mut at = (0..len).rev();
    if let Some(i) = at.next() { entries(&mut current, i); set_opening(&mut outer, &mut outermost, 0, open[i]); }
    for depth in 0..outer.len() {
        let Some(i) = at.next() else { break };
        let saved = outer.len() - 1 - depth;
        entries(&mut outer[saved].saved, i);
        set_opening(&mut outer, &mut outermost, depth + 1, open[i]);
    }
    let e = rt.elab();
    install(e, (current, outer, outermost));
    e.command.scope.sync(&mut e.m);
}

/// The `depth`th scope from the innermost one is `opening`.
fn set_opening(outer: &mut Shared<Vec<OuterScope>>, outermost: &mut u64, depth: usize, opening: u64) {
    match outer.len().checked_sub(depth + 1) {
        Some(at) => if outer[at].opening != opening { outer[at].opening = opening; },
        None => *outermost = opening,
    }
}

/// The native scopes around a command that Lean code runs (`enter_state`).
pub(super) struct Caller {
    stack: Stack,
    /// Lean's lists of them (`MetaHost::outer_scopes`).
    lists: Vec<OuterList>,
    /// `EnvironmentScopes::on_own_state` around the command.
    on_own_state: bool,
}

/// Go over to the command state `state` for a command that Lean code runs on it. `set_native` and `follow_command` then
/// take the state's scopes, once its environment is selected.
pub(super) fn enter_state<C: Core>(rt: &mut Rt<H<C>>, state: Ref<'_, StRef<lean::CommandState>>) -> Caller {
    keep(rt);
    let lists = rt.host.outer_scopes.clone();
    let stack = stack(rt.elab());
    if let Some(frame) = &mut rt.host.scope_frame {
        frame.original.get_or_insert_with(|| stack.clone());
    }
    let own = !rt.host.scope_frame.as_ref().is_some_and(|frame| frame.state.as_ref().is_some_and(|s| s.borrow().same(state)));
    let scopes = &mut rt.elab().environment_scopes;
    let on_own_state = scopes.on_own_state;
    scopes.on_own_state |= own;
    Caller { stack, lists, on_own_state }
}

/// The native scopes that `set_native` made of a command state's list are those of its environment `env`.
pub(super) fn follow<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>) {
    follow_environment(rt, env, Innermost::Environments);
}

/// Return to the scopes around the command from those that it left in `state`: what the command changed in the
/// environment is in force where the state's code goes on.
pub(super) fn leave_state<C: Core>(rt: &mut Rt<H<C>>, state: Ref<'_, StRef<lean::CommandState>>, caller: Caller) {
    keep(rt);
    let Caller { stack, lists, on_own_state } = caller;
    let e = rt.elab();
    e.environment_scopes.on_own_state = on_own_state;
    install(e, stack);
    rt.host.outer_scopes = lists;
    let now = state.get_owned();
    follow_environment(rt, now.borrow().env(), Innermost::Own);
}

/// Run `f` once the command has ended (its linters): the scopes of the file are as before it then, whatever commands it ran.
pub(super) fn after_command<C: Core, T>(rt: &mut Rt<H<C>>, f: impl FnOnce(&mut Rt<H<C>>) -> T) -> T {
    let (stack, lists, mark) = (stack(rt.elab()), rt.host.outer_scopes.clone(), rt.elab().environment_scopes.mark());
    let result = f(rt);
    let e = rt.elab();
    e.environment_scopes.truncate(mark);
    install(e, stack);
    e.command.scope.sync(&mut e.m);
    rt.host.outer_scopes = lists;
    end_command(rt);
    result
}

/// A command of the file ended. Its scopes are the innermost ones of the environment that it leaves, which can have more:
/// code of the command, a tactic for example, can open a section on a command state of its own, or in the environment alone.
pub(super) fn end_with_environment<C: Core>(rt: &mut Rt<H<C>>) {
    let module = rt.elab().module;
    let Ok(env) = super::env::environment(rt, module) else { return };
    let env = env.ref_handle();
    keep(rt);
    follow(rt, env);
    let visibility: rustc_hash::FxHashMap<_, _> = super::env::record_layer_visibility(rt).into_iter().collect();
    let (_, outer, outermost) = stack(rt.elab());
    let open = super::env::open_scopes(rt, env);
    let own = |opening: u64| opening == outermost || outer.iter().any(|o| o.opening == opening);
    let mut beyond = rustc_hash::FxHashMap::default();
    for opening in open.into_iter().filter(|&opening| !own(opening)) {
        let kept = rt.host.opened.scopes.get(&opening).or_else(|| rt.host.elab_ref().environment_scopes.beyond.get(&opening));
        let Some(mut scope) = kept.cloned() else { continue };
        scope.select_layers(&|layer| visibility.get(&layer).copied());
        beyond.insert(opening, scope);
    }
    let lean = super::env::lean_scope_changes(rt, env).map_or_else(Vec::new, |changes| changes.to_vec());
    let scopes = &mut rt.elab().environment_scopes;
    (scopes.beyond, scopes.lean) = (beyond, lean);
    super::env::forget_module_changes(rt);
    rt.host.opened = Opened::default();
}

/// Lean code of a top-level command ended: forget the scopes that it ran in. When the environment can have others than the
/// command, the command's end needs them (`end_with_environment`).
pub(super) fn end_command<C: Core>(rt: &mut Rt<H<C>>) {
    if rt.host.scope_frame.is_none() && !rt.host.elab_ref().environment_scopes.differs() { rt.host.opened = Opened::default(); }
}

/// The namespace and `open`s in which names resolve.
pub(super) type Names = (Name, std::sync::Arc<Vec<OpenDecl>>);

/// Resolve names as the Core reader `ctx` does: what they resolved in before, for `set_names` after.
pub(super) fn enter_names<C: Core>(rt: &mut Rt<H<C>>, ctx: Ref<'_, lean::CoreColdContext>) -> Names {
    let ns = syntax::native_name_ref(&mut rt.host, ctx.curr_namespace());
    let opens = match &rt.host.open_decls_cache {
        Some((native, lean)) if lean.borrow().same(ctx.open_decls()) => native.clone(),
        _ => std::sync::Arc::new(super::term_reader::open_decls(&mut rt.host, ctx.open_decls())),
    };
    set_names(rt, (ns, opens))
}

/// Resolve names in `names`: the ones before.
pub(super) fn set_names<C: Core>(rt: &mut Rt<H<C>>, (ns, opens): Names) -> Names {
    let e = rt.elab();
    let outer = (e.command.scope.ns, e.command.scope.opens.clone());
    // A scope that others share is copied when it is written.
    if ns != outer.0 { e.command.scope.ns = ns; }
    if !std::sync::Arc::ptr_eq(&opens, &outer.1) { e.command.scope.opens = opens; }
    outer
}

/// The native scope stack at a command frame's entry, once a command that Lean code runs has gone over to another.
#[derive(Default)]
pub(super) struct CommandFrame {
    original: Option<Stack>,
    /// The elaborator the frame starts with, until it has the command's state (`start_elaborator`).
    elaborator: Option<Obj>,
    /// The state of the command, whose scopes are the native ones.
    state: Option<Obj<StRef<lean::CommandState>>>,
}

/// The command elaborator `elaborator` for the command frame about to run: a closure that finds the state the frame
/// makes. It is `Command.elabCommand`, whose native replacement starts the frame's elaborator when it is called first
/// (`start_elaborator`).
pub(super) fn frame_elaborator<C: Core>(rt: &mut Rt<H<C>>, elaborator: Obj) -> R<Obj> {
    rt.host.scope_frame.as_mut().expect("a command frame").elaborator = Some(elaborator);
    let start = super::fun(rt, "Lean.Elab.Command.elabCommand");
    super::closure(rt, start)
}

/// The elaborator a command frame starts with, when this call is that start: `state` is the command's from now on.
pub(super) fn start_elaborator<C: Core>(rt: &mut Rt<H<C>>, state: Ref<'_, StRef<lean::CommandState>>) -> Option<Obj> {
    let frame = rt.host.scope_frame.as_mut()?;
    let elaborator = frame.elaborator.take()?;
    frame.state = Some(state.to_owned());
    Some(elaborator)
}

impl CommandFrame {
    pub(super) fn is_unchanged(&self) -> bool {
        self.original.is_none()
    }

    /// The command ran: its state is Lean code's to drop.
    pub(super) fn end_state(&mut self) {
        self.state = None;
    }

    /// Return to the stack at the frame's entry, in the environment `env` then.
    pub(super) fn restore<C: Core>(self, rt: &mut Rt<H<C>>, env: Ref<'_>) {
        let Some(stack) = self.original else { return };
        keep(rt);
        install(rt.elab(), stack);
        follow(rt, env);
    }
}

/// The native stack of Lean's `scopes` (`list`, borrowed, innermost first).
pub(super) fn set_native<C: Core>(rt: &mut Rt<H<C>>, list: Ref<List<lean::CommandScope>>) -> R<crate::meta::R<()>> {
    let base = super::options::of_scope(rt, &Default::default())?;
    let mut lean: Vec<(Ref<'_, lean::CommandScope>, Ref<'_, List<lean::CommandScope>>)> = Vec::new();
    let mut cur = list;
    while let Some((h, t)) = cur.uncons() {
        lean.push((h, cur));
        cur = t;
    }
    lean.reverse();
    let outer_count = lean.len().saturating_sub(1);
    let (old_outer, old_current) = {
        let e = rt.elab();
        (e.command.scopes.clone(), e.command.scope.clone())
    };
    let old_scope = |d: usize| -> Option<&Shared<Scope>> {
        if d < old_outer.len() { Some(&old_outer[d].saved) } else if d == old_outer.len() { Some(&old_current) } else { None }
    };
    let mut stack: Vec<(Name, Shared<Scope>, Option<u64>)> = Vec::with_capacity(lean.len());
    let mut new_outer_cache: Vec<OuterList> = Vec::with_capacity(outer_count);
    for (d, &(s, cell)) in lean.iter().enumerate() {
        if d < outer_count
            && let Some((cid, cheader, cscope, clist)) = rt.host.outer_scopes.get(d)
            && cscope.borrow().same(s)
            && old_outer.get(d).is_some_and(|o| o.id == *cid)
        {
            let id = *cid;
            let header = *cheader;
            new_outer_cache.push((id, header, cscope.clone(), clist.clone()));
            stack.push((header, old_outer[d].saved.clone(), Some(id)));
            continue;
        }
        let mut scope = match old_scope(d) {
            Some(s) => s.clone(),
            None => {
                let mut s = stack.last().map(|x| x.1.clone()).unwrap_or_default();
                s.simp_depth = d;
                s
            }
        };
        scope.options.forward(rt, base.borrow(), s.opts())?;
        scope.expose = lean_rt::calls::scope_exposes(rt, s.to_owned())?;
        let h = &mut rt.host;
        let header = s.header().as_str();
        let header = if header.is_empty() { Name::ANON } else { h.elab_held().m.st().names.str(Name::ANON, header) };
        scope.ns = syntax::native_name_ref(h, s.curr_namespace());
        if let Some((cached_opens, cached_lean)) = &h.open_decls_cache && cached_lean.borrow().same(s.open_decls()) {
            scope.opens = cached_opens.clone();
        } else {
            let mut opens = Vec::new();
            for o in s.open_decls().iter() {
                opens.push(match o.view() {
                    OpenDeclView::Simple(v) => OpenDecl::Simple(syntax::native_name_ref(h, v.ns()), names_of(h, v.except())),
                    OpenDeclView::Explicit(v) => OpenDecl::Explicit(syntax::native_name_ref(h, v.id_()), syntax::native_name_ref(h, v.decl_name())),
                });
            }
            opens.reverse();
            scope.opens = std::sync::Arc::new(opens);
            if d == outer_count {
                h.open_decls_cache = Some((scope.opens.clone(), s.open_decls().to_owned()));
            }
        }
        let mut univs = names_of(h, s.level_names());
        univs.reverse();
        scope.univs = univs;
        let same_vars = h.section_vars.as_ref().is_some_and(|(_, (ds, us))| {
            let ds = ds.borrow();
            let pds = s.var_decls();
            (ds.same(pds) || (ds.len() == pds.len() && ds.iter().zip(pds.iter()).all(|(a, b)| a.same(b))))
                && us.borrow().same(s.var_u_ids())
        });
        if same_vars {
            let (cached_decls, cached_uids) = h.section_vars.as_ref().expect("checked").0.clone();
            let reuse_elab_vars = scope.var_uids == cached_uids
                && scope.var_decls.len() == cached_decls.len()
                && scope.var_decls.iter().zip(&cached_decls).all(|(a, b)| std::sync::Arc::ptr_eq(&a.0, &b.0) && a.1 == b.1);
            scope.var_decls = cached_decls;
            scope.var_uids = cached_uids;
            if !reuse_elab_vars {
                let (decls, uids) = (scope.var_decls.clone(), scope.var_uids.clone());
                scope.vars = match h.elab_held().vars_of_decls(&decls, &uids) {
                    Ok(v) => v,
                    Err(e) => return Ok(Err(e)),
                };
            }
        } else {
            scope.var_decls = s.var_decls().iter().map(|v| syntax::of_lean(h, v.erase())).collect::<R<_>>()?;
            scope.var_uids = s.var_u_ids().iter().map(|v| syntax::native_name_ref(h, v)).collect();
            let (decls, uids) = (scope.var_decls.clone(), scope.var_uids.clone());
            scope.vars = match h.elab_held().vars_of_decls(&decls, &uids) {
                Ok(v) => v,
                Err(e) => return Ok(Err(e)),
            };
            if d == outer_count {
                h.section_vars = Some(((scope.var_decls.clone(), scope.var_uids.clone()), (s.var_decls().to_owned(), s.var_u_ids().to_owned())));
            }
        }
        scope.includes = names_of(h, s.included_vars());
        scope.omits = names_of(h, s.omitted_vars());
        scope.noncomputable = s.is_noncomputable();
        scope.public = s.is_public();
        scope.meta = s.is_meta();
        if d < outer_count {
            let id = h.elab_held().alloc_scope_id();
            new_outer_cache.push((id, header, s.to_owned(), cell.to_owned()));
            stack.push((header, scope, Some(id)));
        } else {
            stack.push((header, scope, None));
        }
    }
    rt.host.outer_scopes = new_outer_cache;
    let e = rt.elab();
    let mut stack = stack.into_iter();
    let (_, mut current, mut current_id) = stack.next().expect("a scope");
    let mut outer = Vec::new();
    for (header, scope, next_id) in stack {
        let id = current_id.unwrap_or_else(|| e.alloc_scope_id());
        let local_attrs_from = e.command.scopes.iter().find(|o| o.id == id).and_then(|o| o.local_attrs_from);
        let opening = match old_outer.get(outer.len()) {
            Some(old) => old.opening,
            None => e.alloc_scope_id(),
        };
        outer.push(OuterScope { id, opening, header, saved: std::mem::replace(&mut current, scope), local_attrs_from });
        current_id = next_id;
    }
    (e.command.scope, e.command.scopes) = (current, outer.into());
    Ok(Ok(()))
}
