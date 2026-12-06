//! Command scopes between the native elaborator and Lean code. A command Lean code runs sees the scopes of the code that
//! runs it and leaves its changes there (`Command.State.scopes`, innermost first): the native scope stack goes to
//! Lean's list in a command's frame, and Lean's list replaces the native stack when a command Lean code runs starts and
//! when a Lean command returns. The fields Lean's scopes do not hold (active namespaces, local instances and attribute
//! entries, local macros) stay the native scope's of the same depth, or are the enclosing scope's for a new one.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::{syntax, MetaHost};
use crate::core::Core;
use crate::elab::{Elab, OpenDecl, Scope, command::OuterScope};
use crate::name::Name;
use lean_rt::{interp::{R, Rt, trap}, obj::{Obj, Ref}, typed::Erased, view::{Array, List, Str}, views::{self as lean, OpenDeclView}};

type H<C> = MetaHost<C>;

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
    let opens = open_decls(&mut rt.host, &scope.opens);
    let levels = scope.univs.iter().fold(Obj::list_of(std::iter::empty()), |l, &n| Obj::<List<lean::Name>>::cons(syntax::lean_name_owned(&mut rt.host, n), l));
    let decls = Obj::<Array<lean::Syntax>>::array_of(scope.var_decls.iter().map(|d| syntax::to_lean_owned(&mut rt.host, d)));
    let uids = Obj::<Array<lean::Name>>::array_of(scope.var_uids.iter().map(|&u| syntax::lean_name_owned(&mut rt.host, u)));
    let included = name_list(&mut rt.host, &scope.includes);
    let omitted = name_list(&mut rt.host, &scope.omits);
    lean_rt::calls::mk_scope(rt, Obj::<Str>::string_of(&h), opts, ns, opens, levels, decls, uids, included, omitted,
        scope.noncomputable, scope.public, scope.meta, scope.expose)
}

/// The header of the native current scope.
fn current_header<C: Core>(rt: &mut Rt<H<C>>) -> Name {
    rt.elab().scopes.last().map_or(Name::ANON, |o| o.header)
}

/// The current native scope's header as Lean has it.
pub(super) fn current_header_string<C: Core>(rt: &mut Rt<H<C>>) -> String {
    let h = current_header(rt);
    header_string(&mut rt.host, h)
}

/// The scopes around the native current one, innermost first: the tail of Lean's `scopes`. Made once per scope stack.
pub(super) fn outer<C: Core>(rt: &mut Rt<H<C>>) -> R<Obj<List<lean::CommandScope>>> {
    let generation = rt.elab().scope_generation;
    if let Some((g, l)) = &rt.host.outer_scopes && *g == generation {
        return Ok(l.clone());
    }
    let stack: Vec<(Name, Scope)> = {
        let e = rt.elab();
        (0..e.scopes.len()).map(|d| (if d == 0 { Name::ANON } else { e.scopes[d - 1].header }, e.scopes[d].saved.clone())).collect()
    };
    let mut l = Obj::list_of(std::iter::empty());
    for (header, scope) in &stack {
        let s = to_lean(rt, *header, scope)?;
        l = Obj::<List<lean::CommandScope>>::cons(s, l);
    }
    rt.host.outer_scopes = Some((generation, l.clone()));
    Ok(l)
}

/// Lean's `scopes` of the native stack, innermost first.
pub(super) fn all<C: Core>(rt: &mut Rt<H<C>>) -> R<Obj<List<lean::CommandScope>>> {
    let header = current_header(rt);
    let scope = rt.elab().scope.clone();
    let current = to_lean(rt, header, &scope)?;
    let rest = outer(rt)?;
    Ok(Obj::<List<lean::CommandScope>>::cons(current, rest))
}

/// The native scope stack at a command frame's entry. A forwarded command may replace it
/// temporarily, for example when a Verso code block uses its own `Command.State`.
#[derive(Default)]
pub(super) struct CommandFrame {
    original: Option<(Scope, Vec<OuterScope>)>,
}

impl CommandFrame {
    /// The stack at the frame's entry, with the local entries the stack holds now at each depth: they are the
    /// environment's (`crate::elab::local_entries`), and leave with the layers Lean code drops.
    pub(super) fn restore<C: Core>(self, elab: &mut Elab<C>) {
        if let Some((mut current, mut outer)) = self.original {
            let now: Vec<&Scope> = elab.scopes.iter().map(|o| &o.saved).chain(std::iter::once(&elab.scope)).collect();
            for (d, scope) in outer.iter_mut().map(|o| &mut o.saved).chain(std::iter::once(&mut current)).enumerate() {
                if let Some(now) = now.get(d) {
                    scope.take_local_entries(now);
                }
            }
            elab.scope = current;
            elab.scopes = outer;
            elab.scope_generation += 1;
        }
    }
}

/// The native stack of Lean's `scopes` (`list`, borrowed, innermost first).
pub(super) fn set_native<C: Core>(rt: &mut Rt<H<C>>, list: Ref<List<lean::CommandScope>>) -> R<crate::meta::R<()>> {
    let base = super::options::of_scope(rt, &Default::default())?;
    let mut lean: Vec<_> = list.iter().collect();
    lean.reverse();
    let old: Vec<Scope> = {
        let e = rt.elab();
        e.scopes.iter().map(|o| o.saved.clone()).chain(std::iter::once(e.scope.clone())).collect()
    };
    let mut stack: Vec<(Name, Scope)> = Vec::new();
    for (d, &s) in lean.iter().enumerate() {
        let out = lean_rt::calls::scope_parts(rt, base.clone(), s.to_owned(), Erased)?;
        let p = match out.into_result() {
            Ok(parts) => parts,
            Err(error) => {
                let message = lean_rt::calls::io_error_to_string(rt, error)?;
                return trap(format!("building command scope failed: {}", message.borrow().as_str()));
            }
        };
        let p = p.borrow();
        let h = &mut rt.host;
        let header = p.header().as_str().to_string();
        let header = if header.is_empty() { Name::ANON } else { h.elab_held().m.st().names.str(Name::ANON, &header) };
        let mut scope = match old.get(d) {
            Some(s) => s.clone(),
            None => {
                let mut s = stack.last().map(|x| x.1.clone()).unwrap_or_default();
                s.simp_depth = d;
                s
            }
        };
        let entries = p.changes().iter().map(|kv| (kv.fst().as_str().to_string(), kv.snd().as_str().to_string())).collect();
        scope.options = super::ScopeOptions::forwarded(p.opts(), entries);
        scope.ns = syntax::native_name_ref(h, p.curr_namespace());
        let mut opens = Vec::new();
        for o in p.open_decls().iter() {
            opens.push(match o.view() {
                OpenDeclView::Simple(v) => OpenDecl::Simple(syntax::native_name_ref(h, v.ns()), names_of(h, v.except())),
                OpenDeclView::Explicit(v) => OpenDecl::Explicit(syntax::native_name_ref(h, v.id()), syntax::native_name_ref(h, v.decl_name())),
            });
        }
        opens.reverse();
        scope.opens = std::rc::Rc::new(opens);
        let mut univs = names_of(h, p.level_names());
        univs.reverse();
        scope.univs = univs;
        scope.var_decls = p.var_decls().iter().map(|v| syntax::of_lean(h, v.erase())).collect::<R<_>>()?;
        scope.var_uids = p.var_u_ids().iter().map(|v| syntax::native_name_ref(h, v)).collect();
        scope.includes = names_of(h, p.included_vars());
        scope.omits = names_of(h, p.omitted_vars());
        scope.noncomputable = p.is_noncomputable();
        scope.public = p.is_public();
        scope.meta = p.is_meta();
        scope.expose = p.expose();
        let (decls, uids) = (scope.var_decls.clone(), scope.var_uids.clone());
        scope.vars = match h.elab_held().vars_of_decls(&decls, &uids) {
            Ok(v) => v,
            Err(e) => return Ok(Err(e)),
        };
        stack.push((header, scope));
    }
    let e = rt.elab();
    let mut stack = stack.into_iter();
    let (_, mut current) = stack.next().expect("a scope");
    let mut outer = Vec::new();
    for (header, scope) in stack {
        outer.push(OuterScope { header, saved: std::mem::replace(&mut current, scope) });
    }
    let previous = (std::mem::replace(&mut e.scope, current), std::mem::replace(&mut e.scopes, outer));
    e.scope_generation += 1;
    if let Some(frame) = &mut rt.host.scope_frame {
        frame.original.get_or_insert(previous);
    }
    Ok(Ok(()))
}
