//! Native info trees (`elab::info_tree`) as Lean `InfoTree`s, made when the declaration whose terms they refer to ends.
//! Scoped command contexts are captured where Lean saves them (`withSaveInfoContext`). Their terms, metavariables instantiated,
//! and local contexts are materialized as Lean objects, so that the trees outlive the declaration; a tree Lean code
//! recorded is made so too (`Leap.freezeInfoTree`, whose primitives this module implements). The engine's free
//! variables and metavariables get names of the conversion's own, distinct from every other conversion's.
use crate::elab::lean_meta::lend::Lend as _;
use super::{MetaHost, env, handles, parser, state, syntax};
use crate::core::Core;
use crate::elab::info_tree::{Context, Elaborator, Info, InfoAssignment, LeanContext, LeanTree, TacticState, Tree};
use crate::expr::{E, Expr};
use crate::level::{LNode, Level};
use crate::meta::Ctx;
use crate::meta::projection::{History, Metavariables, Reference, TacticVersion};
use crate::syntax::Syntax;
use handles::tags;
use lean_rt::interp::{R, Rt};
use lean_rt::typed::Erased;
use lean_rt::name::NameKey;
use lean_rt::obj::*;
use lean_rt::views::MetavarContext;
use rustc_hash::FxHashMap;
use std::rc::Rc;

type H<C> = MetaHost<C>;

/// The LeapMeta functions building Lean's info objects.
#[derive(Default, Clone, Copy)]
pub struct Fns {
    node: u32,
    context: u32,
    hole: u32,
    term_info: u32,
    partial_term_info: u32,
    command_info: u32,
    tactic_info: u32,
    macro_expansion_info: u32,
    field_info: u32,
    field_redecl_info: u32,
    field_completion: u32,
    dot_completion: u32,
    dot_term_completion: u32,
    end_section_completion: u32,
    id_completion: u32,
    error_name_completion: u32,
    error_name_info: u32,
    fvar_alias_info: u32,
    body_info: u32,
    async_body_info: u32,
    unused_simp_args_info: u32,
    coe_expansion_info: u32,
    command_ctx: u32,
    parent_decl_ctx: u32,
    auto_implicit_ctx: u32,
    elaborator_of: u32,
    empty_mctx: u32,
    freeze_tree: u32,
    freeze_lctx_core: u32,
    push_command_trees: u32,
    substitute: u32,
    pub reset_frontend_linters: u32,
    push_core_trees: u32,
    command_trees: u32,
    set_command_trees: u32,
}

impl Fns {
    pub fn resolve<C: Core>(rt: &mut Rt<H<C>>) -> Fns {
        let mut f = |n: &str| super::fun(rt, n);
        Fns {
            node: f("Leap.infoNode"),
            context: f("Leap.infoContext"),
            hole: f("Leap.infoHole"),
            term_info: f("Leap.termInfo"),
            partial_term_info: f("Leap.partialTermInfo"),
            command_info: f("Leap.commandInfo"),
            tactic_info: f("Leap.tacticInfo"),
            macro_expansion_info: f("Leap.macroExpansionInfo"),
            field_info: f("Leap.fieldInfo"),
            field_redecl_info: f("Leap.fieldRedeclInfo"),
            field_completion: f("Leap.fieldCompletion"),
            dot_completion: f("Leap.dotCompletion"),
            dot_term_completion: f("Leap.dotTermCompletion"),
            end_section_completion: f("Leap.endSectionCompletion"),
            id_completion: f("Leap.idCompletion"),
            error_name_completion: f("Leap.errorNameCompletion"),
            error_name_info: f("Leap.errorNameInfo"),
            fvar_alias_info: f("Leap.fvarAliasInfo"),
            body_info: f("Leap.bodyInfo"),
            async_body_info: f("Leap.asyncBodyInfo"),
            unused_simp_args_info: f("Leap.unusedSimpArgsInfo"),
            coe_expansion_info: f("Leap.coeExpansionInfo"),
            command_ctx: f("Leap.commandCtx"),
            parent_decl_ctx: f("Leap.parentDeclCtx"),
            auto_implicit_ctx: f("Leap.autoImplicitCtx"),
            elaborator_of: f("Leap.elaboratorOf"),
            empty_mctx: f("Leap.emptyMCtx"),
            freeze_tree: f("Leap.freezeInfoTree"),
            freeze_lctx_core: f("Leap.freezeLCtxCore"),
            push_command_trees: f("Leap.pushCommandInfoTrees"),
            substitute: f("Leap.substituteInfoTrees"),
            reset_frontend_linters: f("Leap.resetFrontendLinters"),
            push_core_trees: f("Leap.pushCoreInfoTrees"),
            command_trees: f("Leap.commandInfoTrees"),
            set_command_trees: f("Leap.setCommandInfoTrees"),
        }
    }
}

/// A tactic's projected metavariable context, as Lean's.
pub(super) type Projection = (Rc<Metavariables>, Obj<MetavarContext>);

/// One conversion: its materialized objects, each map holding one reference.
pub struct Conv {
    /// `_uniq`, the prefix of the names the conversion gives the engine's free variables, metavariables and
    /// universe metavariables: `_uniq.n` as Lean's name generator names them, `n` in a range of each kind's own for
    /// the conversion (`var_bases`).
    fvar_prefix: O,
    mvar_prefix: O,
    lmvar_prefix: O,
    /// Reserved prefix (`_leap_fvar`) for unreachable local-bearing assignments stored in `eAssignment`
    /// only for the unused-variables linter, without `decls` entries.
    fvar_only_prefix: O,
    /// The first number of each kind's names (free variables, metavariables, universe metavariables).
    var_bases: [u64; 3],
    keep_var_names: bool,
    /// The name generator's prefix of the trees' command contexts, which Lean code making metavariables in them
    /// (`ContextInfo.runMetaM`) uses: distinct from the names of the metavariables the context declares.
    ngen_prefix: O,
    exprs: FxHashMap<u32, O>,
    levels: FxHashMap<u32, O>,
    lctxs: FxHashMap<u32, O>,
    raw_lctxs: FxHashMap<u32, O>,
    tactic_history: History,
    tactic_contexts: FxHashMap<TacticVersion, usize>,
    pending_contexts: Vec<(TacticVersion, TacticRoots, Obj)>,
    last_projection: Option<Projection>,
    /// Children of a tactic use its after context, up to another tactic or command context.
    tactic_roots: Option<TacticRoots>,
    stxs: FxHashMap<(usize, crate::syntax::Info), O>,
    elaborators: FxHashMap<(u8, u32), O>,
    /// Lean objects (terms, levels, local contexts) of Lean code's trees, by address, as materialized; the keys
    /// are held too, so that their addresses are not reused while the conversion runs.
    lean: FxHashMap<usize, O>,
    /// The engine's metavariables and universe metavariables the conversion's objects mention, which its
    /// metavariable context declares.
    mvars: Vec<u32>,
    mvars_seen: rustc_hash::FxHashSet<u32>,
    lmvars: Vec<u32>,
    lmvars_seen: rustc_hash::FxHashSet<u32>,
    /// The holes of the trees made so far that the conversion's assignment can fill: native holes, and those of Lean
    /// code's trees it named.
    holes: Vec<u32>,
    insts: FxHashMap<u32, O>,
    env: O,
    /// The conversion's metavariable context, made empty and given its declarations once the trees are made; for a
    /// live conversion, the Lean caller's.
    mctx: O,
    /// A conversion for Lean code running in the declaration: the engine's terms, local contexts and variables as
    /// the meta layer gives them to Lean code, which the trees are frozen with when the declaration ends.
    live: bool,
}

#[derive(Default)]
struct TacticRoots {
    terms: Vec<Expr>,
    locals: Vec<Ctx>,
}

/// The metavariable contexts the current top-level command's conversions made, each owned so that its address names it
/// while the command's trees can hold it.
#[derive(Default)]
pub struct FrozenContexts {
    owned: FxHashMap<usize, ContextStorage>,
    live_after_sweep: usize,
}

enum ContextStorage {
    Frozen,
    /// A native tactic context handed to Lean with live terms and names.
    Tactic(std::rc::Rc<Metavariables>),
}

impl FrozenContexts {
    /// This context's bindings are materialized Lean objects and can be read without the engine.
    pub(super) fn is_frozen(&self, m: O) -> bool {
        matches!(self.owned.get(&(m as usize)), Some(ContextStorage::Frozen))
    }

    /// Release the module's indexed contexts.
    pub(super) fn clear(&mut self) {
        for (o, _) in self.owned.drain() {
            dec(o as O);
        }
        self.live_after_sweep = 0;
    }

    fn insert(&mut self, m: O, storage: ContextStorage) {
        // Readers, including deferred linters, can hold a context after its command returns. Release
        // contexts only this set holds once the set doubles (a persistent context has reference count 0).
        if self.owned.len() >= self.live_after_sweep.saturating_mul(2).max(64) {
            self.owned.retain(|&o, _| unsafe { ref_count(o as O) != 1 } || { dec(o as O); false });
            self.live_after_sweep = self.owned.len();
        }
        if self.owned.insert(m as usize, storage).is_none() {
            inc(m);
        }
    }

    pub(super) fn forget_tactics(&mut self) {
        self.owned.retain(|&o, storage| match storage {
            ContextStorage::Frozen => true,
            ContextStorage::Tactic(_) => { dec(o as O); false }
        });
    }
}

impl Drop for Conv {
    fn drop(&mut self) {
        let maps = [&self.exprs, &self.levels, &self.lctxs, &self.raw_lctxs, &self.insts];
        for o in maps.into_iter().flat_map(|m| m.values()).chain(self.stxs.values()).chain(self.lean.values()) {
            dec(*o);
        }
        for &k in self.lean.keys() {
            dec(k as O);
        }
        for o in [self.fvar_prefix, self.mvar_prefix, self.lmvar_prefix, self.fvar_only_prefix, self.ngen_prefix, self.env, self.mctx] {
            dec(o);
        }
    }
}

fn some(x: O) -> O {
    unsafe {
        let o = alloc_ctor(1, 1, 0);
        ctor_set(o, 0, x);
        o
    }
}

/// Call a helper with owned arguments, releasing those its declaration borrows.
fn call<C: Core>(rt: &mut Rt<H<C>>, f: u32, args: &[u64]) -> R<O> {
    debug_assert!(args.len() <= 64);
    let mut borrowed = rt.fns[f as usize].head.as_ref().expect("info helper signature").params.iter().enumerate()
        .filter(|(_, p)| p.borrow && p.ty.is_obj()).fold(0u64, |mask, (i, _)| mask | (1 << i));
    let result = rt.call(f, args);
    while borrowed != 0 {
        dec(args[borrowed.trailing_zeros() as usize] as O);
        borrowed &= borrowed - 1;
    }
    result.map(|r| r as O)
}

/// `f` on the running conversion.
fn with_conv<C: Core, T>(rt: &mut Rt<H<C>>, f: impl FnOnce(&mut Conv, &mut Rt<H<C>>) -> R<T>) -> R<T> {
    let mut c = rt.host.info_conv.take().expect("an info tree conversion running");
    let r = f(&mut c, rt);
    rt.host.info_conv = Some(c);
    r
}

impl Conv {
    fn new([fvar_prefix, mvar_prefix, lmvar_prefix, ngen_prefix]: [O; 4], var_bases: [u64; 3], env: O, mctx: O, live: bool, keep_var_names: bool) -> Self {
        let fvar_only_prefix = lean_rt::images::mk_name("_leap_fvar");
        Self {
            fvar_prefix, mvar_prefix, lmvar_prefix, fvar_only_prefix, var_bases, ngen_prefix, env, mctx, live, keep_var_names,
            exprs: Default::default(), levels: Default::default(), lctxs: Default::default(),
            raw_lctxs: Default::default(), tactic_history: History::default(),
            tactic_contexts: Default::default(), pending_contexts: Vec::new(), last_projection: None,
            tactic_roots: None,
            stxs: Default::default(), elaborators: Default::default(), lean: Default::default(),
            mvars: Vec::new(), mvars_seen: Default::default(), lmvars: Vec::new(), lmvars_seen: Default::default(),
            holes: Vec::new(), insts: Default::default(),
        }
    }

    fn var(prefix: O, base: u64, i: u32) -> O {
        inc(prefix);
        lean_rt::name::mk_name_num(prefix, (base + i as u64) as usize)
    }

    /// Every version of a local declaration has the same Lean free-variable ID.
    fn fvar<C: Core>(&self, rt: &mut Rt<H<C>>, i: u32) -> O {
        if self.live || self.keep_var_names {
            return handles::fvar_name(&mut rt.host, i).into_raw();
        }
        Self::var(self.fvar_prefix, self.var_bases[0], rt.elab().m.st_ref().fvar_root(i))
    }

    /// The conversion's name for metavariable `m`.
    fn mvar<C: Core>(&self, rt: &mut Rt<H<C>>, m: u32) -> O {
        if self.live || self.keep_var_names {
            return handles::mvar_name(&mut rt.host, m).into_raw();
        }
        Self::var(self.mvar_prefix, self.var_bases[1], m)
    }

    /// Remember Lean object `o` materialized as `r`.
    fn remember(&mut self, o: O, r: O) {
        inc(o);
        inc(r);
        self.lean.insert(o as usize, r);
    }

    fn level<C: Core>(&mut self, rt: &mut Rt<H<C>>, l: Level) -> R<O> {
        if let Some(&o) = self.levels.get(&l.0) {
            inc(o);
            return Ok(o);
        }
        let n = rt.elab().m.st_ref().lv.get(l);
        let ctor = rt.host.hs.level_ctor;
        let o = match n {
            LNode::Zero => bx(0),
            LNode::Succ(u) => {
                let u = self.level(rt, u)?;
                call(rt, ctor[1], &[u as u64])?
            }
            LNode::Max(u, v) | LNode::IMax(u, v) => {
                let (u, v) = (self.level(rt, u)?, self.level(rt, v)?);
                call(rt, ctor[if matches!(n, LNode::Max(..)) { 2 } else { 3 }], &[u as u64, v as u64])?
            }
            LNode::Param(p) => {
                let p = syntax::lean_name(&mut rt.host, p);
                call(rt, ctor[4], &[p as u64])?
            }
            LNode::MVar(m) => {
                let name = if self.keep_var_names {
                    handles::lmvar_name(&mut rt.host, m).into_raw()
                } else {
                    Self::var(self.lmvar_prefix, self.var_bases[2], m)
                };
                call(rt, ctor[5], &[name as u64])?
            }
        };
        inc(o);
        self.levels.insert(l.0, o);
        Ok(o)
    }

    fn levels<C: Core>(&mut self, rt: &mut Rt<H<C>>, us: crate::level::Levels) -> R<O> {
        let us = rt.elab().m.st_ref().lv.list_get(us).to_vec();
        let mut l = bx(0);
        for u in us.into_iter().rev() {
            let u = self.level(rt, u)?;
            l = unsafe {
                let c = alloc_ctor(1, 2, 0);
                ctor_set(c, 0, u);
                ctor_set(c, 1, l);
                c
            };
        }
        Ok(l)
    }

    /// `e`, its metavariables instantiated first by the caller, as a Lean term: children first, with an explicit
    /// stack since terms can be very deep.
    fn expr<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Expr) -> R<O> {
        if self.live {
            return Ok(handles::expr(&mut rt.host, e).into_raw());
        }
        if let Some(&o) = self.exprs.get(&e.0) {
            inc(o);
            return Ok(o);
        }
        let mut stack = vec![(e, false)];
        while let Some((x, ready)) = stack.pop() {
            if self.exprs.contains_key(&x.0) {
                continue;
            }
            let lasting = rt.elab().m.st_ref().ex.is_lasting(x);
            if lasting && let Some(&o) = rt.host.info_lasting_exprs.get(&x.0) {
                inc(o);
                self.exprs.insert(x.0, o);
                continue;
            }
            let n = rt.elab().m.st_ref().get(x);
            if !ready {
                stack.push((x, true));
                match n {
                    E::App(f, a) => stack.extend([(a, false), (f, false)]),
                    E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([(b, false), (t, false)]),
                    E::Let(_, t, v, b, _) => stack.extend([(b, false), (v, false), (t, false)]),
                    E::Proj(_, _, y) | E::MData(_, y) => stack.push((y, false)),
                    _ => {}
                }
                continue;
            }
            let ctor = rt.host.hs.expr_ctor;
            let kid = |s: &Self, k: Expr| {
                let o = s.exprs[&k.0];
                inc(o);
                o as u64
            };
            let o = match n {
                E::BVar(j) => call(rt, ctor[tags::BVAR], &[bx(j as usize) as u64])?,
                E::FVar(i) => {
                    let name = self.fvar(rt, i);
                    call(rt, ctor[tags::FVAR], &[name as u64])?
                }
                E::MVar(m) => {
                    let n = self.mvar(rt, m);
                    call(rt, ctor[tags::MVAR], &[n as u64])?
                }
                E::Sort(l) => {
                    let l = self.level(rt, l)?;
                    call(rt, ctor[tags::SORT], &[l as u64])?
                }
                E::Const(c, us) => {
                    let (c, us) = (syntax::lean_name(&mut rt.host, c), self.levels(rt, us)?);
                    call(rt, ctor[tags::CONST], &[c as u64, us as u64])?
                }
                E::App(f, a) => call(rt, ctor[tags::APP], &[kid(self, f), kid(self, a)])?,
                E::Lam(y, bi, t, b) | E::Pi(y, bi, t, b) => {
                    let c = ctor[if matches!(n, E::Lam(..)) { tags::LAM } else { tags::FORALL }];
                    let y = syntax::lean_name(&mut rt.host, y);
                    call(rt, c, &[y as u64, kid(self, t), kid(self, b), handles::bi_byte(bi)])?
                }
                E::Let(y, t, v, b, nondep) => {
                    let y = syntax::lean_name(&mut rt.host, y);
                    call(rt, ctor[tags::LET], &[y as u64, kid(self, t), kid(self, v), kid(self, b), nondep as u64])?
                }
                E::Nat(_) | E::BigNat(_) | E::Str(_) => {
                    let l = handles::literal(&mut rt.host, x, n).into_raw();
                    call(rt, ctor[tags::LIT], &[l as u64])?
                }
                E::MData(kv, y) => {
                    let kv = handles::kvmap(&mut rt.host, kv).into_raw();
                    call(rt, ctor[tags::MDATA], &[kv as u64, kid(self, y)])?
                }
                E::Proj(s, j, y) => {
                    let s = syntax::lean_name(&mut rt.host, s);
                    let index = handles::projection_index(&mut rt.host, j);
                    call(rt, ctor[tags::PROJ], &[s as u64, index.into_raw() as u64, kid(self, y)])?
                }
            };
            self.exprs.insert(x.0, o);
            if lasting {
                inc(o);
                rt.host.info_lasting_exprs.insert(x.0, o);
            }
        }
        let o = self.exprs[&e.0];
        inc(o);
        Ok(o)
    }

    /// `e` with its metavariables instantiated, as a Lean term.
    fn term<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Expr) -> R<O> {
        if let Some(roots) = &mut self.tactic_roots {
            if rt.elab().m.st_ref().ex.has_any_mvar(e) {
                roots.terms.push(e);
            }
            return self.expr(rt, e);
        }
        if self.live {
            return self.expr(rt, e);
        }
        let e = rt.elab().m.instantiate_mvars(e);
        self.recorded_term(rt, e)
    }

    /// Keep a recorded expression's metavariables for its tree context to interpret.
    fn recorded_term<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Expr) -> R<O> {
        for &reference in self.tactic_history.term_references(&rt.elab().m, e) {
            match reference {
                Reference::Expr(i) if self.mvars_seen.insert(i) => self.mvars.push(i),
                Reference::Level(i) if self.lmvars_seen.insert(i) => self.lmvars.push(i),
                _ => {}
            }
        }
        self.expr(rt, e)
    }

    fn opt_term<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Option<Expr>) -> R<O> {
        Ok(match e {
            Some(e) => some(if self.live { self.term(rt, e)? } else { self.recorded_term(rt, e)? }),
            None => bx(0),
        })
    }

    /// The local context `c` as Lean's, built on its predecessor's.
    fn lctx<C: Core>(&mut self, rt: &mut Rt<H<C>>, c: Ctx) -> R<O> {
        if let Some(roots) = &mut self.tactic_roots {
            roots.locals.push(c);
            return self.local_context(rt, c, true);
        }
        self.local_context(rt, c, false)
    }

    fn local_context<C: Core>(&mut self, rt: &mut Rt<H<C>>, c: Ctx, raw: bool) -> R<O> {
        if self.live {
            let l = super::state::lean_lctx(rt, c)?;
            return Ok(l.into_raw());
        }
        let mut suffix = Vec::new();
        let mut prefix = c;
        let lookup = if raw { &self.raw_lctxs } else { &self.lctxs };
        while !lookup.contains_key(&prefix.0) {
            let Some((prev, x)) = rt.elab().m.ctx_tail(prefix) else { break };
            suffix.push((prefix, x));
            prefix = prev;
        }
        let f = rt.host.sync.f;
        let mut l = match lookup.get(&prefix.0) {
            Some(&l) => {
                inc(l);
                l
            }
            None => call(rt, f.lctx_empty, &[])?,
        };
        for (ctx, x) in suffix.into_iter().rev() {
            let d = rt.elab().m.fdecl(x).clone();
            let id = self.fvar(rt, x);
            let un = syntax::lean_name(&mut rt.host, d.name);
            let ty = if raw { self.expr(rt, d.ty)? } else { self.term(rt, d.ty)? };
            l = match (d.val, d.kind) {
                (None, crate::meta::LocalKind::AuxDecl(Some(full))) => {
                    let full = syntax::lean_name(&mut rt.host, full);
                    call(rt, f.mk_aux_decl, &[l as u64, id as u64, un as u64, ty as u64, full as u64])?
                }
                (None, kind) => call(rt, f.mk_local_decl, &[l as u64, id as u64, un as u64, ty as u64, handles::bi_byte(d.bi), kind.lean_index()])?,
                (Some(v), kind) => {
                    let v = if raw { self.expr(rt, v)? } else { self.term(rt, v)? };
                    call(rt, f.mk_let_decl, &[l as u64, id as u64, un as u64, ty as u64, v as u64, d.nondep as u64, kind.lean_index()])?
                }
            };
            inc(l);
            let cache = if raw { &mut self.raw_lctxs } else { &mut self.lctxs };
            cache.insert(ctx.0, l);
        }
        Ok(l)
    }

    /// Native syntax as Lean's, a subtree converted once.
    fn syntax<C: Core>(&mut self, rt: &mut Rt<H<C>>, s: &Syntax) -> O {
        use crate::syntax::Node;
        let key = (std::rc::Rc::as_ptr(&s.0) as usize, s.1);
        if let Some(&o) = self.stxs.get(&key) {
            inc(o);
            return o;
        }
        let inp = rt.host.source;
        let o = unsafe {
            match &*s.0 {
                Node::Missing => bx(0),
                Node::Node(k, args) => {
                    let xs: Vec<O> = args.iter().map(|a| self.syntax(rt, a)).collect();
                    let o = alloc_ctor(1, 3, 0);
                    ctor_set(o, 0, parser::encode_info(inp, s.1));
                    ctor_set(o, 1, syntax::lean_name(&mut rt.host, *k));
                    ctor_set(o, 2, lean_rt::prims::array::mk_array(&xs));
                    o
                }
                Node::Atom(v) => {
                    let o = alloc_ctor(2, 2, 0);
                    ctor_set(o, 0, parser::encode_info(inp, s.1));
                    ctor_set(o, 1, mk_string(v));
                    o
                }
                Node::Ident(n, pre) => {
                    let (a, b) = match s.1 {
                        crate::syntax::Info::Orig { pos, end, .. } => (pos, end),
                        _ => (0, 0),
                    };
                    let o = alloc_ctor(3, 4, 0);
                    ctor_set(o, 0, parser::encode_info(inp, s.1));
                    ctor_set(o, 1, parser::substring(inp, a, b));
                    ctor_set(o, 2, syntax::lean_name(&mut rt.host, *n));
                    ctor_set(o, 3, parser::encode_preresolved(&mut rt.host, pre));
                    o
                }
            }
        };
        inc(o);
        self.stxs.insert(key, o);
        o
    }

    fn elaborator<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Elaborator) -> R<O> {
        let (cat, kind) = match e {
            Elaborator::Anonymous => return Ok(bx(0)),
            Elaborator::Decl(n) => return Ok(syntax::lean_name(&mut rt.host, n)),
            Elaborator::TermKind(k) => (0u8, k),
            Elaborator::CommandKind(k) => (1, k),
            Elaborator::TacticKind(k) => (2, k),
        };
        if let Some(&o) = self.elaborators.get(&(cat, kind.0)) {
            return Ok(o);
        }
        let k = syntax::lean_name(&mut rt.host, kind);
        inc(self.env);
        let o = call(rt, rt.host.info_fns.elaborator_of, &[self.env as u64, bx(cat as usize) as u64, k as u64])?;
        mark_persistent(o);
        self.elaborators.insert((cat, kind.0), o);
        Ok(o)
    }

    fn info<C: Core>(&mut self, rt: &mut Rt<H<C>>, i: &Info, roots: TacticRoots) -> R<O> {
        let f = rt.host.info_fns;
        match i {
            Info::Term { elaborator, stx, lctx, expected, expr, is_binder, displayable } => {
                let el = self.elaborator(rt, *elaborator)?;
                let stx = self.syntax(rt, stx);
                let lctx = self.lctx(rt, *lctx)?;
                let expected = self.opt_term(rt, *expected)?;
                let expr = self.term(rt, *expr)?;
                let flags = *is_binder as usize | (*displayable as usize) << 1;
                call(rt, f.term_info, &[el as u64, stx as u64, lctx as u64, expected as u64, expr as u64, bx(flags) as u64])
            }
            Info::PartialTerm { elaborator, stx, lctx, expected } => {
                let el = self.elaborator(rt, *elaborator)?;
                let stx = self.syntax(rt, stx);
                let lctx = self.lctx(rt, *lctx)?;
                let expected = self.opt_term(rt, *expected)?;
                call(rt, f.partial_term_info, &[el as u64, stx as u64, lctx as u64, expected as u64])
            }
            Info::Command { elaborator, stx } => {
                let el = self.elaborator(rt, *elaborator)?;
                let stx = self.syntax(rt, stx);
                call(rt, f.command_info, &[el as u64, stx as u64])
            }
            Info::Tactic { elaborator, stx, before, after } => {
                let el = self.elaborator(rt, *elaborator)?;
                let stx = self.syntax(rt, stx);
                let goals = |s: &Self, rt: &mut Rt<H<C>>, gs: &[u32]| {
                    let v: Vec<O> = gs.iter().map(|&m| s.mvar(rt, m)).collect();
                    lean_rt::prims::array::mk_array(&v)
                };
                let goals_before = goals(self, rt, &before.goals);
                let goals_after = goals(self, rt, &after.goals);
                let mctx_before = self.tactic_context(rt, before, &[], TacticRoots::default())?;
                let mctx_after = self.tactic_context(rt, after, &before.goals, roots)?;
                call(rt, f.tactic_info, &[el as u64, stx as u64, mctx_before as u64, goals_before as u64, mctx_after as u64, goals_after as u64])
            }
            Info::MacroExpansion { lctx, stx, output } => {
                let lctx = self.lctx(rt, *lctx)?;
                let (stx, output) = (self.syntax(rt, stx), self.syntax(rt, output));
                call(rt, f.macro_expansion_info, &[lctx as u64, stx as u64, output as u64])
            }
            Info::FieldCompletion { stx, name, lctx, structure } => {
                let stx = self.syntax(rt, stx);
                let name = syntax::lean_name(&mut rt.host, *name);
                let lctx = self.lctx(rt, *lctx)?;
                let structure = syntax::lean_name(&mut rt.host, *structure);
                call(rt, f.field_completion, &[stx as u64, name as u64, lctx as u64, structure as u64])
            }
            Info::DotTermCompletion { stx, lctx, expr, expected } => {
                let stx = self.syntax(rt, stx);
                let lctx = self.lctx(rt, *lctx)?;
                let expr = self.term(rt, *expr)?;
                let expected = self.opt_term(rt, *expected)?;
                call(rt, f.dot_term_completion, &[stx as u64, lctx as u64, expr as u64, expected as u64])
            }
            Info::DotCompletion { stx, name, lctx, expected } => {
                let stx = self.syntax(rt, stx);
                let name = syntax::lean_name(&mut rt.host, *name);
                let lctx = self.lctx(rt, *lctx)?;
                let expected = self.opt_term(rt, *expected)?;
                call(rt, f.dot_completion, &[stx as u64, name as u64, lctx as u64, expected as u64])
            }
            Info::IdCompletion { stx, id, dangling, lctx, expected } => {
                let stx = self.syntax(rt, stx);
                let id = syntax::lean_name(&mut rt.host, *id);
                let lctx = self.lctx(rt, *lctx)?;
                let expected = self.opt_term(rt, *expected)?;
                call(rt, f.id_completion, &[stx as u64, id as u64, u64::from(*dangling), lctx as u64, expected as u64])
            }
            Info::EndSectionCompletion { stx, id, dangling, scopes } => {
                let stx = self.syntax(rt, stx);
                let id = match id {
                    Some(n) => env::some(syntax::lean_name(&mut rt.host, *n)),
                    None => bx(0),
                };
                let scopes: Vec<O> = scopes.iter().map(|s| mk_string(s)).collect();
                let scopes = lean_rt::prims::array::mk_array(&scopes);
                call(rt, f.end_section_completion, &[stx as u64, id as u64, usize::from(*dangling) as u64, scopes as u64])
            }
            Info::ErrorNameCompletion { stx, partial } => {
                let stx = self.syntax(rt, stx);
                let partial = self.syntax(rt, partial);
                call(rt, f.error_name_completion, &[stx as u64, partial as u64])
            }
            Info::ErrorName { stx, name } => {
                let stx = self.syntax(rt, stx);
                let name = syntax::lean_name(&mut rt.host, *name);
                call(rt, f.error_name_info, &[stx as u64, name as u64])
            }
            Info::Field { proj, field, lctx, val, stx } => {
                let (proj, field) = (syntax::lean_name(&mut rt.host, *proj), syntax::lean_name(&mut rt.host, *field));
                let lctx = self.lctx(rt, *lctx)?;
                let val = self.term(rt, *val)?;
                let stx = self.syntax(rt, stx);
                call(rt, f.field_info, &[proj as u64, field as u64, lctx as u64, val as u64, stx as u64])
            }
            Info::FieldRedecl { stx } => {
                let stx = self.syntax(rt, stx);
                call(rt, f.field_redecl_info, &[stx as u64])
            }
            Info::FVarAlias { user_name, id, base } => {
                let un = syntax::lean_name(&mut rt.host, *user_name);
                let (id, base) = (self.fvar(rt, *id), self.fvar(rt, *base));
                call(rt, f.fvar_alias_info, &[un as u64, id as u64, base as u64])
            }
            Info::Body { stx, value } => {
                let stx = self.syntax(rt, stx);
                let value = self.opt_term(rt, *value)?;
                call(rt, f.body_info, &[stx as u64, value as u64])
            }
            Info::AsyncBody { stx } => {
                let stx = self.syntax(rt, stx);
                call(rt, f.async_body_info, &[stx as u64])
            }
            Info::CoeExpansion { stx, declarations } => {
                let stx = self.syntax(rt, stx);
                let names: Vec<O> = declarations.iter().map(|&name| syntax::lean_name(&mut rt.host, name)).collect();
                let names = lean_rt::prims::array::mk_array(&names);
                call(rt, f.coe_expansion_info, &[stx as u64, names as u64])
            }
            Info::UnusedSimpArgs { stx, mask } => {
                let stx = self.syntax(rt, stx);
                let mask: Vec<O> = mask.iter().map(|&b| bx(b as usize)).collect();
                let mask = lean_rt::prims::array::mk_array(&mask);
                call(rt, f.unused_simp_args_info, &[stx as u64, mask as u64])
            }
        }
    }

    fn context<C: Core>(&mut self, rt: &mut Rt<H<C>>, c: &Context) -> R<O> {
        let f = rt.host.info_fns;
        match c {
            Context::Command => {
                let opts = super::options::caller(rt)?.into_raw() as u64;
                let ns = rt.elab().scope.ns;
                let ns = syntax::lean_name(&mut rt.host, ns);
                let opens = super::open_decls(&mut rt.host);
                inc(self.env);
                inc(self.mctx);
                inc(self.ngen_prefix);
                let args = [self.env as u64, self.mctx as u64, opts, ns as u64, opens as u64, self.ngen_prefix as u64, bx(0) as u64];
                let out = call(rt, f.command_ctx, &args)?;
                env::est_value(rt, out, "an info tree's command context")
            }
            Context::SavedCommand(context) => {
                for object in [context.env, context.options, context.namespace, context.opens, self.mctx, self.ngen_prefix] {
                    inc(object);
                }
                let args = [context.env as u64, self.mctx as u64, context.options as u64,
                    context.namespace as u64, context.opens as u64, self.ngen_prefix as u64, bx(0) as u64];
                let out = call(rt, f.command_ctx, &args)?;
                env::est_value(rt, out, "a saved command info context")
            }
            Context::ParentDecl(n) => {
                let n = syntax::lean_name(&mut rt.host, *n);
                call(rt, f.parent_decl_ctx, &[n as u64])
            }
            Context::AutoImplicit(xs) => {
                let mut v = Vec::with_capacity(xs.len());
                for &x in xs {
                    v.push(self.term(rt, x)?);
                }
                let a = lean_rt::prims::array::mk_array(&v);
                call(rt, f.auto_implicit_ctx, &[a as u64])
            }
        }
    }

    /// A free variable or metavariable ID of Lean code's trees: the conversion's name for an engine variable, Lean's
    /// own ones as they are.
    fn lean_var_id<C: Core>(&mut self, rt: &mut Rt<H<C>>, n: O, mvar: bool) -> O {
        let hs = &rt.host.hs;
        let known = if mvar { hs.mvar_bindings().get(&NameKey(n)) } else { hs.fvar_of.get(&NameKey(n)) };
        match known {
            Some(&i) if mvar => {
                if !self.live && self.mvars_seen.insert(i) { self.mvars.push(i); }
                self.mvar(rt, i)
            }
            Some(&i) => self.fvar(rt, i),
            None => {
                inc(n);
                n
            }
        }
    }

    /// The local instances of context `c` (`LocalInstances`), their variables the conversion's.
    fn insts<C: Core>(&mut self, rt: &mut Rt<H<C>>, c: Ctx) -> R<O> {
        if let Some(&o) = self.insts.get(&c.0) {
            inc(o);
            return Ok(o);
        }
        let mut v = Vec::new();
        for x in rt.elab().m.ctx_insts(c) {
            let d = rt.elab().m.fdecl(x).clone();
            if !d.inst {
                continue;
            }
            let saved = rt.elab().m.lctx();
            rt.elab().m.set_lctx(c);
            let cls = rt.elab().m.is_class(d.ty);
            rt.elab().m.set_lctx(saved);
            // A local instance's class: `isClass?` answered when the local was declared one.
            let Ok(Some(cls)) = cls else { continue };
            let fv = rt.elab().m.st().fvar(x);
            let fv = self.expr(rt, fv)?;
            unsafe {
                let li = alloc_ctor(0, 2, 0);
                ctor_set(li, 0, syntax::lean_name(&mut rt.host, cls));
                ctor_set(li, 1, fv);
                v.push(li);
            }
        }
        v.reverse();
        let a = lean_rt::prims::array::mk_array(&v);
        inc(a);
        self.insts.insert(c.0, a);
        Ok(a)
    }

    fn tactic_context<C: Core>(&mut self, rt: &mut Rt<H<C>>, point: &TacticState, extra_goals: &[u32], roots: TacticRoots) -> R<O> {
        let i = match self.tactic_contexts.get(&point.version) {
            Some(&i) => i,
            None => {
                let empty = call(rt, rt.host.info_fns.empty_mctx, &[bx(0) as u64])?;
                let target = unsafe { Obj::from_raw(copy_ctor(empty)) };
                dec(empty);
                let i = self.pending_contexts.len();
                self.pending_contexts.push((point.version.clone(), TacticRoots::default(), target));
                self.tactic_contexts.insert(point.version.clone(), i);
                i
            }
        };
        let (_, pending, target) = &mut self.pending_contexts[i];
        pending.terms.extend(point.goals.iter().chain(extra_goals).map(|&g| rt.elab().m.st().mvar(g)));
        pending.terms.extend(roots.terms);
        pending.locals.extend(roots.locals);
        Ok(target.clone().into_raw())
    }

    /// Each recorded state shares one projection of everything the converted trees read in
    /// that state. Fill its context before handing the trees to Lean.
    fn finish_tactics<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<()> {
        let mut pending = std::mem::take(&mut self.pending_contexts);
        pending.sort_by_key(|(version, _, _)| version.order());
        for (version, mut roots, target) in pending {
            roots.terms.sort_unstable();
            roots.terms.dedup();
            roots.locals.sort_unstable_by_key(|c| c.0);
            roots.locals.dedup();
            let projection = Rc::new(rt.elab().m.project_tactic_version(&version, &mut self.tactic_history, roots.terms, &roots.locals));
            let built = self.projected_context(rt, projection.clone())?;
            let target = target.borrow().raw();
            fill_context(target, built);
            dec(built);
            let storage = if self.live { ContextStorage::Tactic(projection) } else { ContextStorage::Frozen };
            rt.host.frozen_mctxs.insert(target, storage);
        }
        Ok(())
    }

    /// Adjacent projections share the unchanged entries of their persistent maps.
    fn projected_context<C: Core>(&mut self, rt: &mut Rt<H<C>>, projection: Rc<Metavariables>) -> R<O> {
        let last = self.last_projection.take();
        let empty_fvars = im::OrdMap::new();
        let (old_exprs, old_levels, old_fvars, mut m) = match &last {
            Some((old, m)) => (old.exprs.as_slice(), old.levels.as_slice(), &old.fvar_assignments, m.clone()),
            None => {
                let empty = call(rt, rt.host.info_fns.empty_mctx, &[bx(0) as u64])?;
                (&[][..], &[][..], &empty_fvars, unsafe { Obj::from_raw(empty).cast() })
            }
        };
        m = state::with_depth(m, projection.depth);
        for (old, new) in projection_delta(old_exprs, &projection.exprs, |d| d.0) {
            let i = new.or(old).expect("a declaration to update").0;
            let id = unsafe { Obj::<Any>::from_raw(self.mvar(rt, i)) };
            let name = id.borrow().raw();
            let old_decl = old.map(|(_, d, _, _)| d);
            let decl = new.map(|(_, d, _, _)| d);
            if decl != old_decl {
                m = if let Some(d) = decl {
                    let user = syntax::lean_name(&mut rt.host, d.user_name);
                    let lctx = self.local_context(rt, d.lctx, true)?;
                    let insts = self.insts(rt, d.lctx)?;
                    let ty = self.expr(rt, d.ty)?;
                    let kind = match d.kind {
                        crate::meta::MKind::Natural => 0,
                        crate::meta::MKind::Synthetic => 1,
                        crate::meta::MKind::SyntheticOpaque => 2,
                    };
                    let d = state::expr_decl(user, lctx, insts, ty, kind, d.num_scope_args as usize, d.depth, i as usize);
                    state::assign_field(m, state::mctx::DECLS, name, d)
                } else {
                    state::erase_field(m, state::mctx::DECLS, name)
                };
            }
            let value = new.and_then(|d| d.2);
            if value != old.and_then(|d| d.2) {
                let value = value.map(|e| self.expr(rt, e)).transpose()?;
                m = update_binding(m, state::mctx::EASSIGNMENT, name, value);
            }
            let delayed = new.and_then(|d| d.3.as_ref());
            if delayed != old.and_then(|d| d.3.as_ref()) {
                let value = if let Some(delayed) = delayed {
                    let fvars = delayed.fvars.iter().map(|&i| {
                        let e = rt.elab().m.st().fvar(i);
                        self.expr(rt, e).map(|o| unsafe { Obj::<Any>::from_raw(o) })
                    }).collect::<R<Vec<_>>>()?;
                    let pending = unsafe { Obj::<Any>::from_raw(self.mvar(rt, delayed.pending)) };
                    Some(Obj::ctor(0, [Obj::array(fvars.into_iter()), pending], 0).into_raw())
                } else {
                    None
                };
                m = update_binding(m, state::mctx::DASSIGNMENT, name, value);
            }
        }
        if !(old_fvars.ptr_eq(&projection.fvar_assignments)
            || (old_fvars.is_empty() && projection.fvar_assignments.is_empty()))
        {
            for diff in old_fvars.diff(&projection.fvar_assignments) {
                let (i, value) = match diff {
                    im::ordmap::DiffItem::Add(i, e) | im::ordmap::DiffItem::Update { new: (i, e), .. } => (*i, Some(*e)),
                    im::ordmap::DiffItem::Remove(i, _) => (*i, None),
                };
                let id = unsafe { Obj::<Any>::from_raw(Self::var(self.fvar_only_prefix, 0, i)) };
                let value = value.map(|e| self.expr(rt, e)).transpose()?;
                m = update_binding(m, state::mctx::EASSIGNMENT, id.borrow().raw(), value);
            }
        }
        for (old, new) in projection_delta(old_levels, &projection.levels, |d| d.0) {
            let i = new.or(old).expect("a universe declaration to update").0;
            let id = if self.live {
                handles::lmvar_name(&mut rt.host, i)
            } else {
                unsafe { Obj::from_raw(Self::var(self.lmvar_prefix, self.var_bases[2], i)) }
            };
            let name = id.borrow().raw();
            if new.map(|d| d.1) != old.map(|d| d.1) {
                m = if let Some(&(_, depth, _)) = new {
                    state::add_level_decl(m, name, depth, i as usize)
                } else {
                    state::erase_field(m, state::mctx::LDECLS, name)
                };
            }
            let value = new.and_then(|d| d.2);
            if value != old.and_then(|d| d.2) {
                let value = value.map(|l| if self.live {
                    Ok(handles::level(&mut rt.host, l).into_raw())
                } else {
                    self.level(rt, l)
                }).transpose()?;
                m = update_binding(m, state::mctx::LASSIGNMENT, name, value);
            }
        }
        // A name can be shared by several metavariables. Rebuild its table in declaration order when the names change.
        let old_names = old_exprs.iter().filter(|d| !d.1.user_name.is_anon()).map(|d| (d.0, d.1.user_name));
        let new_names = projection.exprs.iter().filter(|d| !d.1.user_name.is_anon()).map(|d| (d.0, d.1.user_name));
        if !old_names.eq(new_names.clone()) {
            let empty = call(rt, rt.host.info_fns.empty_mctx, &[bx(0) as u64])?;
            m = state::with_user_names(m, empty);
            dec(empty);
            for (i, name) in new_names {
                let id = unsafe { Obj::<Any>::from_raw(self.mvar(rt, i)) };
                let name = syntax::lean_name(&mut rt.host, name);
                m = state::add_user_name(m, name, id.borrow().raw());
            }
        }
        let next_expr = projection.exprs.last().map_or(0, |d| d.0 as usize + 1);
        let next_level = projection.levels.last().map_or(0, |d| d.0 as usize + 1);
        m = state::with_counters(m, next_expr, next_level);
        let out = m.clone().into_raw();
        self.last_projection = Some((projection, m));
        Ok(out)
    }

    /// The conversion's metavariable context given the declarations of the metavariables its objects mention,
    /// and of those their declarations mention in turn.
    fn declare<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<()> {
        let f = rt.host.sync.f;
        // Each declaration's parts first (they can mention more metavariables), then the declarations in the order
        // the metavariables were made (Lean's `MetavarDecl.index`), so that each one's context and type mention only
        // earlier ones.
        let mut decls = Vec::new();
        let mut assigns = Vec::new();
        let mut delays = Vec::new();
        let mut i = 0;
        while i < self.mvars.len() {
            let x = self.mvars[i];
            i += 1;
            let d = rt.elab().m.mdecl(x).clone();
            // Lean's own metavariables keep Lean's declarations, as the meta layer's synchronization leaves them.
            if !d.declared() {
                continue;
            }
            let un = syntax::lean_name(&mut rt.host, d.user_name);
            let lctx = self.lctx(rt, d.lctx)?;
            let insts = self.insts(rt, d.lctx)?;
            let ty = self.term(rt, d.ty)?;
            let kind = match d.kind {
                crate::meta::MKind::Natural => 0,
                crate::meta::MKind::Synthetic => 1,
                crate::meta::MKind::SyntheticOpaque => 2,
            };
            decls.push((x, [un as u64, lctx as u64, insts as u64, ty as u64, kind, bx(d.num_scope_args as usize) as u64]));
            // Its assignment, instantiated (`mctxAfter.eAssignment`, where the unused variables linter finds the uses
            // in a tactic's proof); the metavariables it mentions are declared too.
            if let Some(v) = rt.elab().m.assignment(x) {
                let v = rt.elab().m.instantiate_mvars(v);
                let v = self.term(rt, v)?;
                assigns.push((x, v));
            }
            // Its delayed assignment, through which Lean instantiates a recorded term that abstracts a metavariable
            // over locals (the value of a `let rec` whose body elaboration postponed): the pending metavariable is
            // declared too.
            if let Some(d) = rt.elab().m.delayed(x).cloned() {
                let mut fvars = Vec::with_capacity(d.fvars.len());
                for &i in &d.fvars {
                    let e = rt.elab().m.st().fvar(i);
                    fvars.push(unsafe { Obj::<Any>::from_raw(self.term(rt, e)?) });
                }
                if self.mvars_seen.insert(d.pending) {
                    self.mvars.push(d.pending);
                }
                delays.push((x, fvars, d.pending));
            }
        }
        // Each declaration after the metavariables its type and context mention, as declared (instantiated).
        let declared: rustc_hash::FxHashSet<u32> = decls.iter().map(|(x, _)| *x).collect();
        let mut deps: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        for &(x, _) in &decls {
            let d = rt.elab().m.mdecl(x).clone();
            let mut terms = vec![d.ty];
            for y in rt.elab().m.ctx_fvars(d.lctx) {
                let fd = rt.elab().m.fdecl(y).clone();
                terms.push(fd.ty);
                terms.extend(fd.val);
            }
            let mut ds = Vec::new();
            for t in terms {
                let t = rt.elab().m.instantiate_mvars(t);
                ds.extend(rt.elab().m.collect_mvars(t).into_iter().filter(|y| *y != x && declared.contains(y)));
            }
            deps.insert(x, ds);
        }
        let mut order = Vec::with_capacity(decls.len());
        let mut done = rustc_hash::FxHashSet::default();
        let mut open = rustc_hash::FxHashSet::default();
        let mut ids: Vec<u32> = decls.iter().map(|(x, _)| *x).collect();
        ids.sort();
        for x in ids {
            let mut stack = vec![(x, false)];
            while let Some((y, ready)) = stack.pop() {
                if done.contains(&y) {
                    continue;
                }
                if ready {
                    done.insert(y);
                    order.push(y);
                    continue;
                }
                if !open.insert(y) {
                    continue;
                }
                stack.push((y, true));
                stack.extend(deps[&y].iter().filter(|z| !done.contains(z)).map(|&z| (z, false)));
            }
        }
        let mut parts_of: FxHashMap<u32, [u64; 6]> = decls.into_iter().collect();
        let mut m = call(rt, rt.host.info_fns.empty_mctx, &[bx(0) as u64])?;
        for x in order {
            let parts = parts_of.remove(&x).expect("a declaration's parts");
            let name = Self::var(self.mvar_prefix, self.var_bases[1], x);
            let mut args = vec![m as u64, name as u64];
            args.extend_from_slice(&parts);
            m = call(rt, f.add_mvar_decl, &args)?;
        }
        for &l in &self.lmvars {
            let name = Self::var(self.lmvar_prefix, self.var_bases[2], l);
            m = call(rt, f.add_lmvar_decl, &[m as u64, name as u64])?;
        }
        for (x, v) in assigns {
            let name = Self::var(self.mvar_prefix, self.var_bases[1], x);
            m = call(rt, f.assign, &[m as u64, name as u64, v as u64])?;
        }
        for (x, fvars, pending) in delays {
            let name = unsafe { Obj::<Any>::from_raw(Self::var(self.mvar_prefix, self.var_bases[1], x)) };
            let pending = unsafe { Obj::<Any>::from_raw(Self::var(self.mvar_prefix, self.var_bases[1], pending)) };
            let value = Obj::ctor(0, [Obj::array(fvars.into_iter()), pending], 0).into_raw();
            m = state::assign_field(unsafe { Obj::from_raw(m).cast() }, state::mctx::DASSIGNMENT, name.borrow().raw(), value).into_raw();
        }
        // The context every object of the conversion shares, which no one has read yet, takes the declarations; later
        // conversions keep it as it is (`frozen_mctx_in`).
        fill_context(self.mctx, m);
        dec(m);
        rt.host.frozen_mctxs.insert(self.mctx, ContextStorage::Frozen);
        Ok(())
    }

    /// A universe level of Lean code's trees, materialized.
    fn lean_level<C: Core>(&mut self, rt: &mut Rt<H<C>>, o: O) -> R<O> {
        if is_scalar(o) {
            return Ok(o);
        }
        if let Some(&r) = self.lean.get(&(o as usize)) {
            inc(r);
            return Ok(r);
        }
        let r = unsafe {
            if tag(o) == EXTERNAL {
                let (_, l) = handles::handle_id(Ref::from_raw(o))?;
                let l = rt.elab().m.instantiate_level(Level(l));
                self.command_level(rt, l)?
            } else {
                let ctor = rt.host.hs.level_ctor;
                match tag(o) as usize {
                    1 => {
                        let u = self.lean_level(rt, ctor_get(o, 0))?;
                        call(rt, ctor[1], &[u as u64])?
                    }
                    t @ (2 | 3) => {
                        let u = self.lean_level(rt, ctor_get(o, 0))?;
                        let v = self.lean_level(rt, ctor_get(o, 1))?;
                        call(rt, ctor[t], &[u as u64, v as u64])?
                    }
                    5 if rt.host.hs.lmvar_bindings().contains_key(&NameKey(ctor_get(o, 0))) => {
                        let m = rt.host.hs.lmvar_bindings()[&NameKey(ctor_get(o, 0))];
                        let l = rt.elab().m.st().lv.mvar(m);
                        let l = rt.elab().m.instantiate_level(l);
                        self.command_level(rt, l)?
                    }
                    _ => {
                        inc(o);
                        o
                    }
                }
            }
        };
        self.remember(o, r);
        Ok(r)
    }

    fn command_level<C: Core>(&mut self, rt: &mut Rt<H<C>>, l: Level) -> R<O> {
        for &reference in self.tactic_history.level_references(&rt.elab().m, l) {
            if let Reference::Level(i) = reference
                && self.lmvars_seen.insert(i) {
                self.lmvars.push(i);
            }
        }
        self.level(rt, l)
    }

    /// A term of Lean code's trees, materialized: an engine term instantiated as the native trees' are, Lean's own
    /// terms rebuilt around the engine terms and variables they contain.
    fn lean_expr<C: Core>(&mut self, rt: &mut Rt<H<C>>, o: O) -> R<O> {
        if is_scalar(o) {
            return Ok(o);
        }
        if let Some(&r) = self.lean.get(&(o as usize)) {
            inc(r);
            return Ok(r);
        }
        let r = unsafe {
            if tag(o) == EXTERNAL {
                let (_, e) = handles::handle_id(Ref::from_raw(o))?;
                self.term(rt, Expr(e))?
            } else {
                let ctor = rt.host.hs.expr_ctor;
                let f = |i| ctor_get(o, i);
                match tag(o) as usize {
                    tags::FVAR => {
                        let x = self.lean_var_id(rt, f(0), false);
                        call(rt, ctor[tags::FVAR], &[x as u64])?
                    }
                    tags::MVAR => match rt.host.hs.mvar_bindings().get(&NameKey(f(0))) {
                        Some(&m) => {
                            let e = rt.elab().m.st().mvar(m);
                            self.term(rt, e)?
                        }
                        None => {
                            inc(o);
                            o
                        }
                    },
                    tags::SORT => {
                        let l = self.lean_level(rt, f(0))?;
                        call(rt, ctor[tags::SORT], &[l as u64])?
                    }
                    tags::CONST => {
                        let mut us = Vec::new();
                        let mut l = f(1);
                        while !is_scalar(l) {
                            us.push(self.lean_level(rt, ctor_get(l, 0))?);
                            l = ctor_get(l, 1);
                        }
                        let mut list = bx(0);
                        for u in us.into_iter().rev() {
                            let c = alloc_ctor(1, 2, 0);
                            ctor_set(c, 0, u);
                            ctor_set(c, 1, list);
                            list = c;
                        }
                        inc(f(0));
                        call(rt, ctor[tags::CONST], &[f(0) as u64, list as u64])?
                    }
                    tags::APP => {
                        let (a, b) = (self.lean_expr(rt, f(0))?, self.lean_expr(rt, f(1))?);
                        call(rt, ctor[tags::APP], &[a as u64, b as u64])?
                    }
                    t @ (tags::LAM | tags::FORALL) => {
                        let (ty, b) = (self.lean_expr(rt, f(1))?, self.lean_expr(rt, f(2))?);
                        let bi = *ctor_scalar(o, 3, 8) as u64;
                        inc(f(0));
                        call(rt, ctor[t], &[f(0) as u64, ty as u64, b as u64, bi])?
                    }
                    tags::LET => {
                        let (ty, v, b) = (self.lean_expr(rt, f(1))?, self.lean_expr(rt, f(2))?, self.lean_expr(rt, f(3))?);
                        let nondep = *ctor_scalar(o, 4, 8) as u64;
                        inc(f(0));
                        call(rt, ctor[tags::LET], &[f(0) as u64, ty as u64, v as u64, b as u64, nondep])?
                    }
                    tags::MDATA => {
                        let y = self.lean_expr(rt, f(1))?;
                        inc(f(0));
                        call(rt, ctor[tags::MDATA], &[f(0) as u64, y as u64])?
                    }
                    tags::PROJ => {
                        let y = self.lean_expr(rt, f(2))?;
                        inc(f(0));
                        inc(f(1));
                        call(rt, ctor[tags::PROJ], &[f(0) as u64, f(1) as u64, y as u64])?
                    }
                    _ => {
                        inc(o);
                        o
                    }
                }
            }
        };
        self.remember(o, r);
        Ok(r)
    }
}

/// Represent a rejected declaration's preliminary terms as Lean objects that outlive their metavariable context.
pub(super) fn preliminary_terms<C: Core>(rt: &mut Rt<H<C>>, ty: Expr, value: Option<Expr>) -> R<(env::State, Option<env::State>)> {
    let mut conv = Conv::new([bx(0); 4], [0; 3], bx(0), bx(0), false, true);
    let ty = env::State(conv.expr(rt, ty)?);
    let value = value.map(|e| conv.expr(rt, e).map(env::State)).transpose()?;
    Ok((ty, value))
}

/// The native holes of Lean's info tree `t` (borrowed), whose metavariable names are `prefix`'s (`Conv::var`).
unsafe fn lean_holes(t: O, prefix: O, base: u64, out: &mut Vec<u32>) {
    unsafe fn children(n: O, prefix: O, base: u64, out: &mut Vec<u32>) {
        unsafe {
            let a = ctor_get(n, 0);
            for i in 0..array_size(a) {
                let x = array_get(a, i);
                if tag(n) == 0 { children(x, prefix, base, out) } else { lean_holes(x, prefix, base, out) }
            }
        }
    }
    unsafe {
        match tag(t) {
            0 => lean_holes(ctor_get(t, 1), prefix, base, out),
            1 => {
                let cs = ctor_get(t, 1);
                children(ctor_get(cs, 0), prefix, base, out);
                let tail = ctor_get(cs, 1);
                for i in 0..array_size(tail) {
                    lean_holes(array_get(tail, i), prefix, base, out);
                }
            }
            _ => {
                let n = ctor_get(t, 0);
                if !is_scalar(n) && tag(n) == 2 && ctor_get(n, 0) == prefix
                    && let Ok(n) = super::nat::<u64>(ctor_get(n, 1), "hole index out of range")
                    && let Some(index) = n.checked_sub(base).and_then(|i| u32::try_from(i).ok())
                {
                    out.push(index);
                }
            }
        }
    }
}

/// The changed entries of two projections sorted by declaration index.
fn projection_delta<'a, T: PartialEq>(
    mut old: &'a [T], mut new: &'a [T], id: impl Fn(&T) -> u32,
) -> impl Iterator<Item = (Option<&'a T>, Option<&'a T>)> {
    use std::cmp::Ordering;
    std::iter::from_fn(move || loop {
        match (old.split_first(), new.split_first()) {
            (Some((a, xs)), Some((b, ys))) => match id(a).cmp(&id(b)) {
                Ordering::Less => { old = xs; return Some((Some(a), None)); }
                Ordering::Greater => { new = ys; return Some((None, Some(b))); }
                Ordering::Equal => {
                    (old, new) = (xs, ys);
                    if a != b { return Some((Some(a), Some(b))); }
                }
            },
            (Some((a, xs)), None) => { old = xs; return Some((Some(a), None)); }
            (None, Some((b, ys))) => { new = ys; return Some((None, Some(b))); }
            (None, None) => return None,
        }
    })
}

fn update_binding(m: Obj<MetavarContext>, field: usize, name: O, value: Option<O>) -> Obj<MetavarContext> {
    match value {
        Some(value) => state::assign_field(m, field, name, value),
        None => state::erase_field(m, field, name),
    }
}

/// Install completed fields in a context whose readers have yet to receive it.
fn fill_context(target: O, source: O) {
    unsafe {
        for k in 0..ctor_num_objs(source) {
            let (a, b) = (ctor_get(target, k), ctor_get(source, k));
            inc(b);
            ctor_set(target, k, b);
            dec(a);
        }
    }
}

/// The Lean tree of `t`.
fn tree<C: Core>(rt: &mut Rt<H<C>>, t: &Tree) -> R<O> {
    let f = rt.host.info_fns;
    match t {
        Tree::Context(c, t) => {
            let outer = if matches!(c, Context::Command | Context::SavedCommand(_)) {
                with_conv(rt, |cv, _| Ok(cv.tactic_roots.take()))?
            } else { None };
            let c = with_conv(rt, |cv, rt| cv.context(rt, c))?;
            let t = tree(rt, t)?;
            if outer.is_some() {
                with_conv(rt, |cv, _| { cv.tactic_roots = outer; Ok(()) })?;
            }
            call(rt, f.context, &[c as u64, t as u64])
        }
        Tree::Node(i, cs) => {
            let tactic = matches!(i, Info::Tactic { .. });
            let mut info = if tactic { None } else {
                Some(with_conv(rt, |cv, rt| cv.info(rt, i, TacticRoots::default()))?)
            };
            let outer = if tactic {
                with_conv(rt, |cv, _| Ok(cv.tactic_roots.replace(TacticRoots::default())))?
            } else { None };
            let mut v = Vec::with_capacity(cs.len());
            for c in cs {
                v.push(tree(rt, c)?);
            }
            if tactic {
                info = Some(with_conv(rt, |cv, rt| {
                    let roots = std::mem::replace(&mut cv.tactic_roots, outer).expect("a tactic's child roots");
                    cv.info(rt, i, roots)
                })?);
            }
            let a = lean_rt::prims::array::mk_array(&v);
            call(rt, f.node, &[info.expect("converted info node") as u64, a as u64])
        }
        Tree::Hole(m) => {
            let m = with_conv(rt, |cv, rt| {
                cv.holes.push(*m);
                Ok(cv.mvar(rt, *m))
            })?;
            call(rt, f.hole, &[m as u64])
        }
        Tree::Lean(t) => {
            inc(t.0);
            if rt.host.info_conv.as_ref().is_some_and(|c| c.live) {
                return Ok(t.0);
            }
            let frozen = call(rt, f.freeze_tree, &[t.0 as u64])?;
            with_conv(rt, |cv, _| {
                unsafe { lean_holes(frozen, cv.mvar_prefix, cv.var_bases[1], &mut cv.holes) };
                Ok(())
            })?;
            Ok(frozen)
        }
        Tree::Frozen(t) => {
            inc(t.0);
            Ok(t.0)
        }
    }
}

/// The command context's scoped values, kept until its native info tree is converted.
pub(super) fn snapshot_command_context<C: Core>(rt: &mut Rt<H<C>>) -> R<LeanContext> {
    let module = rt.elab().module;
    let environment = env::environment(rt, module)?;
    let options = super::options::caller(rt)?.into_raw();
    let namespace = rt.elab().scope.ns;
    let namespace = syntax::lean_name(&mut rt.host, namespace);
    let opens = super::open_decls(&mut rt.host);
    Ok(LeanContext { env: environment.into_object(), options, namespace, opens })
}

/// The trees `ts` of the current declaration as Lean's, their holes, also those of the trees Lean code recorded,
/// filled in by the trees `holes` assigns. Lean's trees are the objects its elaborator made; making them anew is the
/// boundary's work, which counts no heartbeats, the engine's terms it makes neither.
pub(super) fn convert<C: Core>(rt: &mut Rt<H<C>>, ts: &[Tree], holes: &InfoAssignment) -> R<Vec<LeanTree>> {
    let beats = rt.elab().m.heartbeats();
    let empty = call(rt, rt.host.info_fns.empty_mctx, &[bx(0) as u64])?;
    let mctx = unsafe { copy_ctor(empty) };
    dec(empty);
    let r = convert_with(rt, ts, holes, mctx, false);
    rt.elab().m.heartbeats();
    lean_rt::obj::set_heartbeats(beats);
    r
}

fn convert_with<C: Core>(rt: &mut Rt<H<C>>, ts: &[Tree], holes: &InfoAssignment, mctx: O, live: bool) -> R<Vec<LeanTree>> {
    rt.host.info_epoch += 1;
    let epoch = rt.host.info_epoch;
    let module = rt.elab().module;
    let env = env::environment(rt, module)?.into_object();
    // The variables' names are Lean's `_uniq.n`, each kind of each conversion numbered in a range of 2^32 of its own,
    // above the ranges of Lean code's runs (`frame::RUN_NAMES`); Lean code's name generator in the trees' contexts
    // takes a prefix of its own.
    let uniq = lean_rt::name::mk_name_str(bx(0), "_uniq");
    inc(uniq);
    inc(uniq);
    let base = |kind: u64| (1u64 << 62) | (kind << 60) | ((epoch as u64 & ((1 << 28) - 1)) << 32);
    let ngen = lean_rt::name::mk_name_num(lean_rt::name::mk_name_str(bx(0), "_leap_info_uniq"), epoch);
    let mut conv = Box::new(Conv::new([uniq, uniq, uniq, ngen], [base(0), base(1), base(2)], env, mctx, live, false));
    // A live conversion continues the declaration's last tactic context and projection history: it names the
    // variables by their handles, so each context shares the unchanged entries of the one before, as Lean's tactic
    // infos share its one context, and the terms' and local contexts' references stay those of the declaration's
    // terms and contexts (the history reindexes the assignment trail when it changed).
    if live {
        conv.last_projection = rt.host.info_projection.take();
        conv.tactic_history = std::mem::take(&mut rt.host.info_history);
    }
    let outer = rt.host.info_conv.replace(conv);
    let r = convert_all(rt, ts, holes).and_then(|ts| {
        with_conv(rt, |c, rt| {
            c.finish_tactics(rt)?;
            if live {
                rt.host.info_projection = c.last_projection.take();
                rt.host.info_history = std::mem::take(&mut c.tactic_history);
            }
            if !live { c.declare(rt)?; }
            Ok(ts)
        })
    });
    rt.host.info_conv = outer;
    r
}

fn convert_all<C: Core>(rt: &mut Rt<H<C>>, ts: &[Tree], holes: &InfoAssignment) -> R<Vec<LeanTree>> {
    let mut out = Vec::with_capacity(ts.len());
    for t in ts {
        out.push(tree(rt, t)?);
    }
    // The holes the trees reach, also through the trees filling them: `InfoTree.substitute` looks up no others.
    let (mut ids, mut vals) = (Vec::new(), Vec::new());
    let mut filled = rustc_hash::FxHashSet::default();
    while let Some(m) = with_conv(rt, |c, _| Ok(c.holes.pop()))? {
        let Some(t) = holes.get(&m) else { continue };
        if !filled.insert(m) { continue; }
        ids.push(with_conv(rt, |c, _| Ok(Conv::var(c.mvar_prefix, c.var_bases[1], m)))?);
        vals.push(tree(rt, t)?);
    }
    if !ids.is_empty() {
        let (ts, ids, vals) = (lean_rt::prims::array::mk_array(&out), lean_rt::prims::array::mk_array(&ids), lean_rt::prims::array::mk_array(&vals));
        let a = call(rt, rt.host.info_fns.substitute, &[ts as u64, ids as u64, vals as u64])?;
        out = unsafe {
            (0..array_size(a)).map(|i| {
                let t = array_get(a, i);
                inc(t);
                t
            }).collect()
        };
        dec(a);
    }
    Ok(out.into_iter().map(LeanTree).collect())
}

/// Hand the trees the native elaborator recorded for a command Lean code had it elaborate to the command state
/// `s_ref` (`Command.State` in a reference) of that Lean code.
pub(super) fn push_command_trees<C: Core>(rt: &mut Rt<H<C>>, s_ref: O, ts: &[Tree], holes: &InfoAssignment) -> R<()> {
    let ts = convert(rt, ts, holes)?;
    let objs: Vec<O> = ts.iter().map(|t| {
        inc(t.0);
        t.0
    }).collect();
    let a = lean_rt::prims::array::mk_array(&objs);
    let st = unsafe { *cell_val(s_ref) };
    let st = call(rt, rt.host.info_fns.push_command_trees, &[st as u64, a as u64])?;
    unsafe { *cell_val(s_ref) = st };
    Ok(())
}

/// The trees of a Lean `Array InfoTree` (borrowed).
pub(super) fn lean_trees(a: O) -> Vec<LeanTree> {
    unsafe {
        (0..array_size(a)).map(|i| {
            let t = array_get(a, i);
            inc(t);
            LeanTree(t)
        }).collect()
    }
}

fn freeze_expr_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    if rt.host.info_conv.is_none() {
        inc(a[0] as O);
        return Ok(a[0]);
    }
    with_conv(rt, |c, rt| c.lean_expr(rt, a[0] as O)).map(|o| o as u64)
}

fn freeze_var_in<const MVAR: bool, C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    if rt.host.info_conv.is_none() {
        inc(a[0] as O);
        return Ok(a[0]);
    }
    with_conv(rt, |c, rt| Ok(c.lean_var_id(rt, a[0] as O, MVAR) as u64))
}

/// The context a frozen tree's `m` stands for: a context a conversion made, itself; any other (Lean code's own, or one
/// Lean code made from a frozen context, which can declare and assign more since), the conversion's.
fn frozen_mctx_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let m = a[0] as O;
    let Some(c) = rt.host.info_conv.as_ref() else {
        inc(m);
        return Ok(a[0]);
    };
    let o = match rt.host.frozen_mctxs.owned.get(&(m as usize)) {
        Some(ContextStorage::Frozen) => m,
        Some(ContextStorage::Tactic(projection)) => {
            if let Some(&frozen) = c.lean.get(&(m as usize)) {
                inc(frozen);
                return Ok(frozen as u64);
            }
            let projection = projection.clone();
            return with_conv(rt, |cv, rt| {
                let frozen = cv.projected_context(rt, projection)?;
                cv.remember(m, frozen);
                rt.host.frozen_mctxs.insert(frozen, ContextStorage::Frozen);
                Ok(frozen as u64)
            });
        }
        None => c.mctx,
    };
    inc(o);
    Ok(o as u64)
}

fn freeze_lctx_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let l = a[0] as O;
    let Some(c) = &rt.host.info_conv else {
        inc(l);
        return Ok(l as u64);
    };
    if let Some(&r) = c.lean.get(&(l as usize)) {
        inc(r);
        return Ok(r as u64);
    }
    inc(l);
    let r = call(rt, rt.host.info_fns.freeze_lctx_core, &[l as u64])?;
    with_conv(rt, |c, _| {
        c.remember(l, r);
        Ok(())
    })?;
    Ok(r as u64)
}

lean_rt::prim! {
    /// `Leap.freezeExpr (e : @&)`.
    fn freeze_expr[C: Core](rt: H<C>, e: Ref) -> Obj {
        super::owned(freeze_expr_in(rt, &[e.raw() as u64]))
    }
}

lean_rt::prim! {
    /// `Leap.instantiateInContext (mctx : @&) (e : @&)`: `e` read in Lean's metavariable context `mctx`, which need
    /// not be a context the engine synchronized (a tree's context, once its declaration's frames ended).
    fn instantiate_in_context[C: Core](rt: H<C>, mctx: Ref, e: Ref) -> Obj {
        let frozen = rt.host.frozen_mctxs.is_frozen(mctx.raw());
        let (mctx, e) = unsafe { (mctx.cast(), e.cast()) };
        if frozen { super::terms::instantiate_frozen_mvars(rt, mctx, e) }
        else { super::terms::instantiate_mvars_in(rt, mctx, e) }.map(Obj::erase)
    }
}

lean_rt::prim! {
    /// `Leap.freezeFVarId (x : @&)` and `Leap.freezeMVarId (m : @&)`.
    fn freeze_var[const MVAR: bool, C: Core](rt: H<C>, x: Ref) -> Obj {
        super::owned(freeze_var_in::<MVAR, C>(rt, &[x.raw() as u64]))
    }
}

lean_rt::prim! {
    /// `Leap.frozenMCtx (m : @&)`.
    fn frozen_mctx[C: Core](rt: H<C>, m: Ref) -> Obj {
        super::owned(frozen_mctx_in(rt, &[m.raw() as u64]))
    }
}

lean_rt::prim! {
    /// `Leap.freezeObject (α) (a : @&)`.
    fn freeze_object[C: Core](rt: H<C>, _t: Erased, a: Ref) -> Obj {
        if rt.host.info_conv.is_none() {
            return Ok(a.to_owned());
        }
        env::retain_value(rt, a)
    }
}

lean_rt::prim! {
    /// `Leap.freezeLCtx (lctx : @&)`.
    fn freeze_lctx[C: Core](rt: H<C>, lctx: Ref) -> Obj {
        super::owned(freeze_lctx_in(rt, &[lctx.raw() as u64]))
    }
}

/// Whether `k` is a synthetic `_leap_fvar.<i>` key carrying an unreachable local-bearing
/// assignment in `eAssignment` for the unused-variables linter (without a `decls` entry).
pub(super) fn is_fvar_only_mvar(k: O) -> bool {
    unsafe {
        if lean_rt::obj::is_scalar(k) || lean_rt::obj::tag(k) != 2 {
            return false;
        }
        let p = ctor_get(k, 0);
        if lean_rt::obj::is_scalar(p) || lean_rt::obj::tag(p) != 1 {
            return false;
        }
        lean_rt::obj::is_scalar(ctor_get(p, 0)) && Ref::from_raw(ctor_get(p, 1)).str() == "_leap_fvar"
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("Leap.freezeExpr", freeze_expr::<C>());
    rt.over_typed("Leap.instantiateInContext", instantiate_in_context::<C>());
    rt.over_typed("Leap.freezeFVarId", freeze_var::<false, C>());
    rt.over_typed("Leap.freezeMVarId", freeze_var::<true, C>());
    rt.over_typed("Leap.frozenMCtx", frozen_mctx::<C>());
    rt.over_typed("Leap.freezeLCtx", freeze_lctx::<C>());
    rt.over_typed("Leap.freezeObject", freeze_object::<C>());
}

/// Hand the trees the native elaborator recorded for Lean code that had it elaborate in the current declaration to
/// that code's `Core.State` (in the reference `s_ref`), whose metavariable context is `mctx` (borrowed): the trees
/// Lean's own elaborator would have recorded there (`withInfoContext'` in the caller), live, and the holes `filled` the
/// native elaborator filled meanwhile in that state's assignment (`assignInfoHoleId`).
pub(super) fn push_core_trees<C: Core>(rt: &mut Rt<H<C>>, s_ref: O, mctx: O, ts: &[Tree], filled: &[(u32, std::rc::Rc<Tree>)]) -> R<()> {
    if ts.is_empty() && filled.is_empty() {
        return Ok(());
    }
    let enabled = unsafe {
        let core = Ref::from_raw(*cell_val(s_ref)).cast::<lean_rt::views::CoreState>();
        // `InfoState.enabled`, after the assignment, lazy assignment, and tree fields.
        *ctor_scalar(core.info_state().raw(), 3, 0) != 0
    };
    if !enabled {
        return Ok(());
    }
    inc(mctx);
    let all: Vec<Tree> = ts.iter().cloned().chain(filled.iter().map(|(_, t)| (**t).clone())).collect();
    let converted = convert_with(rt, &all, &InfoAssignment::default(), mctx, true)?;
    let objs = |ts: &[LeanTree]| -> Vec<O> { ts.iter().map(|t| { inc(t.0); t.0 }).collect() };
    let (trees, vals) = converted.split_at(ts.len());
    let ids: Vec<O> = filled.iter().map(|&(m, _)| handles::mvar_name(&mut rt.host, m).into_raw()).collect();
    let (a, ids, vals) = (lean_rt::prims::array::mk_array(&objs(trees)), lean_rt::prims::array::mk_array(&ids), lean_rt::prims::array::mk_array(&objs(vals)));
    let st = unsafe { *cell_val(s_ref) };
    let st = call(rt, rt.host.info_fns.push_core_trees, &[st as u64, a as u64, ids as u64, vals as u64])?;
    unsafe { *cell_val(s_ref) = st };
    Ok(())
}

/// The trees in the info state of the command state `s_ref` (`Command.State` in a reference) of Lean code, which can
/// hold the trees the native elaborator gave it live, frozen (`Leap.freezeInfoTree`) before a command the code has
/// the native elaborator elaborate ends the declaration their terms are of.
pub(super) fn freeze_command_trees<C: Core>(rt: &mut Rt<H<C>>, s_ref: O) -> R<()> {
    let st = unsafe { *cell_val(s_ref) };
    inc(st);
    let a = call(rt, rt.host.info_fns.command_trees, &[st as u64])?;
    let ts: Vec<Tree> = unsafe {
        (0..array_size(a)).map(|i| {
            let t = array_get(a, i);
            inc(t);
            Tree::Lean(LeanTree(t))
        }).collect()
    };
    dec(a);
    if ts.is_empty() {
        return Ok(());
    }
    let frozen = convert(rt, &ts, &InfoAssignment::default())?;
    let objs: Vec<O> = frozen.iter().map(|t| {
        inc(t.0);
        t.0
    }).collect();
    let a = lean_rt::prims::array::mk_array(&objs);
    let st = unsafe { *cell_val(s_ref) };
    let st = call(rt, rt.host.info_fns.set_command_trees, &[st as u64, a as u64])?;
    unsafe { *cell_val(s_ref) = st };
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::{Arc, atomic::{AtomicUsize, Ordering}};

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn info_nodes_release_their_temporary_children() {
        unsafe fn dropped(data: usize) {
            let count = unsafe { Box::from_raw(data as *mut Arc<AtomicUsize>) };
            count.fetch_add(1, Ordering::Relaxed);
        }
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut meta = super::super::Meta::<crate::meta::Meta>::load().expect("meta image");
            let count = Arc::new(AtomicUsize::new(0));
            let child = unsafe { alloc_external_owned(240, Box::into_raw(Box::new(count.clone())) as usize, dropped) };
            let children = lean_rt::prims::array::mk_array(&[child]);
            let f = meta.rt.host.info_fns.node;
            let node = call(&mut meta.rt, f, &[bx(0) as u64, children as u64]).unwrap();
            assert_eq!(count.load(Ordering::Relaxed), 0);
            dec(node);
            assert_eq!(count.load(Ordering::Relaxed), 1);
        }).unwrap().join().unwrap();
    }
}
