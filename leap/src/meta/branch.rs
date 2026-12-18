//! Declaration-local native context carried with an asynchronous body.
use super::{
    Ctx, CtxNode, Delayed, FVarDecl, LMVarDecl, LMVarOrder, LocalKind, MKind, MVarDecl, Meta,
};
use crate::branch_terms::{BranchTerms, TermRoots};
use crate::expr::{BI, Expr};
use crate::level::Level;
use crate::name::Name;
use rustc_hash::FxHashMap;

struct Roots {
    values: TermRoots,
}

impl Roots {
    fn new(values: TermRoots) -> Self {
        Self { values }
    }
    fn name(&mut self, name: Name) -> u32 {
        let index = self.values.names.len() as u32;
        self.values.names.push(name);
        index
    }
    fn expr(&mut self, expr: Expr) -> u32 {
        let index = self.values.exprs.len() as u32;
        self.values.exprs.push(expr);
        index
    }
    fn level(&mut self, level: Level) -> u32 {
        let index = self.values.levels.len() as u32;
        self.values.levels.push(level);
        index
    }
}

struct FreeVar {
    name: u32,
    ty: u32,
    val: Option<u32>,
    bi: BI,
    nondep: bool,
    home: Ctx,
    inst: bool,
    kind: FreeVarKind,
}

enum FreeVarKind {
    Default,
    ImplDetail,
    AuxDecl(Option<u32>),
}

struct MetaVar {
    ty: u32,
    lctx: Ctx,
    kind: MKind,
    depth: u32,
    user_name: u32,
    num_scope_args: u32,
    instance_typed: bool,
}

/// The local native state a proof branch reads, with every store handle in one term packet.
/// IDs of free variables, metavariables and context nodes are kept because expressions refer to them by number.
pub(crate) struct BranchContext {
    terms: BranchTerms,
    body_names: usize,
    body_levels: usize,
    body_exprs: usize,
    fvars: Vec<Option<FreeVar>>,
    ctx_nodes: Vec<Option<(u32, u32, Ctx, u32, Ctx, Ctx, Ctx)>>,
    ctx_names: Vec<(u32, Vec<(u32, u32)>)>,
    ctx_bis: Vec<(u32, BI)>,
    lctx: Ctx,
    mvars: Vec<Option<MetaVar>>,
    user_names: Vec<(u32, u32)>,
    massign: Vec<Option<u32>>,
    dassign: Vec<(u32, Delayed)>,
    lmvars: Vec<Option<(u32, u32, u32)>>,
    lassign: Vec<Option<u32>>,
    fvar_alias: FxHashMap<u32, u32>,
}

impl BranchContext {
    pub(crate) fn capture(m: &Meta, body: TermRoots) -> Self {
        let body_names = body.names.len();
        let body_levels = body.levels.len();
        let body_exprs = body.exprs.len();
        let mut roots = Roots::new(body);
        let fvars = m
            .fvars
            .iter()
            .skip(1)
            .map(|d| Some(FreeVar {
                name: roots.name(d.name),
                ty: roots.expr(d.ty),
                val: d.val.map(|e| roots.expr(e)),
                bi: d.bi,
                nondep: d.nondep,
                home: d.home,
                inst: d.inst,
                kind: match d.kind {
                    LocalKind::Default => FreeVarKind::Default,
                    LocalKind::ImplDetail => FreeVarKind::ImplDetail,
                    LocalKind::AuxDecl(name) => FreeVarKind::AuxDecl(name.map(|n| roots.name(n))),
                },
            }))
            .collect();
        let ctx_nodes = m
            .ctx_nodes
            .iter()
            .map(|n| {
                Some((
                    n.fvar,
                    roots.name(n.name),
                    n.prev,
                    n.len,
                    n.last_inst,
                    n.run,
                    n.jump,
                ))
            })
            .collect();
        let ctx_names = m
            .ctx_names
            .iter()
            .map(|(&ctx, names)| {
                (
                    ctx,
                    names
                        .iter()
                        .map(|(&name, &fvar)| (roots.name(name), fvar))
                        .collect(),
                )
            })
            .collect();
        let ctx_bis = m.ctx_bis.iter().map(|(&ctx, &bi)| (ctx, bi)).collect();
        let mvars = m
            .mvars
            .iter()
            .map(|d| Some(MetaVar {
                ty: roots.expr(d.ty),
                lctx: d.lctx,
                kind: d.kind,
                depth: d.depth,
                user_name: roots.name(d.user_name),
                num_scope_args: d.num_scope_args,
                instance_typed: d.instance_typed,
            }))
            .collect();
        let user_names = m
            .user_names
            .iter()
            .map(|(&name, &id)| (roots.name(name), id))
            .collect();
        let massign = m.massign.iter().map(|e| e.map(|e| roots.expr(e))).collect();
        let dassign = m.dassign.iter().map(|(&id, d)| (id, d.clone())).collect();
        let lmvars = m
            .lmvars
            .iter()
            .map(|d| {
                Some((
                    d.depth,
                    d.order.created_after,
                    roots.name(d.order.lean_name),
                ))
            })
            .collect();
        let lassign = m
            .lassign
            .iter()
            .map(|l| l.map(|l| roots.level(l)))
            .collect();
        let terms = BranchTerms::capture(&m.st, &roots.values);
        Self {
            terms,
            body_names,
            body_levels,
            body_exprs,
            fvars,
            ctx_nodes,
            ctx_names,
            ctx_bis,
            lctx: m.lctx,
            mvars,
            user_names,
            massign,
            dassign,
            lmvars,
            lassign,
            fvar_alias: m.st.fvar_alias.clone(),
        }
    }

    /// Pruned capture: transitively traces only the fvars, ctx nodes, mvars, and lmvars
    /// reachable from `body`, `extra_exprs`, `extra_fvars`, and `live_ctxs` (plus `m.lctx`),
    /// leaving dead slots as `None` stubs so IDs remain 1-to-1 with zero dead term serialization.
    pub(crate) fn capture_pruned(
        m: &Meta,
        body: TermRoots,
        live_ctxs: &[Ctx],
        extra_fvars: &[u32],
        extra_exprs: &[Expr],
    ) -> Self {
        if m.mvars.len() <= 32 && m.lmvars.len() <= 32 && m.fvars.len() <= 64 && m.ctx_nodes.len() <= 64 {
            return Self::capture(m, body);
        }
        let mut live_ctx = vec![false; m.ctx_nodes.len()];
        let mut live_fvar = vec![false; m.fvars.len()];
        let mut live_mvar = vec![false; m.mvars.len()];
        let mut live_lmvar = vec![false; m.lmvars.len()];
        let mut ctx_stack: Vec<Ctx> = Vec::with_capacity(live_ctxs.len() + 1);
        let mut fvar_stack: Vec<u32> = Vec::new();
        let mut mvar_stack: Vec<u32> = Vec::new();
        let mut lmvar_stack: Vec<u32> = Vec::new();
        let mut expr_stack: Vec<Expr> = Vec::new();
        let mut level_stack: Vec<Level> = Vec::new();
        let mut expr_seen = rustc_hash::FxHashSet::default();
        let mut level_seen = rustc_hash::FxHashSet::default();

        if !live_ctx.is_empty() { live_ctx[0] = true; }
        let mark_ctx = |c: Ctx, live_ctx: &mut [bool], ctx_stack: &mut Vec<Ctx>| {
            let idx = c.0 as usize;
            if idx < live_ctx.len() && !live_ctx[idx] {
                live_ctx[idx] = true;
                ctx_stack.push(c);
            }
        };
        let mark_fvar = |id: u32, live_fvar: &mut [bool], fvar_stack: &mut Vec<u32>| {
            let idx = id as usize;
            if idx > 0 && idx < live_fvar.len() && !live_fvar[idx] {
                live_fvar[idx] = true;
                fvar_stack.push(id);
            }
        };
        let mark_mvar = |id: u32, live_mvar: &mut [bool], mvar_stack: &mut Vec<u32>| {
            let idx = id as usize;
            if idx < live_mvar.len() && !live_mvar[idx] {
                live_mvar[idx] = true;
                mvar_stack.push(id);
            }
        };
        let mark_lmvar = |id: u32, live_lmvar: &mut [bool], lmvar_stack: &mut Vec<u32>| {
            let idx = id as usize;
            if idx < live_lmvar.len() && !live_lmvar[idx] {
                live_lmvar[idx] = true;
                lmvar_stack.push(id);
            }
        };
        let push_expr = |e: Expr, m: &Meta, expr_seen: &mut rustc_hash::FxHashSet<Expr>, expr_stack: &mut Vec<Expr>| {
            if (m.st.ex.has_fvar(e) || m.st.ex.has_any_mvar(e)) && expr_seen.insert(e) {
                expr_stack.push(e);
            }
        };
        let push_level = |l: Level, m: &Meta, level_seen: &mut rustc_hash::FxHashSet<Level>, level_stack: &mut Vec<Level>| {
            if m.st.lv.has_mvar(l) && level_seen.insert(l) {
                level_stack.push(l);
            }
        };

        mark_ctx(m.lctx, &mut live_ctx, &mut ctx_stack);
        for &c in live_ctxs {
            mark_ctx(c, &mut live_ctx, &mut ctx_stack);
        }
        for &id in extra_fvars {
            mark_fvar(id, &mut live_fvar, &mut fvar_stack);
        }
        for &e in body.exprs.iter().chain(extra_exprs.iter()) {
            push_expr(e, m, &mut expr_seen, &mut expr_stack);
        }
        for &l in &body.levels {
            push_level(l, m, &mut level_seen, &mut level_stack);
        }

        loop {
            let mut progressed = false;
            while let Some(c) = ctx_stack.pop() {
                progressed = true;
                let n = &m.ctx_nodes[c.0 as usize];
                mark_fvar(n.fvar, &mut live_fvar, &mut fvar_stack);
                mark_ctx(n.prev, &mut live_ctx, &mut ctx_stack);
                mark_ctx(n.last_inst, &mut live_ctx, &mut ctx_stack);
                mark_ctx(n.run, &mut live_ctx, &mut ctx_stack);
                mark_ctx(n.jump, &mut live_ctx, &mut ctx_stack);
            }
            while let Some(id) = fvar_stack.pop() {
                progressed = true;
                let d = &m.fvars[id as usize];
                mark_ctx(d.home, &mut live_ctx, &mut ctx_stack);
                if let Some(&root) = m.st.fvar_alias.get(&id) {
                    mark_fvar(root, &mut live_fvar, &mut fvar_stack);
                }
                push_expr(d.ty, m, &mut expr_seen, &mut expr_stack);
                if let Some(v) = d.val {
                    push_expr(v, m, &mut expr_seen, &mut expr_stack);
                }
            }
            while let Some(id) = mvar_stack.pop() {
                progressed = true;
                let d = &m.mvars[id as usize];
                mark_ctx(d.lctx, &mut live_ctx, &mut ctx_stack);
                push_expr(d.ty, m, &mut expr_seen, &mut expr_stack);
                if let Some(Some(a)) = m.massign.get(id as usize) {
                    push_expr(*a, m, &mut expr_seen, &mut expr_stack);
                }
                if let Some(del) = m.dassign.get(&id) {
                    mark_mvar(del.pending, &mut live_mvar, &mut mvar_stack);
                    for &fv in &del.fvars {
                        mark_fvar(fv, &mut live_fvar, &mut fvar_stack);
                    }
                }
            }
            while let Some(id) = lmvar_stack.pop() {
                progressed = true;
                if let Some(Some(l)) = m.lassign.get(id as usize) {
                    push_level(*l, m, &mut level_seen, &mut level_stack);
                }
            }
            while let Some(l) = level_stack.pop() {
                progressed = true;
                use crate::level::LNode;
                match m.st.lv.get(l) {
                    LNode::MVar(id) => mark_lmvar(id, &mut live_lmvar, &mut lmvar_stack),
                    LNode::Succ(a) => push_level(a, m, &mut level_seen, &mut level_stack),
                    LNode::Max(a, b) | LNode::IMax(a, b) => {
                        push_level(a, m, &mut level_seen, &mut level_stack);
                        push_level(b, m, &mut level_seen, &mut level_stack);
                    }
                    LNode::Zero | LNode::Param(_) => {}
                }
            }
            while let Some(e) = expr_stack.pop() {
                progressed = true;
                use crate::expr::E;
                match m.st.get(e) {
                    E::FVar(id) => mark_fvar(id, &mut live_fvar, &mut fvar_stack),
                    E::MVar(id) => mark_mvar(id, &mut live_mvar, &mut mvar_stack),
                    E::Sort(l) => push_level(l, m, &mut level_seen, &mut level_stack),
                    E::Const(_, ls) => {
                        for &l in m.st.lv.list_get(ls) {
                            push_level(l, m, &mut level_seen, &mut level_stack);
                        }
                    }
                    E::App(f, a) => {
                        push_expr(f, m, &mut expr_seen, &mut expr_stack);
                        push_expr(a, m, &mut expr_seen, &mut expr_stack);
                    }
                    E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => {
                        push_expr(d, m, &mut expr_seen, &mut expr_stack);
                        push_expr(b, m, &mut expr_seen, &mut expr_stack);
                    }
                    E::Let(_, t, v, b, _) => {
                        push_expr(t, m, &mut expr_seen, &mut expr_stack);
                        push_expr(v, m, &mut expr_seen, &mut expr_stack);
                        push_expr(b, m, &mut expr_seen, &mut expr_stack);
                    }
                    E::Proj(_, _, s) | E::MData(_, s) => {
                        push_expr(s, m, &mut expr_seen, &mut expr_stack);
                    }
                    E::BVar(_) | E::Nat(_) | E::BigNat(_) | E::Str(_) => {}
                }
            }
            if !progressed { break; }
        }

        let body_names = body.names.len();
        let body_levels = body.levels.len();
        let body_exprs = body.exprs.len();
        let mut roots = Roots::new(body);
        let fvars = m
            .fvars
            .iter()
            .enumerate()
            .skip(1)
            .map(|(idx, d)| {
                live_fvar[idx].then(|| FreeVar {
                    name: roots.name(d.name),
                    ty: roots.expr(d.ty),
                    val: d.val.map(|e| roots.expr(e)),
                    bi: d.bi,
                    nondep: d.nondep,
                    home: d.home,
                    inst: d.inst,
                    kind: match d.kind {
                        LocalKind::Default => FreeVarKind::Default,
                        LocalKind::ImplDetail => FreeVarKind::ImplDetail,
                        LocalKind::AuxDecl(name) => FreeVarKind::AuxDecl(name.map(|n| roots.name(n))),
                    },
                })
            })
            .collect();
        let ctx_nodes = m
            .ctx_nodes
            .iter()
            .enumerate()
            .map(|(idx, n)| {
                live_ctx[idx].then(|| (
                    n.fvar,
                    roots.name(n.name),
                    n.prev,
                    n.len,
                    n.last_inst,
                    n.run,
                    n.jump,
                ))
            })
            .collect();
        let ctx_names = m
            .ctx_names
            .iter()
            .filter(|&(&ctx, _)| (ctx as usize) < live_ctx.len() && live_ctx[ctx as usize])
            .map(|(&ctx, names)| {
                (
                    ctx,
                    names
                        .iter()
                        .map(|(&name, &fvar)| (roots.name(name), fvar))
                        .collect(),
                )
            })
            .collect();
        let ctx_bis = m
            .ctx_bis
            .iter()
            .filter(|&(&ctx, _)| (ctx as usize) < live_ctx.len() && live_ctx[ctx as usize])
            .map(|(&ctx, &bi)| (ctx, bi))
            .collect();
        let max_live_mvar = live_mvar.iter().rposition(|&b| b).map_or(0, |i| i + 1);
        let mvars = (0..max_live_mvar)
            .map(|idx| {
                live_mvar[idx].then(|| {
                    let d = &m.mvars[idx];
                    MetaVar {
                        ty: roots.expr(d.ty),
                        lctx: d.lctx,
                        kind: d.kind,
                        depth: d.depth,
                        user_name: roots.name(d.user_name),
                        num_scope_args: d.num_scope_args,
                        instance_typed: d.instance_typed,
                    }
                })
            })
            .collect();
        let user_names = if max_live_mvar == 0 {
            Vec::new()
        } else {
            m.user_names
                .iter()
                .filter(|&(_, &id)| (id as usize) < max_live_mvar && live_mvar[id as usize])
                .map(|(&name, &id)| (roots.name(name), id))
                .collect()
        };
        let massign = (0..max_live_mvar)
            .map(|idx| if live_mvar[idx] { m.massign[idx].map(|e| roots.expr(e)) } else { None })
            .collect();
        let dassign = if max_live_mvar == 0 {
            Vec::new()
        } else {
            m.dassign
                .iter()
                .filter(|&(&id, _)| (id as usize) < max_live_mvar && live_mvar[id as usize])
                .map(|(&id, d)| (id, d.clone()))
                .collect()
        };
        let max_live_lmvar = live_lmvar.iter().rposition(|&b| b).map_or(0, |i| i + 1);
        let lmvars = (0..max_live_lmvar)
            .map(|idx| {
                live_lmvar[idx].then(|| {
                    let d = &m.lmvars[idx];
                    (d.depth, d.order.created_after, roots.name(d.order.lean_name))
                })
            })
            .collect();
        let lassign = (0..max_live_lmvar)
            .map(|idx| if live_lmvar[idx] { m.lassign[idx].map(|l| roots.level(l)) } else { None })
            .collect();
        let fvar_alias = m
            .st
            .fvar_alias
            .iter()
            .filter(|&(&id, _)| (id as usize) < live_fvar.len() && live_fvar[id as usize])
            .map(|(&k, &v)| (k, v))
            .collect();
        let terms = BranchTerms::capture(&m.st, &roots.values);
        Self {
            terms,
            body_names,
            body_levels,
            body_exprs,
            fvars,
            ctx_nodes,
            ctx_names,
            ctx_bis,
            lctx: m.lctx,
            mvars,
            user_names,
            massign,
            dassign,
            lmvars,
            lassign,
            fvar_alias,
        }
    }

    /// Install the context in a fresh branch Meta and return its body roots in capture order.
    pub(crate) fn replay(self, m: &mut Meta) -> TermRoots {
        assert_eq!(m.fvars.len(), 1, "branch context needs a fresh Meta");
        assert_eq!(m.ctx_nodes.len(), 1, "branch context needs a fresh Meta");
        assert!(
            m.mvars.is_empty() && m.lmvars.is_empty(),
            "branch context needs a fresh Meta"
        );
        let roots = self.terms.replay(&mut m.st);
        let names = &roots.names;
        let exprs = &roots.exprs;
        let levels = &roots.levels;
        let prop = m.st.prop();
        m.fvars.truncate(1);
        m.fvars.extend(
            self.fvars
                .into_iter()
                .map(|d| match d {
                    Some(d) => FVarDecl {
                        name: names[d.name as usize],
                        ty: exprs[d.ty as usize],
                        val: d.val.map(|i| exprs[i as usize]),
                        bi: d.bi,
                        nondep: d.nondep,
                        home: d.home,
                        inst: d.inst,
                        kind: match d.kind {
                            FreeVarKind::Default => LocalKind::Default,
                            FreeVarKind::ImplDetail => LocalKind::ImplDetail,
                            FreeVarKind::AuxDecl(name) => {
                                LocalKind::AuxDecl(name.map(|i| names[i as usize]))
                            }
                        },
                    },
                    None => FVarDecl {
                        name: Name::ANON,
                        ty: prop,
                        val: None,
                        bi: BI::Default,
                        nondep: false,
                        home: Ctx(0),
                        inst: false,
                        kind: LocalKind::Default,
                    },
                }),
        );
        // FVar IDs survive transport, but the lower bounds used by abstraction are
        // expression IDs in this store. Derive them from the replayed terms.
        m.st.clear_fvar_aliases();
        for (alias, root) in self.fvar_alias {
            m.record_fvar_alias(alias, root);
        }
        let mut ctx_nodes: Vec<CtxNode> = Vec::with_capacity(self.ctx_nodes.len());
        for (i, node) in self.ctx_nodes.into_iter().enumerate() {
            match node {
                Some((fvar, name, prev, len, last_inst, run, jump)) => {
                    let max_root = if i == 0 {
                        0
                    } else {
                        ctx_nodes[prev.0 as usize].max_root.max(m.st.fvar_root(fvar))
                    };
                    ctx_nodes.push(CtxNode {
                        fvar,
                        name: names[name as usize],
                        prev,
                        len,
                        last_inst,
                        run,
                        jump,
                        max_root,
                    });
                }
                None => {
                    ctx_nodes.push(CtxNode {
                        fvar: 0,
                        name: Name::ANON,
                        prev: Ctx(0),
                        len: 0,
                        last_inst: Ctx(0),
                        run: Ctx(0),
                        jump: Ctx(0),
                        max_root: 0,
                    });
                }
            }
        }
        m.ctx_nodes = ctx_nodes;
        m.ctx_names = self
            .ctx_names
            .into_iter()
            .map(|(ctx, values)| {
                (
                    ctx,
                    values
                        .into_iter()
                        .map(|(name, fvar)| (names[name as usize], fvar))
                        .collect(),
                )
            })
            .collect();
        m.ctx_bis = self.ctx_bis.into_iter().collect();
        m.lctx = self.lctx;
        m.mvars = self
            .mvars
            .into_iter()
            .map(|d| match d {
                Some(d) => MVarDecl {
                    ty: exprs[d.ty as usize],
                    lctx: d.lctx,
                    kind: d.kind,
                    depth: d.depth,
                    user_name: names[d.user_name as usize],
                    num_scope_args: d.num_scope_args,
                    instance_typed: d.instance_typed,
                },
                None => MVarDecl {
                    ty: prop,
                    lctx: Ctx(0),
                    kind: MKind::Natural,
                    depth: 0,
                    user_name: Name::ANON,
                    num_scope_args: 0,
                    instance_typed: false,
                },
            })
            .collect();
        m.user_names = self
            .user_names
            .into_iter()
            .map(|(name, id)| (names[name as usize], id))
            .collect();
        m.massign = self
            .massign
            .into_iter()
            .map(|e| e.map(|i| exprs[i as usize]))
            .collect();
        m.dassign = self.dassign.into_iter().collect();
        m.lmvars = self
            .lmvars
            .into_iter()
            .map(|d| match d {
                Some((depth, created_after, lean_name)) => LMVarDecl {
                    depth,
                    order: LMVarOrder {
                        created_after,
                        lean_name: names[lean_name as usize],
                    },
                },
                None => LMVarDecl {
                    depth: 0,
                    order: LMVarOrder {
                        created_after: 0,
                        lean_name: Name::ANON,
                    },
                },
            })
            .collect();
        m.lassign = self
            .lassign
            .into_iter()
            .map(|l| l.map(|i| levels[i as usize]))
            .collect();
        m.assign_epoch += 1;
        m.last_lassign_change = m.assign_epoch;
        m.clear_ctx_membership();
        TermRoots {
            names: roots.names.into_iter().take(self.body_names).collect(),
            levels: roots.levels.into_iter().take(self.body_levels).collect(),
            exprs: roots.exprs.into_iter().take(self.body_exprs).collect(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Store};
    use crate::expr::E;
    use crate::info::Info;
    use crate::level::LNode;

    fn meta() -> Meta {
        Meta::new(Store::empty(), Env::new(Vec::new()), Info::default())
    }

    #[test]
    fn replay_derives_alias_bounds_from_the_receiving_store() {
        for locals in [0, 70] {
            let mut source = meta();
            let name = source.st.names.of("x");
            let ty = source.st.prop();
            // An unused local occupies a slot in the source expression arena only.
            source.push_local(name, ty, None, BI::Default, false);
            source.lctx = Ctx(0);
            let x = source.push_local(name, ty, None, BI::Default, false);
            let id = source.fvar_id(x);
            let original = source.lctx;
            source.lctx = Ctx(0);
            let alias = source.push_local_alias(original, id, ty, None, false);
            for _ in 0..locals {
                source.push_local(name, ty, None, BI::Default, false);
            }
            let body = TermRoots { names: vec![], levels: vec![], exprs: vec![alias, x] };
            let packet = BranchContext::capture_pruned(&source, body, &[original], &[], &[]);
            let mut target = meta();
            let copied = packet.replay(&mut target);
            let [alias, x] = copied.exprs[..] else { unreachable!() };
            assert!(alias.0 < source.st.fvar_lower_bound(id));
            assert_eq!(target.fvars_in_context(original, alias), x);
            let bound = target.st.bvar(0);
            assert_eq!(target.abstract_fvars_newer(alias, &[id]), bound);
            assert_eq!(target.abstract_fvars_newer(x, &[target.fvar_id(alias)]), bound);
        }
    }

    #[test]
    fn branch_context_round_trip_between_stores() {
        fn assert_send<T: Send>() {}
        assert_send::<BranchContext>();
        let mut source = meta();
        let name = source.st.names.of("branch.local");
        let renamed = source.st.names.of("branch.renamed");
        let mname = source.st.names.of("branch.goal");
        let type_name = source.st.names.of("Nat");
        let ty = source.st.cnst(type_name, &[]);
        let fvar = source.push_local(name, ty, None, BI::Default, false);
        let fvar_id = source.fvar_id(fvar);
        source.lctx = source.push_named(Ctx(0), fvar_id, renamed);
        let goal = source.new_mvar_in(ty, source.lctx, MKind::Natural, mname);
        let E::MVar(goal_id) = source.st.get(goal) else {
            unreachable!()
        };
        source.assign(goal_id, fvar);
        let level = source.new_lmvar();
        let level_id = match source.st.lv.get(level) {
            LNode::MVar(id) => id,
            _ => unreachable!(),
        };
        source.lassign_set(level_id, Level(0));
        let body = TermRoots {
            names: vec![name],
            levels: vec![level],
            exprs: vec![goal],
        };
        let packet = BranchContext::capture(&source, body);

        let mut target = meta();
        target.st.names.of("unrelated.name");
        target.st.mk(E::Nat(47));
        let copied = packet.replay(&mut target);
        assert_eq!(
            target.st.names.display(target.fdecl(fvar_id).name),
            "branch.local"
        );
        assert_eq!(
            target
                .st
                .names
                .display(target.ctx_nodes[target.lctx.0 as usize].name),
            "branch.renamed"
        );
        assert_eq!(
            target.st.names.display(target.mdecl(goal_id).user_name),
            "branch.goal"
        );
        assert_eq!(
            target.massign[goal_id as usize],
            Some(target.st.fvar(fvar_id))
        );
        assert_eq!(target.lassignment(level_id), Some(Level(0)));
        assert_eq!(target.st.get(copied.exprs[0]), E::MVar(goal_id));
        assert_eq!(target.st.names.display(copied.names[0]), "branch.local");
        assert_eq!(target.st.lv.get(copied.levels[0]), LNode::MVar(level_id));
    }
}
