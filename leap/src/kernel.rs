//! The elaborator's names, levels, terms and constants as leap-kernel's, through its typed interface
//! (`leap_kernel::declaration`): interned into a kernel `Input` with its own constructors, so that nothing is written
//! out and read back. Two memos map ours to the kernel's handles: a lasting one for what outlives a declaration
//! (names, and the levels and terms `is_lasting` holds), and the declaration's own, cleared at [`ToKernel::reset`].
//! The kernel's terms leave out binder names and kinds and
//! `let`'s non-dependence flag; metadata, free and meta variables never reach it. Lasting entries are logged, so
//! that a rollback of the kernel's input to a checkpoint drops the ones made after it, whose handles it voids.
use crate::env::{Const, Hints, Block, Kind, Store};
use crate::expr::{E, Expr};
use crate::level::{LNode, Level};
use crate::name::{Name, Part};
use leap_kernel::declaration::{Constructor, Declaration, Inductive, InductiveBlock, MutualDefinition, QuotientKind, Safety, Signature};
use leap_kernel::parse::Input;
use leap_kernel::term::{self as kt, Node, Univ};
use rustc_hash::FxHashMap;

pub(crate) mod recorded;
pub mod report;
pub(crate) mod running;
pub mod worker;

/// Only a declaration refusal carries a Lean Kernel.Exception. The error text travels
/// with the failed request in both cases.
#[derive(serde::Serialize, serde::Deserialize)]
enum Diagnostic {
    Refused(report::Report),
    Internal,
}

fn internal_message(e: &leap_kernel::error::Error) -> Option<String> {
    matches!(e, leap_kernel::error::Error::Internal(_)).then(|| format!("unexpected internal error: kernel: {e}"))
}

/// A kernel handle per term in each populated page. A term far from the start of the segment
/// needs one page of handles and the directory up to that page.
#[derive(Default)]
struct ExprPages(Vec<Option<Box<[kt::Expr; 1024]>>>);

impl ExprPages {
    const EMPTY: kt::Expr = u32::MAX;

    #[inline(always)]
    fn get(&self, off: usize) -> Option<kt::Expr> {
        let h = self.0.get(off >> 10)?.as_ref()?[off & 1023];
        (h != Self::EMPTY).then_some(h)
    }

    #[inline]
    fn insert(&mut self, off: usize, h: kt::Expr) {
        debug_assert_ne!(h, Self::EMPTY);
        let pi = off >> 10;
        if pi >= self.0.len() {
            self.0.resize_with(pi + 1, || None);
        }
        self.0[pi].get_or_insert_with(|| Box::new([Self::EMPTY; 1024]))[off & 1023] = h;
    }

    fn remove(&mut self, off: usize) {
        self.0[off >> 10].as_mut().unwrap()[off & 1023] = Self::EMPTY;
    }

    fn record_binders(&self, base: u32, ours: &mut FxHashMap<kt::Expr, Expr>) {
        for (i, page) in self.0.iter().enumerate() {
            for (j, &h) in page.iter().flat_map(|p| p.iter().enumerate()) {
                if h != Self::EMPTY {
                    ours.entry(h).or_insert(Expr(base + (i * 1024 + j) as u32));
                }
            }
        }
    }
}

/// Split base and persisted segments so persisted IDs never allocate an 8 MiB gap table.
#[derive(Default)]
struct ExprMemo {
    base_pages: ExprPages,
    persist_pages: ExprPages,
}

impl ExprMemo {
    #[inline(always)]
    fn split(e: Expr) -> (bool, usize) {
        if e.0 >= crate::expr::PERSIST_BASE {
            (true, (e.0 - crate::expr::PERSIST_BASE) as usize)
        } else {
            (false, e.0 as usize)
        }
    }

    #[inline(always)]
    fn get(&self, e: Expr) -> Option<kt::Expr> {
        let (persisted, off) = Self::split(e);
        let pages = if persisted { &self.persist_pages } else { &self.base_pages };
        pages.get(off)
    }

    #[inline]
    fn insert(&mut self, e: Expr, h: kt::Expr) {
        let (persisted, off) = Self::split(e);
        let pages = if persisted { &mut self.persist_pages } else { &mut self.base_pages };
        pages.insert(off, h);
    }

    fn remove(&mut self, e: Expr) {
        let (persisted, off) = Self::split(e);
        let pages = if persisted { &mut self.persist_pages } else { &mut self.base_pages };
        pages.remove(off);
    }
}

#[derive(Default)]
pub struct ToKernel {
    names: FxHashMap<Name, kt::Name>,
    levels: FxHashMap<Level, kt::Level>,
    exprs: ExprMemo,
    local_levels: FxHashMap<Level, kt::Level>,
    local_exprs: FxHashMap<Expr, kt::Expr>,
    /// Generation-stamped dense memo for local declaration terms (`e.0 - local_base < LOCAL_DENSE_LIMIT`).
    local_dense: Vec<(u32, kt::Expr)>,
    /// Larger local offsets, relative to the end of the dense prefix. Dropped at each generation change.
    local_tail: ExprPages,
    local_gen: u32,
    local_base: u32,
    name_log: Vec<Name>,
    level_log: Vec<Level>,
    expr_log: Vec<Expr>,
    /// Counts wholesale clears of `exprs`; a checkpoint from another epoch has no offset in `expr_log`.
    expr_epoch: u64,
    /// Constants declared under another name; while there are any, every term is the declaration's own (a lasting
    /// term may mention a renamed constant).
    rename: FxHashMap<Name, Name>,
    diagnostic: Option<Diagnostic>,
    /// The declarations of the entered module that the kernel took as identical to one it had, installing nothing: an import's, or the
    /// module's own when that was submitted again. A packet that never enters the store (`worker::try_check_wire_direct`) adds
    /// its own.
    redeclared: Vec<worker::WireName>,
    /// The kernel's resolution of repeated names (`Input::view_generation`) the lasting term memo was made under.
    view: u64,
    /// The declaration's terms that name a constant through the module's view (one modules outside each other's
    /// import closures both declare): never lasting.
    view_terms: rustc_hash::FxHashSet<Expr>,
}

/// Where a lasting memo stands: [`ToKernel::rollback`] returns to it.
#[derive(Clone, Copy)]
pub struct Checkpoint {
    redeclared: usize,
    names: usize,
    levels: usize,
    exprs: usize,
    expr_epoch: u64,
}

impl ToKernel {
    const LOCAL_DENSE_LIMIT: usize = 1 << 20;

    pub fn new() -> ToKernel {
        ToKernel { local_gen: 1, ..ToKernel::default() }
    }

    #[inline]
    fn bump_local_gen(&mut self) {
        if !self.local_tail.0.is_empty() { self.local_tail = ExprPages::default(); }
        self.local_gen = self.local_gen.wrapping_add(1);
        if self.local_gen == 0 {
            self.local_dense.clear();
            self.local_gen = 1;
        } else if self.local_dense.len() > 65536 {
            self.local_dense.truncate(65536);
            self.local_dense.shrink_to(65536);
        }
    }

    /// Forget the declaration's own terms and levels, and the renames.
    pub fn reset(&mut self) {
        crate::shared::clear_map(&mut self.local_exprs);
        crate::shared::clear_map(&mut self.local_levels);
        crate::shared::clear_map(&mut self.rename);
        self.bump_local_gen();
        self.view_terms.clear();
    }
    /// Declare `from` as `to` from now on. Terms converted before keep their handles.
    pub fn rename(&mut self, from: Name, to: Name) {
        self.rename.insert(from, to);
        self.local_exprs.clear();
        self.bump_local_gen();
        self.view_terms.clear();
    }

    pub fn checkpoint(&self) -> Checkpoint {
        Checkpoint {
            redeclared: self.redeclared.len(),
            names: self.name_log.len(),
            levels: self.level_log.len(),
            exprs: self.expr_log.len(),
            expr_epoch: self.expr_epoch,
        }
    }
    /// Drop what was memoized since `cp`, whose kernel handles a rollback of the input to the matching checkpoint
    /// invalidates, and the declaration's own.
    pub fn rollback(&mut self, cp: Checkpoint) {
        self.redeclared.truncate(cp.redeclared);
        for n in self.name_log.drain(cp.names..) {
            self.names.remove(&n);
        }
        for l in self.level_log.drain(cp.levels..) {
            self.levels.remove(&l);
        }
        if self.expr_epoch == cp.expr_epoch {
            for e in self.expr_log.drain(cp.exprs..) {
                self.exprs.remove(e);
            }
        } else {
            self.exprs = ExprMemo::default();
            self.expr_log.clear();
            self.expr_epoch += 1;
        }
        self.reset();
    }

    pub fn name(&mut self, st: &Store, k: &mut Input, n: Name) -> kt::Name {
        if n == Name::ANON {
            return 0;
        }
        if let Some(&h) = self.names.get(&n) {
            return h;
        }
        let pre = self.name(st, k, st.names.prefix(n));
        let h = match st.names.part(n) {
            Part::Str(s) => k.str_name(pre, st.names.sym_str(s)),
            Part::Num(i) => k.num_name(pre, i.into()),
        };
        self.names.insert(n, h);
        self.name_log.push(n);
        h
    }

    pub fn level(&mut self, st: &Store, k: &mut Input, l: Level) -> kt::Level {
        let lasting = st.lv.is_lasting(l);
        let memo = if lasting { &self.levels } else { &self.local_levels };
        if let Some(&h) = memo.get(&l) {
            return h;
        }
        let u = match st.lv.get(l) {
            LNode::Zero => Univ::Zero,
            LNode::Succ(a) => Univ::Succ(self.level(st, k, a)),
            LNode::Max(a, b) => Univ::Max(self.level(st, k, a), self.level(st, k, b)),
            LNode::IMax(a, b) => Univ::IMax(self.level(st, k, a), self.level(st, k, b)),
            LNode::Param(n) => Univ::Param(self.name(st, k, n)),
            LNode::MVar(_) => panic!("level metavariable in a term for the kernel"),
        };
        let h = k.level(u);
        if lasting {
            self.levels.insert(l, h);
            self.level_log.push(l);
        } else {
            self.local_levels.insert(l, h);
        }
        h
    }

    #[inline(always)]
    fn local_idx(st: &Store, e: Expr) -> Option<usize> {
        let base = st.ex.base_len();
        let off = e.0.checked_sub(base)? as usize;
        (off < crate::expr::LOCAL_CAP).then_some(off)
    }

    #[inline]
    fn get(&self, st: &Store, e: Expr) -> Option<kt::Expr> {
        if self.rename.is_empty() {
            if st.ex.is_lasting(e) {
                return self.exprs.get(e).or_else(|| {
                    if self.local_exprs.is_empty() { None } else { self.local_exprs.get(&e).copied() }
                });
            }
            if self.local_gen != 0 && self.local_base == st.ex.base_len() && let Some(idx) = Self::local_idx(st, e) {
                if idx >= Self::LOCAL_DENSE_LIMIT {
                    return self.local_tail.get(idx - Self::LOCAL_DENSE_LIMIT);
                }
                if let Some(&(g, h)) = self.local_dense.get(idx) && g == self.local_gen {
                    return Some(h);
                }
                return None;
            }
        }
        if self.local_exprs.is_empty() { None } else { self.local_exprs.get(&e).copied() }
    }
    #[inline]
    fn put(&mut self, st: &Store, e: Expr, h: kt::Expr) {
        if self.rename.is_empty() {
            if st.ex.is_lasting(e) && (self.view_terms.is_empty() || !self.view_terms.contains(&e)) {
                self.exprs.insert(e, h);
                self.expr_log.push(e);
                return;
            }
            if !st.ex.is_lasting(e) && let Some(idx) = Self::local_idx(st, e) {
                let base = st.ex.base_len();
                if self.local_gen == 0 || self.local_base != base {
                    self.bump_local_gen();
                    self.local_base = base;
                }
                if idx >= Self::LOCAL_DENSE_LIMIT {
                    self.local_tail.insert(idx - Self::LOCAL_DENSE_LIMIT, h);
                    return;
                }
                if idx >= self.local_dense.len() {
                    self.local_dense.resize(idx + 1, (0, 0));
                }
                self.local_dense[idx] = (self.local_gen, h);
                return;
            }
        }
        self.local_exprs.insert(e, h);
    }

    /// The kernel's constant of our `c` (renamed) in the module's view, and whether the view decides it.
    fn constant(&mut self, st: &Store, k: &mut Input, c: Name) -> (kt::Name, bool) {
        let h = self.name(st, k, self.rename.get(&c).copied().unwrap_or(c));
        (k.visible_constant(h), k.repeated(h))
    }

    pub fn expr(&mut self, st: &Store, k: &mut Input, e: Expr) -> kt::Expr {
        // Lasting terms resolved repeated names as the view did: another resolution converts them anew.
        if k.view_generation() != self.view {
            self.view = k.view_generation();
            self.exprs = ExprMemo::default();
            self.expr_log.clear();
            self.expr_epoch += 1;
            self.local_exprs.clear();
            self.bump_local_gen();
            self.view_terms.clear();
        }
        if let Some(h) = self.get(st, e) {
            return h;
        }
        self.expr_rec(st, k, e, 0).0
    }

    fn expr_rec(&mut self, st: &Store, k: &mut Input, e: Expr, depth: u32) -> (kt::Expr, bool) {
        if let Some(h) = self.get(st, e) {
            let v = !self.view_terms.is_empty() && self.view_terms.contains(&e);
            return (h, v);
        }
        if depth >= 256 {
            let h = self.expr_iter(st, k, e);
            let v = !self.view_terms.is_empty() && self.view_terms.contains(&e);
            return (h, v);
        }
        let mut view = false;
        let n = match st.get(e) {
            E::App(f, a) => {
                let (hf, vf) = self.expr_rec(st, k, f, depth + 1);
                let (ha, va) = self.expr_rec(st, k, a, depth + 1);
                view = vf | va;
                Node::App(hf, ha)
            }
            E::Lam(_, _, t, b) => {
                let (ht, vt) = self.expr_rec(st, k, t, depth + 1);
                let (hb, vb) = self.expr_rec(st, k, b, depth + 1);
                view = vt | vb;
                Node::Lam(ht, hb)
            }
            E::Pi(_, _, t, b) => {
                let (ht, vt) = self.expr_rec(st, k, t, depth + 1);
                let (hb, vb) = self.expr_rec(st, k, b, depth + 1);
                view = vt | vb;
                Node::Pi(ht, hb)
            }
            E::Let(_, t, v, b, _) => {
                let (ht, vt) = self.expr_rec(st, k, t, depth + 1);
                let (hv, vv) = self.expr_rec(st, k, v, depth + 1);
                let (hb, vb) = self.expr_rec(st, k, b, depth + 1);
                view = vt | vv | vb;
                Node::Let(ht, hv, hb)
            }
            E::MData(_, y) => {
                let (hy, vy) = self.expr_rec(st, k, y, depth + 1);
                if vy { self.view_terms.insert(e); }
                self.put(st, e, hy);
                return (hy, vy);
            }
            E::Proj(s, i, y) => {
                let (hy, vy) = self.expr_rec(st, k, y, depth + 1);
                let (s, repeated) = self.constant(st, k, s);
                view = vy | repeated;
                Node::Proj(s, i.small().expect("kernel input has in-range projection indices"), hy)
            }
            E::BVar(i) => Node::Bound(i),
            E::Sort(l) => Node::Sort(self.level(st, k, l)),
            E::Const(c, us) => {
                let (c, repeated) = self.constant(st, k, c);
                view = repeated;
                let lvls = st.lv.list_get(us);
                if lvls.is_empty() {
                    Node::Const(c, kt::universe_args(&[]))
                } else if lvls.len() == 1 {
                    let l0 = self.level(st, k, lvls[0]);
                    Node::Const(c, kt::universe_args(&[l0]))
                } else {
                    let mut k_us: smallvec::SmallVec<[kt::Level; 8]> = smallvec::SmallVec::with_capacity(lvls.len());
                    for &l in lvls {
                        k_us.push(self.level(st, k, l));
                    }
                    Node::Const(c, kt::universe_args(&k_us))
                }
            }
            E::Nat(n) => Node::Nat(std::sync::Arc::new(n.into())),
            E::BigNat(i) => Node::Nat(std::sync::Arc::new(st.ex.bignats[i as usize].clone())),
            E::Str(i) => Node::Str(std::sync::Arc::new(st.ex.strs[i as usize].to_string())),
            E::FVar(_) | E::MVar(_) => panic!("free or meta variable in a term for the kernel"),
        };
        let h = k.node(n);
        if view {
            self.view_terms.insert(e);
        }
        self.put(st, e, h);
        (h, view)
    }

    #[cold]
    #[inline(never)]
    fn expr_iter(&mut self, st: &Store, k: &mut Input, e: Expr) -> kt::Expr {
        // Children first, iteratively, to bound the native stack.
        let mut stack: smallvec::SmallVec<[(Expr, bool); 64]> = smallvec::smallvec![(e, false)];
        while let Some((x, done)) = stack.pop() {
            if !done && self.get(st, x).is_some() {
                continue;
            }
            let node = st.get(x);
            let mut view = false;
            let n = match node {
                E::App(f, a) => {
                    match (self.get(st, f), self.get(st, a)) {
                        (Some(hf), Some(ha)) => {
                            if !self.view_terms.is_empty() {
                                view = self.view_terms.contains(&f) || self.view_terms.contains(&a);
                            }
                            Node::App(hf, ha)
                        }
                        (hf, ha) => {
                            stack.push((x, true));
                            if hf.is_none() { stack.push((f, false)); }
                            if ha.is_none() { stack.push((a, false)); }
                            continue;
                        }
                    }
                }
                E::Lam(_, _, t, b) => {
                    match (self.get(st, t), self.get(st, b)) {
                        (Some(ht), Some(hb)) => {
                            if !self.view_terms.is_empty() {
                                view = self.view_terms.contains(&t) || self.view_terms.contains(&b);
                            }
                            Node::Lam(ht, hb)
                        }
                        (ht, hb) => {
                            stack.push((x, true));
                            if ht.is_none() { stack.push((t, false)); }
                            if hb.is_none() { stack.push((b, false)); }
                            continue;
                        }
                    }
                }
                E::Pi(_, _, t, b) => {
                    match (self.get(st, t), self.get(st, b)) {
                        (Some(ht), Some(hb)) => {
                            if !self.view_terms.is_empty() {
                                view = self.view_terms.contains(&t) || self.view_terms.contains(&b);
                            }
                            Node::Pi(ht, hb)
                        }
                        (ht, hb) => {
                            stack.push((x, true));
                            if ht.is_none() { stack.push((t, false)); }
                            if hb.is_none() { stack.push((b, false)); }
                            continue;
                        }
                    }
                }
                E::Let(_, t, v, b, _) => {
                    match (self.get(st, t), self.get(st, v), self.get(st, b)) {
                        (Some(ht), Some(hv), Some(hb)) => {
                            if !self.view_terms.is_empty() {
                                view = self.view_terms.contains(&t) || self.view_terms.contains(&v) || self.view_terms.contains(&b);
                            }
                            Node::Let(ht, hv, hb)
                        }
                        (ht, hv, hb) => {
                            stack.push((x, true));
                            if ht.is_none() { stack.push((t, false)); }
                            if hv.is_none() { stack.push((v, false)); }
                            if hb.is_none() { stack.push((b, false)); }
                            continue;
                        }
                    }
                }
                E::MData(_, y) => {
                    if let Some(hy) = self.get(st, y) {
                        self.put(st, x, hy);
                        continue;
                    }
                    stack.push((x, true));
                    stack.push((y, false));
                    continue;
                }
                E::Proj(s, i, y) => {
                    if let Some(hy) = self.get(st, y) {
                        if !self.view_terms.is_empty() {
                            view = self.view_terms.contains(&y);
                        }
                        let (s, repeated) = self.constant(st, k, s);
                        view |= repeated;
                        Node::Proj(s, i.small().expect("kernel input has in-range projection indices"), hy)
                    } else {
                        stack.push((x, true));
                        stack.push((y, false));
                        continue;
                    }
                }
                E::BVar(i) => Node::Bound(i),
                E::Sort(l) => Node::Sort(self.level(st, k, l)),
                E::Const(c, us) => {
                    let (c, repeated) = self.constant(st, k, c);
                    view |= repeated;
                    let lvls = st.lv.list_get(us);
                    let mut k_us: smallvec::SmallVec<[kt::Level; 8]> = smallvec::SmallVec::with_capacity(lvls.len());
                    for &l in lvls {
                        k_us.push(self.level(st, k, l));
                    }
                    Node::Const(c, kt::universe_args(&k_us))
                }
                E::Nat(n) => Node::Nat(std::sync::Arc::new(n.into())),
                E::BigNat(i) => Node::Nat(std::sync::Arc::new(st.ex.bignats[i as usize].clone())),
                E::Str(i) => Node::Str(std::sync::Arc::new(st.ex.strs[i as usize].to_string())),
                E::FVar(_) | E::MVar(_) => panic!("free or meta variable in a term for the kernel"),
            };
            let h = k.node(n);
            if view {
                self.view_terms.insert(x);
            }
            self.put(st, x, h);
        }
        self.get(st, e).expect("converted")
    }

    /// A mutual block's definitions: every member's signature first, so that the names the module's view declares
    /// them under (their copies, when other modules declare their names) are what the members' values name each
    /// other by.
    /// The declaration of the mutual block `members`. The kernel doesn't type-check the bodies of an unsafe or partial
    /// block, so each member must be a definition of the block's own safety: another one would count as checked.
    fn mutual_definitions(&mut self, st: &Store, k: &mut Input, members: &[&Const]) -> Result<Declaration, String> {
        let first = members.first().ok_or("invalid empty mutual definition")?;
        let safety = match first.kind {
            Kind::Def { .. } if first.unsafe_ => Safety::Unsafe,
            Kind::Def { partial: true, .. } => Safety::Partial,
            _ => return Err("invalid mutual definition, declaration is not tagged as unsafe/partial".into()),
        };
        if members.iter().any(|m| m.unsafe_ != first.unsafe_
            || !matches!(m.kind, Kind::Def { partial, .. } if m.unsafe_ || partial))
        {
            return Err("invalid mutual definition, declarations must have the same safety annotation".into());
        }
        let signatures: Vec<Signature> = members.iter().map(|m| self.signature(st, k, m)).collect();
        let defs = members.iter().zip(signatures).map(|(m, signature)| {
            let Kind::Def { value, hints, .. } = &m.kind else { unreachable!("a definition, as checked above") };
            MutualDefinition { signature, value: self.expr(st, k, *value), hints: kernel_hints(hints) }
        }).collect();
        Ok(Declaration::MutualDefinitions { defs, safety })
    }

    fn signature(&mut self, st: &Store, k: &mut Input, c: &Const) -> Signature {
        // The name the module's view declares it under: its own copy when other modules declare one of its name.
        let name = self.name(st, k, self.rename.get(&c.name).copied().unwrap_or(c.name));
        let name = k.declaration_name(name);
        let params = c.lparams.iter().map(|&p| self.name(st, k, p)).collect();
        Signature { name, params, ty: self.expr(st, k, c.ty) }
    }

    /// Declare the constants `cs` and check them, as one transaction of the kernel's input: all are added, or the
    /// input and the memos are back where they were. An error names the constant whose declaration the kernel
    /// refused.
    fn constants(&mut self, st: &Store, k: &mut Input, cs: &[&Const], mutual: Option<usize>) -> Result<(), String> {
        let cp = k.checkpoint().map_err(|e| self.input_error(e))?;
        let memo = self.checkpoint();
        // Committing finishes the checks: a typing failure found then has its structured exception too.
        let r = self.declare_batch(st, k, cs, mutual)
            .and_then(|()| k.commit_checkpoint(&cp).map_err(|e| self.check_error(st, k, e)));
        if r.is_err() {
            k.rollback(cp).expect("rollback to the checkpoint");
            self.rollback(memo);
        }
        r
    }

    /// Declare a prefix as usual, then submit the explicitly grouped suffix under a single kernel declaration.
    fn declare_batch(&mut self, st: &Store, k: &mut Input, cs: &[&Const], mutual: Option<usize>) -> Result<(), String> {
        let Some(count) = mutual else { return self.declare(st, k, cs) };
        let (prefix, block) = cs.split_at(cs.len().checked_sub(count).ok_or("missing mutual definitions in kernel batch")?);
        self.declare(st, k, prefix)?;
        let declaration = self.mutual_definitions(st, k, block)?;
        let had = self.had(st, k, block);
        k.declare(declaration).map_err(|e| self.check_error(st, k, e))?;
        self.confirm_all(st, k, block, had)
    }

    /// Declare the constants `cs` in order: an inductive type with its block (its types and constructors, by name
    /// among `cs`; the kernel makes the recursors), where its first type is; an unsafe definition with the unsafe
    /// definitions among `cs` not declared yet that its value reaches through them (Lean's mutual `unsafe` or
    /// `_unsafe_rec` clique, one `addDecl`) as one mutual block; a partial definition with the members of its block
    /// (`all`) among `cs` as one mutual block, as `addAndCompileUnsafe` adds them. Other definitions, theorems and
    /// opaques are declared as themselves alone.
    pub fn declare(&mut self, st: &Store, k: &mut Input, cs: &[&Const]) -> Result<(), String> {
        if let Some(c) = cs.iter().find(|c| st.ex.has_wide_projection(c.ty)
            || c.ready_value().is_some_and(|e| st.ex.has_wide_projection(e)))
        {
            return Err(format!("{}: invalid projection", st.names.display(c.name)));
        }
        let by_name: FxHashMap<Name, &Const> = cs.iter().map(|c| (c.name, *c)).collect();
        let mut done = rustc_hash::FxHashSet::default();
        // The constructors come with their types, wherever they are among `cs`.
        let mut apart = Vec::new();
        let mut with_types = rustc_hash::FxHashSet::default();
        for c in cs {
            if !done.insert(c.name) {
                continue;
            }
            // The constants the declaration `d` adds, each of which the kernel must then have as what it is here.
            let mut added: smallvec::SmallVec<[&Const; 4]> = smallvec::smallvec![*c];
            let d = match &c.kind {
                Kind::Axiom => Declaration::Axiom { signature: self.signature(st, k, c), unsafe_: c.unsafe_ },
                Kind::Def { value, hints, partial, .. } => {
                    let clique = if c.unsafe_ {
                        unsafe_clique(st, c, &by_name, &done)
                    } else if *partial {
                        partial_block(c, &by_name).into_iter().filter(|m| !done.contains(&m.name)).collect()
                    } else {
                        Vec::new()
                    };
                    if !clique.is_empty() || *partial {
                        let members: Vec<&Const> = std::iter::once(*c).chain(clique.iter().copied()).collect();
                        for m in &members {
                            done.insert(m.name);
                        }
                        let block = self.mutual_definitions(st, k, &members)?;
                        added = members.into();
                        block
                    } else {
                        let signature = self.signature(st, k, c);
                        let safety = if c.unsafe_ { Safety::Unsafe } else { Safety::Safe };
                        Declaration::Definition { signature, value: self.expr(st, k, *value), hints: kernel_hints(hints), safety }
                    }
                }
                Kind::Thm { value, .. } => Declaration::Theorem { signature: self.signature(st, k, c), value: self.expr(st, k, value.expect_ready()) },
                Kind::Opaque { value, .. } => {
                    Declaration::Opaque { signature: self.signature(st, k, c), value: self.expr(st, k, *value), unsafe_: c.unsafe_ }
                }
                Kind::Quot(q) => {
                    let kind = [QuotientKind::Type, QuotientKind::Constructor, QuotientKind::Lift, QuotientKind::Induction][*q as usize];
                    Declaration::Quotient { signature: self.signature(st, k, c), kind }
                }
                Kind::Induct { all, .. } | Kind::Rec { all, .. } => {
                    added.clear();
                    let missing = |x: &Name| format!("{}: its inductive block has no {}", st.names.display(c.name), st.names.display(*x));
                    let mut params = 0;
                    let mut types = Vec::new();
                    // The types first: the view names them before the constructors' types refer to them.
                    let mut formers = Vec::new();
                    for x in all {
                        let t = *by_name.get(x).ok_or_else(|| missing(x))?;
                        let Kind::Induct { nparams, nindices, ctors, .. } = &t.kind else { return Err(missing(x)) };
                        params = *nparams;
                        formers.push((t, *nindices, ctors, self.signature(st, k, t)));
                    }
                    for (t, indices, ctors, signature) in formers {
                        added.push(t);
                        let mut constructors = Vec::new();
                        for x in ctors {
                            let ctor = *by_name.get(x).ok_or_else(|| missing(x))?;
                            let Kind::Ctor { nfields, .. } = ctor.kind else { return Err(missing(x)) };
                            constructors.push(Constructor { signature: self.signature(st, k, ctor), fields: nfields, unsafe_: ctor.unsafe_ });
                            added.push(ctor);
                            with_types.insert(*x);
                        }
                        types.push(Inductive { signature, indices, constructors, unsafe_: t.unsafe_ });
                    }
                    // The kernel makes the block's recursors itself.
                    added.extend(cs.iter().copied().filter(|r| matches!(&r.kind, Kind::Rec { all: a, .. } if a == all)));
                    done.extend(added.iter().map(|c| c.name));
                    Declaration::Inductive(InductiveBlock { params, types })
                }
                Kind::Ctor { .. } => {
                    apart.push(*c);
                    continue;
                }
            };
            let had = self.had(st, k, &added);
            if let Err(e) = k.declare(d) {
                let message = self.check_error(st, k, e);
                if matches!(self.diagnostic, Some(Diagnostic::Internal)) { return Err(message); }
                return Err(format!("{}: {message}", st.names.display(c.name)));
            }
            self.confirm_all(st, k, &added, had)?;
        }
        match apart.into_iter().find(|c| !with_types.contains(&c.name)) {
            Some(c) => Err(format!("{}: a constructor without its inductive type", st.names.display(c.name))),
            None => Ok(()),
        }
    }

    /// Whether the kernel has a declaration of the name of one of `added`, the constants of a declaration to submit: if it
    /// takes the declaration, that is an identical one, and it installs nothing.
    fn had(&mut self, st: &Store, k: &mut Input, added: &[&Const]) -> bool {
        added.first().is_some_and(|c| {
            let name = self.name(st, k, self.rename.get(&c.name).copied().unwrap_or(c.name));
            k.declared(name)
        })
    }

    /// [`Self::confirm`] of the constants of a declaration the kernel took, which it `had` already or not.
    fn confirm_all(&mut self, st: &Store, k: &mut Input, added: &[&Const], had: bool) -> Result<(), String> {
        if had { self.redeclared.extend(added.iter().map(|c| worker::wire_name(&st.names, c.name))); }
        added.iter().try_for_each(|c| self.confirm(st, k, c))
    }

    /// Whether the kernel has the constant `c`, just declared, as what it is here. It takes the kind and safety of a
    /// declaration as given: others are a failure of ours, which gives no verdict. What it makes itself must be what `c`
    /// says of it: a constructor's parameters, and a recursor with its type and rules.
    fn confirm(&mut self, st: &Store, k: &mut Input, c: &Const) -> Result<(), String> {
        use leap_kernel::env::Kind as K;
        let name = self.constant(st, k, c.name).0;
        let partial = matches!(c.kind, Kind::Def { partial: true, .. });
        let made = match k.get_decl(name) {
            Ok(d) if d.unsafe_ == c.unsafe_ && d.partial == partial => match (&c.kind, &d.kind) {
                (Kind::Axiom, K::Axiom) | (Kind::Def { .. }, K::Definition { .. }) | (Kind::Thm { .. } | Kind::Opaque { .. }, K::Opaque)
                    | (Kind::Quot(_), K::Quot(_)) => return Ok(()),
                (Kind::Induct { nparams, nindices, .. }, K::Inductive { params, indices, .. }) =>
                    Some((*nparams as usize, *nindices as usize) == (*params, *indices)),
                (Kind::Ctor { nparams, nfields, .. }, K::Constructor { params, fields, .. }) =>
                    Some((*nparams as usize, *nfields as usize) == (*params, *fields)),
                (Kind::Rec { nparams, nindices, nmotives, nminors, rules, k: k_, .. }, K::Recursor { params, indices, motives, minors, rules: made, k: made_k, .. }) => {
                    let counts = [*nparams, *nindices, *nmotives, *nminors].map(|n| n as usize) == [*params, *indices, *motives, *minors];
                    let mut same = counts && k_ == made_k && rules.len() == made.len() && c.lparams.len() == d.params.len();
                    if same {
                        let (params, ty) = (d.params.clone(), d.ty);
                        let made: Vec<_> = made.iter().map(|r| (r.ctor, r.nfields, r.rhs)).collect();
                        same = c.lparams.iter().zip(params).all(|(&p, made)| self.name(st, k, p) == made);
                        let mut terms = vec![(self.expr(st, k, c.ty), ty)];
                        for (rule, (ctor, nfields, rhs)) in rules.iter().zip(made) {
                            same &= self.constant(st, k, rule.ctor).0 == ctor && rule.nfields as usize == nfields;
                            terms.push((self.expr(st, k, rule.rhs), rhs));
                        }
                        same = same && same_terms(k, terms);
                    }
                    Some(same)
                }
                _ => None,
            },
            _ => None,
        };
        match made {
            Some(true) => Ok(()),
            Some(false) => Err(format!("{}: the kernel makes another one of its inductive type", st.names.display(c.name))),
            None => {
                self.diagnostic = Some(Diagnostic::Internal);
                Err(format!("unexpected internal error: the kernel has {} as another declaration than it was given", st.names.display(c.name)))
            }
        }
    }

    /// An internal failure gives no verdict on the input. Preserve that distinction
    /// before extracting the exception, which can be Other in either case.
    fn input_error(&mut self, e: leap_kernel::error::Error) -> String {
        if let Some(message) = internal_message(&e) {
            self.diagnostic = Some(Diagnostic::Internal);
            message
        } else {
            e.to_string()
        }
    }

    fn check_error(&mut self, st: &Store, k: &Input, e: leap_kernel::error::Error) -> String {
        if !matches!(e, leap_kernel::error::Error::Internal(_)) {
            self.diagnostic = Some(Diagnostic::Refused(self.report_of(st, k, &e)));
        }
        self.input_error(e)
    }

    /// The report of the kernel's refusal `e`, made before its input rolls back: a binder the kernel's terms
    /// share with ours has our binder name and kind.
    fn report_of(&self, st: &Store, k: &Input, e: &leap_kernel::error::Error) -> report::Report {
        let mut ours: FxHashMap<kt::Expr, Expr> = FxHashMap::default();
        for (&x, &h) in &self.local_exprs {
            ours.entry(h).or_insert(x);
        }
        if self.local_gen != 0 {
            self.local_tail.record_binders(self.local_base + Self::LOCAL_DENSE_LIMIT as u32, &mut ours);
            for (idx, &(g, h)) in self.local_dense.iter().enumerate() {
                if g == self.local_gen {
                    ours.entry(h).or_insert(Expr(self.local_base + idx as u32));
                }
            }
        }
        self.exprs.base_pages.record_binders(0, &mut ours);
        self.exprs.persist_pages.record_binders(crate::expr::PERSIST_BASE, &mut ours);
        let binders = |h: kt::Expr| {
            let mut x = *ours.get(&h)?;
            while let E::MData(_, y) = st.get(x) {
                x = y;
            }
            let (n, bi) = match st.get(x) {
                E::Lam(n, bi, ..) | E::Pi(n, bi, ..) => (n, bi),
                E::Let(n, ..) => (n, crate::expr::BI::Default),
                _ => return None,
            };
            let parts = st.names.parts(n).into_iter().map(|p| match p {
                Part::Str(s) => report::Part::Str(st.names.sym_str(s).into()),
                Part::Num(i) => report::Part::Num(i),
            }).collect();
            let info = match bi {
                crate::expr::BI::Default => 0,
                crate::expr::BI::Implicit => 1,
                crate::expr::BI::StrictImplicit => 2,
                crate::expr::BI::Inst => 3,
            };
            Some((parts, info))
        };
        report::of_error(k, e, &binders)
    }

    /// The structured exception of the last declaration the kernel refused, once.
    pub fn take_report(&mut self) -> Option<report::Report> {
        match self.diagnostic.take() {
            Some(Diagnostic::Refused(report)) => Some(report),
            _ => None,
        }
    }
}

/// Whether the kernel's terms of each pair are the same one. Those of one input are mostly one handle, but an imported
/// term need not be the one the same nodes make here.
fn same_terms(k: &Input, mut pairs: Vec<(kt::Expr, kt::Expr)>) -> bool {
    let mut seen = rustc_hash::FxHashSet::default();
    let mut levels = Vec::new();
    while let Some((a, b)) = pairs.pop() {
        if a == b || !seen.insert((a, b)) { continue; }
        match (k.get_node(a), k.get_node(b)) {
            (Node::Bound(a), Node::Bound(b)) if a == b => {}
            (Node::Sort(a), Node::Sort(b)) => levels.push((a, b)),
            (Node::Const(a, us), Node::Const(b, vs)) if a == b && us.len() == vs.len() =>
                levels.extend(us.as_slice().iter().copied().zip(vs.as_slice().iter().copied())),
            (Node::App(a, b), Node::App(c, d)) | (Node::Lam(a, b), Node::Lam(c, d)) | (Node::Pi(a, b), Node::Pi(c, d)) => pairs.extend([(a, c), (b, d)]),
            (Node::Let(a, b, c), Node::Let(x, y, z)) => pairs.extend([(a, x), (b, y), (c, z)]),
            (Node::Proj(n, i, a), Node::Proj(m, j, b)) if (n, i) == (m, j) => pairs.push((a, b)),
            (Node::Nat(a), Node::Nat(b)) if a == b => {}
            (Node::Str(a), Node::Str(b)) if a == b => {}
            _ => return false,
        }
    }
    let mut seen = rustc_hash::FxHashSet::default();
    while let Some((a, b)) = levels.pop() {
        if a == b || !seen.insert((a, b)) { continue; }
        match (k.get_level(a), k.get_level(b)) {
            (Univ::Zero, Univ::Zero) => {}
            (Univ::Param(a), Univ::Param(b)) if a == b => {}
            (Univ::Succ(a), Univ::Succ(b)) => levels.push((a, b)),
            (Univ::Max(a, b), Univ::Max(c, d)) | (Univ::IMax(a, b), Univ::IMax(c, d)) => levels.extend([(a, c), (b, d)]),
            _ => return false,
        }
    }
    true
}

fn kernel_hints(h: &Hints) -> leap_kernel::env::Hints {
    match h {
        Hints::Opaque => leap_kernel::env::Hints::Opaque,
        Hints::Abbrev => leap_kernel::env::Hints::Abbrev,
        Hints::Regular(h) => leap_kernel::env::Hints::Regular(*h),
    }
}

/// The members of the partial definition `c`'s block among `by_name`, but for `c`: the partial definitions its `all`
/// names. A declaration's `all` is what a metaprogram wrote there. It may name any other declaration, and the members of
/// one block, whose bodies name each other, may have different ones.
fn partial_block<'a>(c: &Const, by_name: &FxHashMap<Name, &'a Const>) -> Vec<&'a Const> {
    c.all().iter().filter(|&&n| n != c.name).filter_map(|n| by_name.get(n).copied())
        .filter(|m| !m.unsafe_ && matches!(m.kind, Kind::Def { partial: true, .. })).collect()
}

/// The unsafe definitions among `by_name`, not `done` and other than `c`, that the unsafe definition `c`'s value
/// reaches through them, in order of discovery: the rest of its mutual clique.
fn unsafe_clique<'a>(st: &Store, c: &Const, by_name: &FxHashMap<Name, &'a Const>, done: &rustc_hash::FxHashSet<Name>) -> Vec<&'a Const> {
    let mut out: Vec<&Const> = Vec::new();
    let mut todo = vec![c];
    while let Some(x) = todo.pop() {
        let Kind::Def { value, .. } = &x.kind else { continue };
        let mut found = Vec::new();
        st.find_const(*value, &mut |n| {
            if let Some(&d) = by_name.get(&n)
                && d.unsafe_
                && matches!(d.kind, Kind::Def { .. })
                && n != c.name
                && !done.contains(&n)
                && !found.contains(&n)
            {
                found.push(n);
            }
            false
        });
        for n in found {
            if out.iter().all(|o| o.name != n) {
                let d = by_name[&n];
                out.push(d);
                todo.push(d);
            }
        }
    }
    out
}

/// What [`Kernel::query`] asks of its terms.
#[derive(Clone, Copy, Debug, serde::Serialize, serde::Deserialize)]
pub enum Op {
    /// Lean's `Kernel.whnf`, of one term.
    Whnf,
    /// Lean's `Kernel.isDefEq`, of two terms.
    IsDefEq,
    /// Lean's `Kernel.check`: one term inferred with full checking.
    Check,
}

impl Op {
    /// The number of terms the query takes.
    pub fn arity(self) -> usize {
        match self {
            Op::Whnf | Op::Check => 1,
            Op::IsDefEq => 2,
        }
    }
}

/// [`Kernel::query`]'s answer: a reduct closed over the query's local binders, whether the terms convert, or that the
/// term checked.
#[derive(Debug)]
pub enum Answer {
    Whnf(Expr),
    IsDefEq(bool),
    Checked,
}

/// Our names, levels and terms from the kernel's handles: names by their keys, levels and terms by their nodes. The
/// kernel's terms keep no binder names or kinds: binders come back anonymous and explicit.
#[derive(Default)]
pub struct FromKernel {
    names: FxHashMap<kt::Name, Name>,
    levels: FxHashMap<kt::Level, Level>,
    exprs: FxHashMap<kt::Expr, Expr>,
}

impl FromKernel {
    pub fn name(&mut self, st: &mut Store, k: &mut Input, n: kt::Name) -> Name {
        if let Some(&x) = self.names.get(&n) {
            return x;
        }
        // A copy of a repeated name, or a name made from one (`T'.rec`), reads back as the name it displays.
        let d = k.display_name(n);
        if d != n {
            let x = self.name(st, k, d);
            self.names.insert(n, x);
            return x;
        }
        let x = match k.name_key(n).clone() {
            leap_kernel::env::NameKey::Root => Name::ANON,
            leap_kernel::env::NameKey::Str(p, s) => {
                let p = self.name(st, k, p);
                st.names.str(p, &s)
            }
            leap_kernel::env::NameKey::Num(p, i) => {
                let p = self.name(st, k, p);
                st.names.num(p, num_traits::ToPrimitive::to_u64(&i).expect("a name component within u64"))
            }
        };
        self.names.insert(n, x);
        x
    }

    pub fn level(&mut self, st: &mut Store, k: &mut Input, l: kt::Level) -> Level {
        if let Some(&x) = self.levels.get(&l) {
            return x;
        }
        let lv = k.get_level(l);
        let x = match lv {
            Univ::Zero => crate::level::LevelStore::ZERO,
            Univ::Succ(a) => {
                let a = self.level(st, k, a);
                st.lv.succ(a)
            }
            Univ::Max(a, b) => {
                let (a, b) = (self.level(st, k, a), self.level(st, k, b));
                st.lv.max_raw(a, b)
            }
            Univ::IMax(a, b) => {
                let (a, b) = (self.level(st, k, a), self.level(st, k, b));
                st.lv.imax_raw(a, b)
            }
            Univ::Param(n) => {
                let n = self.name(st, k, n);
                st.lv.param(n)
            }
        };
        self.levels.insert(l, x);
        x
    }

    pub fn expr(&mut self, st: &mut Store, k: &mut Input, e: kt::Expr) -> Expr {
        // Children first, iteratively, to bound the native stack.
        let mut stack = vec![(e, false)];
        while let Some((x, done)) = stack.pop() {
            if self.exprs.contains_key(&x) {
                continue;
            }
            let node = k.get_node(x);
            let kids: Vec<kt::Expr> = match &node {
                Node::App(f, a) | Node::Lam(f, a) | Node::Pi(f, a) => vec![*f, *a],
                Node::Let(t, v, b) => vec![*t, *v, *b],
                Node::Proj(_, _, y) => vec![*y],
                _ => vec![],
            };
            if !done && kids.iter().any(|c| !self.exprs.contains_key(c)) {
                stack.push((x, true));
                stack.extend(kids.iter().filter(|c| !self.exprs.contains_key(c)).map(|&c| (c, false)));
                continue;
            }
            let at = |c: &kt::Expr| self.exprs[c];
            let r = match node {
                Node::Bound(i) => st.bvar(i),
                Node::Sort(l) => {
                    let l = self.level(st, k, l);
                    st.sort(l)
                }
                Node::Const(n, us) => {
                    let n = self.name(st, k, n);
                    let us: Vec<Level> = us.as_slice().iter().map(|&l| self.level(st, k, l)).collect();
                    st.cnst(n, &us)
                }
                Node::App(f, a) => st.app(at(&f), at(&a)),
                Node::Lam(t, b) => st.lam(Name::ANON, crate::expr::BI::Default, at(&t), at(&b)),
                Node::Pi(t, b) => st.pi(Name::ANON, crate::expr::BI::Default, at(&t), at(&b)),
                Node::Let(t, v, b) => st.mk(E::Let(Name::ANON, at(&t), at(&v), at(&b), false)),
                Node::Proj(s, i, y) => {
                    let y = at(&y);
                    let s = self.name(st, k, s);
                    st.proj(s, i, y)
                }
                Node::Nat(n) => match num_traits::ToPrimitive::to_u64(&*n) {
                    Some(n) => st.nat_lit(n),
                    None => {
                        let i = st.ex.bignats.intern((*n).clone());
                        st.mk(E::BigNat(i))
                    }
                },
                Node::Str(s) => {
                    let i = st.ex.strs.intern(s.as_str().into());
                    st.mk(E::Str(i))
                }
                Node::Free(_) => unreachable!("no free variables in the kernel's recursors"),
            };
            self.exprs.insert(x, r);
        }
        self.exprs[&e]
    }
}

/// The names and binder kinds of `ty`'s first `n` binders.
fn binders(st: &Store, mut ty: Expr, n: usize) -> Vec<(Name, crate::expr::BI)> {
    let mut out = Vec::new();
    while out.len() < n {
        let E::Pi(x, bi, _, b) = st.get(skip_mdata(st, ty)) else { break };
        out.push((x, bi));
        ty = b;
    }
    out
}

/// `e` with its first `names.len()` binders (`Π`s, or `λ`s when `lam`) named and kinded as `names` says, the domain
/// of the `i`-th without its type annotations (Lean's kernel makes each such local with `consume_type_annotations`)
/// and rewritten by `inner(i, domain)`. `body` rewrites the term under those binders.
fn name_binders(
    st: &mut Store,
    e: Expr,
    lam: bool,
    names: &[(Name, crate::expr::BI)],
    inner: &mut dyn FnMut(&mut Store, usize, Expr) -> Expr,
    body: impl FnOnce(&mut Store, Expr) -> Expr,
) -> Expr {
    let mut doms = Vec::new();
    let mut cur = e;
    for _ in names {
        match st.get(cur) {
            E::Pi(_, _, t, b) | E::Lam(_, _, t, b) => {
                doms.push(t);
                cur = b;
            }
            _ => break,
        }
    }
    cur = body(st, cur);
    for i in (0..doms.len()).rev() {
        let d = consume_annotations(st, doms[i]);
        let t = inner(st, i, d);
        let (x, bi) = names[i];
        cur = if lam { st.lam(x, bi, t, cur) } else { st.pi(x, bi, t, cur) };
    }
    cur
}

/// Lean's `infer_implicit(e, strict)`: an explicit binder made implicit when its variable occurs in the domain of a
/// later explicit binder, or of a later implicit one that does.
fn infer_implicit(st: &mut Store, e: Expr) -> Expr {
    use crate::expr::BI;
    let E::Pi(x, bi, t, b) = st.get(e) else { return e };
    let nb = infer_implicit(st, b);
    let bi = if bi == BI::Default && in_domain(st, nb, 0) { BI::Implicit } else { bi };
    st.pi(x, bi, t, nb)
}

fn in_domain(st: &Store, b: Expr, v: u32) -> bool {
    let E::Pi(_, bi, t, body) = st.get(b) else { return false };
    if st.has_loose_bvar(t, v) && (bi == crate::expr::BI::Default || in_domain(st, body, 0)) {
        return true;
    }
    in_domain(st, body, v + 1)
}

/// The domains of `ty`'s first `n` binders.
fn domains(st: &Store, mut ty: Expr, n: usize) -> Vec<Expr> {
    let mut out = Vec::new();
    while out.len() < n {
        let E::Pi(_, _, t, b) = st.get(skip_mdata(st, ty)) else { break };
        out.push(t);
        ty = b;
    }
    out
}

fn skip_mdata(st: &Store, mut e: Expr) -> Expr {
    while let E::MData(_, body) = st.get(e) {
        e = body;
    }
    e
}

/// Lean's `Expr.consumeTypeAnnotations`: `optParam α v`, `autoParam α t`, `outParam α` and `semiOutParam α` as `α`.
fn consume_annotations(st: &Store, mut e: Expr) -> Expr {
    loop {
        e = skip_mdata(st, e);
        let (f, args) = st.app_args(e);
        let Some(h) = st.const_name(f) else { return e };
        let h = st.names.display(h).to_string();
        e = match (h.as_str(), args.len()) {
            ("optParam" | "autoParam", 2) | ("outParam" | "semiOutParam", 1) => args[0],
            _ => return e,
        };
    }
}

/// Unwrap one top-level `optParam`, `autoParam`, `outParam`, or `semiOutParam` application (ignoring
/// metadata on the outer application itself, without stripping metadata on the inner type).
fn strip_one_annotation(st: &Store, e: Expr) -> Option<Expr> {
    let inner = skip_mdata(st, e);
    let (f, args) = st.app_args(inner);
    let h = st.const_name(f)?;
    if !st.names.prefix(h).is_anon() {
        return None;
    }
    match (st.names.last_str(h)?, args.len()) {
        ("optParam" | "autoParam", 2) | ("outParam" | "semiOutParam", 1) => Some(args[0]),
        _ => None,
    }
}

/// `t` with the binder names, kinds, and metadata of `s` where the two have the same shape (the same term but for
/// binder names/kinds, metadata, and the type annotations of `s` the kernel consumes).
fn copy_names(st: &mut Store, t: Expr, s: Expr) -> Expr {
    copy_names_checked(st, t, s).0
}

fn copy_names_checked(st: &mut Store, t: Expr, mut s: Expr) -> (Expr, bool) {
    if strip_one_annotation(st, t).is_none() {
        while let Some(inner) = strip_one_annotation(st, s) {
            s = inner;
        }
    }
    if let E::MData(kv_t, inner_t) = st.get(t) {
        let s_next = match st.get(s) {
            E::MData(kv_s, inner_s) if kv_s == kv_t => inner_s,
            _ => s,
        };
        let (out, ok) = copy_names_checked(st, inner_t, s_next);
        return (st.mdata(kv_t, out), ok);
    }
    let mut mdata = smallvec::SmallVec::<[crate::expr::KV; 2]>::new();
    while let E::MData(kv, body) = st.get(s) {
        mdata.push(kv);
        s = body;
    }
    let (mut out, matched) = match (st.get(t), st.get(s)) {
        (E::Pi(_, _, a, b), E::Pi(x, bi, c, d)) => {
            let (a, ok_a) = copy_names_checked(st, a, c);
            let (b, ok_b) = copy_names_checked(st, b, d);
            (st.pi(x, bi, a, b), ok_a && ok_b)
        }
        (E::Lam(_, _, a, b), E::Lam(x, bi, c, d)) => {
            let (a, ok_a) = copy_names_checked(st, a, c);
            let (b, ok_b) = copy_names_checked(st, b, d);
            (st.lam(x, bi, a, b), ok_a && ok_b)
        }
        (E::Let(_, a, v, b, _), E::Let(x, c, w, d, nondep)) => {
            let (a, ok_a) = copy_names_checked(st, a, c);
            let (v, ok_v) = copy_names_checked(st, v, w);
            let (b, ok_b) = copy_names_checked(st, b, d);
            (st.mk(E::Let(x, a, v, b, nondep)), ok_a && ok_v && ok_b)
        }
        (E::App(f, a), E::App(g, c)) => {
            let (f, ok_f) = copy_names_checked(st, f, g);
            let (a, ok_a) = copy_names_checked(st, a, c);
            (st.app(f, a), ok_f && ok_a)
        }
        (E::Proj(n, i, a), E::Proj(m, j, b)) if n == m && i == j => {
            let (a, ok_a) = copy_names_checked(st, a, b);
            (st.mk(E::Proj(n, i, a)), ok_a)
        }
        (E::BVar(_), E::BVar(_)) | (E::Sort(_), E::Sort(_)) => (t, true),
        (E::Const(n, _), E::Const(m, _)) if n == m => (t, true),
        (x, y) if st.same_leaf(x, y) => (t, true),
        _ => (t, false),
    };
    if matched {
        for &kv in mdata.iter().rev() {
            out = st.mdata(kv, out);
        }
    }
    (out, matched)
}

/// Restore names in the indices of `head prefix... indices... major`, using the indices at the end of the source
/// inductive application. The generated indices are under the recursor's extra binders.
fn copy_index_names(st: &mut Store, e: Expr, source: Expr, prefix: usize) -> Expr {
    let nargs = st.app_nargs(e);
    if nargs <= prefix + 1 {
        return e;
    }
    let source = skip_mdata(st, source);
    let (head, mut args) = st.app_args(e);
    let (source_head, source_args) = st.app_args(source);
    if !matches!(st.get(source_head), E::Const(..)) {
        return e;
    }
    let indices = &mut args[prefix..nargs - 1];
    let Some(start) = source_args.len().checked_sub(indices.len()) else { return e };
    for (index, &src) in indices.iter_mut().zip(&source_args[start..]) {
        *index = copy_names(st, *index, src);
    }
    st.apps(head, &args)
}

/// Copy names in the parameters of an applied type or constructor. The remaining arguments belong to its indices or
/// fields.
fn copy_parameter_names(st: &mut Store, e: Expr, params: &[Expr]) -> Expr {
    if params.is_empty() {
        return e;
    }
    let (head, mut args) = st.app_args(e);
    for (arg, &source) in args.iter_mut().zip(params) {
        *arg = copy_names(st, *arg, source);
    }
    st.apps(head, &args)
}

/// A minor premise as Lean's kernel names it: its constructor's name with the type's prefix removed, and the fields,
/// with an `_ih` hypothesis after them for each field into the block.
struct Minor {
    name: Name,
    /// The fields' names and kinds, and their domains in the constructor's type.
    fields: Vec<ConstructorField>,
    /// The constructor's result after its parameter and field binders.
    result: Expr,
}

struct ConstructorField {
    binder: (Name, crate::expr::BI),
    domain: Expr,
    /// The field's named telescope, reduced for a recursive argument's induction hypothesis.
    recursive_type: Expr,
}

impl Minor {
    /// Binder names from the constructor `name` of `induct`, whose type `ty` has `nparams` leading parameters.
    fn of(st: &mut Store, name: Name, mut ty: Expr, nparams: usize, nfields: usize, induct: Name) -> Minor {
        let mut fields = Vec::new();
        for i in 0..nparams + nfields {
            let E::Pi(x, bi, domain, body) = st.get(skip_mdata(st, ty)) else { break };
            if i >= nparams {
                fields.push(ConstructorField { binder: (x, bi), domain, recursive_type: domain });
            }
            ty = body;
        }
        let name = st.names.strip_prefix(induct, name).unwrap_or(name);
        Minor { name, fields, result: skip_mdata(st, ty) }
    }

    /// The recursive fields in the order of their hypotheses in the kernel's minor premise. Each hypothesis has
    /// type `∀ xs, motive … (field xs)`, with `field` under the earlier hypotheses as well as `xs`.
    fn recursive_fields(&self, st: &Store, mut dom: Expr) -> Vec<usize> {
        let nf = self.fields.len();
        for _ in 0..nf {
            let E::Pi(_, _, _, body) = st.get(dom) else { return Vec::new() };
            dom = body;
        }
        let mut recursive = Vec::new();
        while let E::Pi(_, _, mut ih, body) = st.get(dom) {
            let mut depth = recursive.len();
            while let E::Pi(_, _, _, result) = st.get(ih) {
                ih = result;
                depth += 1;
            }
            let E::App(_, major) = st.get(ih) else { break };
            let E::BVar(field) = st.get(st.app_fn(major)) else { break };
            let Some(field) = (field as usize).checked_sub(depth).filter(|&field| field < nf) else { break };
            recursive.push(nf - 1 - field);
            dom = body;
        }
        recursive
    }

    /// The minor premise's type `dom` (made by the kernel) with its binders named.
    fn name(&self, st: &mut Store, dom: Expr) -> Expr {
        let recursive = self.recursive_fields(st, dom);
        let mut names: Vec<(Name, crate::expr::BI)> = self.fields.iter().map(|f| f.binder).collect();
        for &j in &recursive {
            names.push((st.names.append_after(self.fields[j].binder.0, "_ih"), crate::expr::BI::Default));
        }
        let nf = self.fields.len();
        name_binders(st, dom, false, &names, &mut |st, i, d| {
            if i < nf {
                copy_names(st, d, self.fields[i].domain)
            } else {
                self.name_recursive_app(st, d, recursive[i - nf], false, 0)
            }
        }, |st, body| {
            let body = copy_index_names(st, body, self.result, 0);
            let E::App(motive, ctor) = st.get(body) else { return body };
            let nparams = st.app_nargs(ctor).saturating_sub(nf);
            if nparams == 0 {
                return body;
            }
            let (_, params) = st.app_args(self.result);
            let Some(params) = params.get(..nparams) else { return body };
            let ctor = copy_parameter_names(st, ctor, params);
            st.app(motive, ctor)
        })
    }

    /// The application of a motive or recursive call under a field's argument binders.
    fn name_recursive_app(&self, st: &mut Store, e: Expr, field: usize, lam: bool, prefix: usize) -> Expr {
        let mut result = self.fields[field].recursive_type;
        let mut names = Vec::new();
        let mut domains = Vec::new();
        while let E::Pi(x, bi, domain, body) = st.get(skip_mdata(st, result)) {
            names.push((x, bi));
            domains.push(domain);
            result = body;
        }
        name_binders(st, e, lam, &names, &mut |st, i, d| copy_names(st, d, domains[i]),
            |st, body| copy_index_names(st, body, result, prefix))
    }
}

/// Process-wide kernel rules for this build's compile-time `LEAN_VERSION`.
/// An unsupported version fails compilation here; when the kernel rules switch train adds per-version fields,
/// each arm selects its version's rule set.
pub const fn kernel_rules() -> leap_kernel::limits::Rules {
    match env!("LEAN_VERSION").as_bytes() {
        [b'4', b'.', b'3', b'6', b'.', ..] => leap_kernel::limits::Rules {},
        [b'4', b'.', b'3', b'7', b'.', ..] => leap_kernel::limits::Rules {},
        _ => panic!("unsupported LEAN_VERSION for kernel rules"),
    }
}

const _: leap_kernel::limits::Rules = kernel_rules();

/// Configure the verified kernel's process-wide rules once at startup, before any kernel TLS access.
/// Repeating the call with identical rules succeeds; any conflicting configuration is fatal.
pub fn configure_rules() {
    leap_kernel::limits::configure(kernel_rules()).expect("configure kernel rules");
}

fn next_input_gen() -> u64 {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

/// A leap-kernel input and every declaration it accepted, with the conversions between its handles and ours.
pub struct Kernel {
    input: Input,
    to: ToKernel,
    /// Monotonic generation identifying `input`; bumped whenever `input` is constructed or replaced
    /// so per-connection name interning caches (`AxiomNames`) never reuse handles across inputs.
    input_gen: u64,
}

impl Kernel {
    /// Wrap an existing kernel input with a fresh conversion memo and generation.
    pub(super) fn from_input(input: Input) -> Kernel {
        Kernel { input, to: ToKernel::new(), input_gen: next_input_gen() }
    }
    /// Replace `input`, clearing the conversion memo and bumping `input_gen`.
    pub(super) fn replace_input(&mut self, input: Input) {
        self.input = input;
        self.to = ToKernel::new();
        self.input_gen = next_input_gen();
    }
    /// Invalidate cached kernel name handles after any rollback that may discard interned names.
    pub(super) fn invalidate_handles(&mut self) {
        self.input_gen = next_input_gen();
    }
    /// A kernel without declarations.
    pub fn empty(threads: std::num::NonZeroUsize) -> Kernel {
        configure_rules();
        Self::from_input(Input::new(threads))
    }
    /// Declare the constants `cs` and check them, as one transaction (see [`ToKernel::constants`]).
    pub fn check(&mut self, st: &Store, cs: &[&Const]) -> Result<(), String> {
        let r = self.to.constants(st, &mut self.input, cs, None);
        self.to.reset();
        r
    }

    /// `check` with the checks it started finished: a refusal found while finishing them (a typing failure) has its
    /// structured exception for `take_report` too, made while the translation still knows the declarations.
    pub fn check_finished(&mut self, st: &Store, cs: &[&Const]) -> Result<(), String> {
        self.check_finished_batch(st, cs, None)
    }

    fn check_finished_batch(&mut self, st: &Store, cs: &[&Const], mutual: Option<usize>) -> Result<(), String> {
        let r = self.to.constants(st, &mut self.input, cs, mutual)
            .and_then(|()| self.input.flush().map_err(|e| self.to.check_error(st, &self.input, e)));
        self.to.reset();
        r
    }

    /// The structured exception of the last declaration the kernel refused, once.
    pub fn take_report(&mut self) -> Option<report::Report> {
        self.to.take_report()
    }

    #[cfg(test)]
    pub fn refused(&self) -> bool { matches!(&self.to.diagnostic, Some(Diagnostic::Refused(report)) if !report.gave_up()) }

    /// Lean's `Kernel.whnf`, `Kernel.isDefEq` or `Kernel.check` (`op`) on `queries`, closed terms whose first `nlocals`
    /// λ/let binders stand for the local context, with universe parameters `params` and the auxiliary constants
    /// `aux` declared under fresh names and checked, in a transaction rolled back either way. A reduct comes back
    /// closed over the same binders as λs, naming the auxiliary constants as `aux` does.
    pub fn query(&mut self, st: &mut Store, params: &[Name], aux: &[Const], queries: &[Expr], nlocals: usize, op: Op) -> Result<Answer, String> {
        if queries.iter().any(|&e| st.ex.has_wide_projection(e)) {
            return Err("invalid projection".into());
        }
        let cp = self.input.checkpoint().map_err(|e| self.to.input_error(e))?;
        let memo = self.to.checkpoint();
        let result = (|| {
            let mut fk = FromKernel::default();
            let prefix = st.names.of("_leap_kernel_check");
            let mut serial = self.input.name_count() as u64;
            for c in aux {
                let (name, key) = loop {
                    let name = st.names.num(prefix, serial);
                    serial += 1;
                    let key = self.to.name(st, &mut self.input, name);
                    if self.input.get_decl(key).is_err() { break (name, key) }
                };
                self.to.rename(c.name, name);
                fk.names.insert(key, c.name);
            }
            self.to.declare(st, &mut self.input, &aux.iter().collect::<Vec<_>>())?;
            let params: Vec<kt::Name> = params.iter().map(|&p| self.to.name(st, &mut self.input, p)).collect();
            let terms: Vec<kt::Expr> = queries.iter().map(|&q| self.to.expr(st, &mut self.input, q)).collect();
            let answer = match (op, terms.as_slice()) {
                (Op::Whnf, &[e]) => self.input.whnf_under(params, e, nlocals).map(|w| {
                    // Read back before the rollback invalidates the reduct's handles.
                    Answer::Whnf(fk.expr(st, &mut self.input, w))
                }),
                (Op::IsDefEq, &[a, b]) => self.input.is_def_eq_under(params, a, b, nlocals).map(Answer::IsDefEq),
                (Op::Check, &[e]) => self.input.infer_under(params, e, nlocals).map(|_| Answer::Checked),
                _ => return Err(format!("a kernel query of {} terms for {op:?}", terms.len())),
            };
            // A refusal has its structured exception for `take_report`, made before the rollback.
            answer.map_err(|e| self.to.check_error(st, &self.input, e))
        })();
        let back = self.input.rollback(cp).map_err(|e| e.to_string());
        self.to.rollback(memo);
        back.and(result)
    }

    /// Whether the kernel's environment has a constant named `n`.
    pub fn declared(&mut self, st: &Store, n: Name) -> bool {
        let h = self.to.name(st, &mut self.input, n);
        self.input.declared(h)
    }

    /// Declare the original inductive block and read its generated constants through the typed kernel API.
    pub fn inductive(&mut self, st: &mut Store, block: &[Const]) -> Result<Vec<Const>, String> {
        self.check(st, &block.iter().collect::<Vec<_>>())?;
        let types: Vec<_> = block.iter().filter(|c| matches!(c.kind, Kind::Induct { .. })).collect();
        let type_names: Vec<_> = types.iter().map(|t| t.name).collect();
        let mut fk = FromKernel::default();
        let mut out = Vec::new();
        let mut nested = 0;
        for t in &types {
            let h = self.to.name(st, &mut self.input, t.name);
            let h = self.input.visible_constant(h);
            let d = self.input.get_decl(h).map_err(|e| e.to_string())?;
            let leap_kernel::env::Kind::Inductive { recursive, reflexive, nested: n, .. } = d.kind else { unreachable!() };
            nested = n;
            let Kind::Induct { nparams, nindices, all, ctors, .. } = t.kind.clone() else { unreachable!() };
            let kind = Kind::Induct { nparams, nindices, all, ctors, is_rec: recursive, reflexive, nnested: n as u32 };
            out.push(Const { kind, ..(*t).clone() });
        }
        out.extend(block.iter().filter(|c| matches!(c.kind, Kind::Ctor { .. })).cloned());
        let mut recs: Vec<Name> = types.iter().map(|t| st.names.str(t.name, "rec")).collect();
        for i in 1..=nested {
            recs.push(st.names.str(types[0].name, &format!("rec_{i}")));
        }
        for rec in recs {
            let h = self.to.name(st, &mut self.input, rec);
            let h = self.input.visible_constant(h);
            let d = self.input.get_decl(h).map_err(|e| e.to_string())?.clone();
            let leap_kernel::env::Kind::Recursor { params, indices, motives, minors: nminors, rules, k, .. } = &d.kind else { unreachable!() };
            let ty = fk.expr(st, &mut self.input, d.ty);
            let mut rule_out = Vec::with_capacity(rules.len());
            for rule in rules {
                let ctor = fk.name(st, &mut self.input, rule.ctor);
                let rhs = fk.expr(st, &mut self.input, rule.rhs);
                rule_out.push(crate::env::RecRule { ctor, nfields: rule.nfields as u32, rhs });
            }
            let rules = rule_out;
            let lparams = d.params.iter().map(|&p| fk.name(st, &mut self.input, p)).collect();
            let kind = Kind::Rec {
                all: type_names.clone(),
                nparams: *params as u32,
                nindices: *indices as u32,
                nmotives: *motives as u32,
                nminors: *nminors as u32,
                rules,
                k: *k,
            };
            out.push(Const { name: rec, lparams, ty, kind, unsafe_: d.unsafe_ });
        }
        Ok(out)
    }
}

impl crate::meta::Meta {
    /// Stock's kernel opens the inductive former with whnf at every binder in mk_rec_infos.
    /// Keep the declaration's original type and expose the telescope only for naming generated terms.
    fn recursor_telescope(&mut self, ty: Expr) -> Result<Expr, String> {
        let mut body = ty;
        while let E::Pi(_, _, _, b) = self.st.get(skip_mdata(&self.st, body)) { body = b; }
        if matches!(self.st.get(skip_mdata(&self.st, body)), E::Sort(_)) { return Ok(ty); }
        self.reduced_telescope(ty)
    }

    fn reduced_telescope(&mut self, ty: Expr) -> Result<Expr, String> {
        let saved = self.lctx;
        let result = self.with_transparency(crate::meta::Transparency::All, |m| {
            let (xs, body) = m.forall_telescope_reducing(ty)?;
            let body = m.whnf(body)?;
            m.mk_forall(&xs, body)
        });
        self.lctx = saved;
        result.map_err(|ex| format!("opening a checked inductive telescope: {ex:?}"))
    }

    /// mk_rec_infos and mk_rec_rules reduce a recursive field in the context of the
    /// earlier constructor arguments before introducing that field's induction-hypothesis binders.
    fn recursor_minor(&mut self, ctor: Name, ty: Expr, nparams: usize, nfields: usize, family: Name, minor_ty: Expr, outer: Option<(Expr, usize)>) -> Result<Minor, String> {
        let mut minor = Minor::of(&mut self.st, ctor, ty, nparams, nfields, family);
        let recursive = minor.recursive_fields(&self.st, minor_ty);
        let Some(&last) = recursive.last() else { return Ok(minor) };
        let saved = self.lctx;
        // A specialized nested constructor still refers to the enclosing block's parameters.
        let result = (|| {
            let mut locals = match outer {
                Some((header, count)) => self.forall_bounded(header, count).map_err(|e| format!("{e:?}"))?,
                None => Vec::new(),
            };
            let mut ids: Vec<_> = locals.iter().map(|&x| self.fvar_id(x)).collect();
            let mut body = ty;
            let mut fields = recursive.into_iter().peekable();
            for i in 0..=nparams + last {
                let E::Pi(name, bi, dom, next) = self.st.get(skip_mdata(&self.st, body)) else {
                    return Err("checked recursive field outside constructor telescope".to_owned());
                };
                let dom = self.st.instantiate_rev(dom, &locals);
                if let Some(field) = fields.next_if(|&field| nparams + field == i) {
                    let source = self.reduced_telescope(dom)?;
                    minor.fields[field].recursive_type = self.st.abstract_fvars(source, &ids);
                }
                if i != nparams + last {
                    let x = self.push_local_raw(name, dom, None, bi);
                    ids.push(self.fvar_id(x));
                    locals.push(x);
                }
                body = next;
            }
            Ok(minor)
        })();
        self.lctx = saved;
        result
    }

    /// Restore the binder annotations the kernel erases, using the elaborated signatures in
    /// the current environment, including the original families underlying nested recursors.
    pub(crate) fn name_inductive_recursors(&mut self, checked: &mut [Const]) -> Result<(), String> {
        let start = checked.iter().position(|c| matches!(c.kind, Kind::Rec { .. })).expect("inductive recursor");
        let (block, recs) = checked.split_at_mut(start);
        // Stock's kernel declares the types and constructors before `mk_rec_infos`.
        let saved = self.enter_view(false);
        let result = self.with_provisional_consts(block, |m| m.restore_recursor_binders(block, recs));
        self.leave_view(saved);
        result
    }

    fn restore_recursor_binders(&mut self, block: &[Const], recs: &mut [Const]) -> Result<(), String> {
        let types: Vec<_> = block.iter().filter(|c| matches!(c.kind, Kind::Induct { .. })).collect();
        let headers: Vec<_> = types.iter().map(|t| self.recursor_telescope(t.ty)).collect::<Result<_, _>>()?;
        let by_name: FxHashMap<_, _> = block.iter().map(|c| (c.name, c)).collect();
        let Kind::Rec { nparams, nmotives, nminors, .. } = recs[0].kind else { unreachable!() };
        let nparams = nparams as usize;
        let start_minor = nparams + nmotives as usize;
        let rec_doms = domains(&self.st, recs[0].ty, start_minor + nminors as usize);
        let minor_doms = &rec_doms[start_minor..];
        let mut occurrences = nested_occurrences(&mut self.st, recs[0].ty, nparams, nmotives as usize, types.len(), &self.env);
        // The kernel builds minor premises in recursor order, one for each recursor rule. The rules retain
        // their constructor names even when a nested occurrence cannot be recovered from the motive type.
        let minor_names: Vec<Name> = recs.iter().flat_map(|rec| {
            let Kind::Rec { rules, .. } = &rec.kind else { unreachable!() };
            rules.iter().map(|rule| rule.ctor)
        }).map(|ctor| {
            let owner = by_name.get(&ctor).copied().or_else(|| self.env.get(&self.st, ctor)).and_then(|c| {
                let Kind::Ctor { induct, .. } = &c.kind else { return None };
                Some(*induct)
            }).unwrap_or_else(|| self.st.names.prefix(ctor));
            self.st.names.strip_prefix(owner, ctor).unwrap_or(ctor)
        }).collect();
        if minor_names.len() != nminors as usize {
            return Err("checked recursor rules do not match its minor premises".to_owned());
        }
        // The minor premises in the motives' order: each type's constructors, then each auxiliary type's, which are its
        // container's with the occurrence's parameters.
        let mut minors: Vec<Minor> = Vec::new();
        let mut minor_ranges: Vec<std::ops::Range<usize>> = Vec::new();
        let mut ctor_types = Vec::new();
        for t in &types {
            let Kind::Induct { ctors, .. } = &t.kind else { unreachable!() };
            let start = minors.len();
            for c in ctors {
                let ctor = by_name[c];
                let Kind::Ctor { nfields, .. } = ctor.kind else { unreachable!() };
                minors.push(self.recursor_minor(ctor.name, ctor.ty, nparams, nfields as usize, t.name, minor_doms[minors.len()], None)?);
                ctor_types.push((ctor.ty, nparams as u32));
            }
            minor_ranges.push(start..minors.len());
        }
        for occurrence in &mut occurrences {
            let start = minors.len();
            let Some(occurrence) = occurrence else {
                minor_ranges.push(start..start);
                continue;
            };
            // The same named arguments specialize the container's former and constructors, including their indices.
            occurrence.params = name_nested_params(&mut self.st, occurrence, &ctor_types);
            let source = self.recursor_telescope(occurrence.ty)?;
            let ty = self.st.instantiate_lparams(source, &occurrence.lparams, &occurrence.levels);
            occurrence.ty = instantiate_params(&mut self.st, ty, &occurrence.params);
            for &k in &occurrence.ctors {
                let Some(Const { ty, lparams, kind: Kind::Ctor { nfields, .. }, .. }) = self.env.get(&self.st, k).cloned() else { continue };
                let ty = self.st.instantiate_lparams(ty, &lparams, &occurrence.levels);
                let ty = instantiate_params(&mut self.st, ty, &occurrence.params);
                ctor_types.push((ty, 0));
                minors.push(self.recursor_minor(k, ty, 0, nfields as usize, occurrence.container, minor_doms[minors.len()], Some((headers[0], nparams)))?);
            }
            minor_ranges.push(start..minors.len());
        }
        for (i, rec) in recs.iter_mut().enumerate() {
            let Kind::Rec { nparams, nmotives, nminors, nindices, rules, .. } = &mut rec.kind else { unreachable!() };
            let (np, nm, nmin, ni) = (*nparams as usize, *nmotives as usize, *nminors as usize, *nindices as usize);
            let own = if let Some(&ty) = headers.get(i) {
                Some((ty, np, &[][..]))
            } else {
                occurrences.get(i - headers.len()).and_then(Option::as_ref).map(|o| (o.ty, 0, o.params.as_slice()))
            };
            rec.ty = name_recursor(&mut self.st, rec.ty, &headers, own, &minors, &minor_names, &occurrences, (np, nm, nmin, ni));
            for (j, rule) in rules.iter_mut().enumerate() {
                let minor = minor_ranges.get(i).and_then(|rg| rg.clone().nth(j));
                rule.rhs = name_rule(&mut self.st, rule.rhs, &headers, &minors, minor, &occurrences, (np, nm, nmin));
            }
        }
        Ok(())
    }
}

/// Find the occurrence that supplied an auxiliary's parameters. Compare in the context of the block's parameters,
/// erasing binders as the kernel does. A nested mutual group shares those arguments across its members.
fn name_nested_params(st: &mut Store, occurrence: &NestedOccurrence, ctors: &[(Expr, u32)]) -> Vec<Expr> {
    let expected = &occurrence.params;
    for &(ty, nparams) in ctors {
        let mut found = None;
        st.replace(ty, &mut |st, e, depth| {
            if found.is_some() {
                return Some(e);
            }
            let fields = depth.checked_sub(nparams)?;
            let (head, nargs) = st.app_head(e);
            let E::Const(container, levels) = st.get(head) else { return None };
            if !occurrence.family.contains(&container) || (nargs as usize) < expected.len()
                || st.lv.list_get(levels) != occurrence.levels.as_slice()
            {
                return None;
            }
            let (_, args) = st.app_args(e);
            let args = &args[..expected.len()];
            if args.iter().any(|&a| st.has_loose_bvar_below(a, fields)) {
                return None;
            }
            let params: Vec<_> = args.iter().map(|&a| st.lower_loose(a, 0, fields)).collect();
            if params.iter().zip(expected).all(|(&a, &b)| crate::meta::alpha_eq(st, a, b, &mut Default::default())) {
                found = Some(params);
            }
            None
        });
        if let Some(params) = found {
            return params;
        }
    }
    occurrence.params.clone()
}

/// A recursor's type `ty` (as the kernel made it) with its binders named and kinded as `mk_rec_infos` and
/// `infer_implicit` do: the parameters as the block's, `motive` (`motive_<i>` for several), the minor premises,
/// the recursor's type's indices, and the major premise `t`.
fn name_recursor(
    st: &mut Store,
    ty: Expr,
    types: &[Expr],
    own: Option<(Expr, usize, &[Expr])>,
    minors: &[Minor],
    minor_names: &[Name],
    occurrences: &[Option<NestedOccurrence>],
    (np, nm, nmin, ni): (usize, usize, usize, usize),
) -> Expr {
    use crate::expr::BI;
    let first = types[0];
    let mut names: Vec<(Name, BI)> = binders(st, first, np);
    let param_doms = domains(st, first, np);
    for i in 0..nm {
        let m = if nm == 1 { "motive".to_string() } else { format!("motive_{}", i + 1) };
        names.push((st.names.str(Name::ANON, &m), BI::Default));
    }
    for i in 0..nmin {
        names.push((minor_names[i], BI::Default));
    }
    let (idx_names, idx_doms) = match own {
        Some((t, tnp, _)) => (binders(st, t, tnp + ni).split_off(tnp), domains(st, t, tnp + ni).split_off(tnp)),
        None => (vec![(Name::ANON, BI::Default); ni], Vec::new()),
    };
    names.extend(idx_names);
    let major = st.names.str(Name::ANON, "t");
    names.push((major, BI::Default));
    let ty = name_binders(st, ty, false, &names, &mut |st, i, d| {
        if i < np {
            copy_names(st, d, param_doms[i])
        } else if i < np + nm {
            match types.get(i - np) {
                Some(t) => name_motive(st, d, *t, np, major, &[]),
                None => name_nested_motive(st, d, occurrences, i - np - types.len(), major),
            }
        } else if i < np + nm + nmin {
            match minors.get(i - np - nm) {
                Some(m) => m.name(st, d),
                None => d,
            }
        } else if i < np + nm + nmin + ni {
            idx_doms.get(i - np - nm - nmin).map_or(d, |&s| copy_names(st, d, s))
        } else {
            own.map_or(d, |(_, _, params)| copy_parameter_names(st, d, params))
        }
    }, |_, body| body);
    infer_implicit(st, ty)
}

/// A recursor rule's right-hand side `rhs` (as the kernel made it), its binders named as `mk_rec_rules` names them:
/// `λ params motives minors fields`, then the minor premise applied to the fields and to `λ xs, rec …` for each
/// recursive field, `xs` named as that field's binders.
fn name_rule(
    st: &mut Store,
    rhs: Expr,
    types: &[Expr],
    minors: &[Minor],
    minor: Option<usize>,
    occurrences: &[Option<NestedOccurrence>],
    (np, nm, nmin): (usize, usize, usize),
) -> Expr {
    use crate::expr::BI;
    let Some(minor_index) = minor else { return rhs };
    let minor = &minors[minor_index];
    let first = types[0];
    let mut names: Vec<(Name, BI)> = binders(st, first, np);
    let param_doms = domains(st, first, np);
    for i in 0..nm {
        let m = if nm == 1 { "motive".to_string() } else { format!("motive_{}", i + 1) };
        names.push((st.names.str(Name::ANON, &m), BI::Default));
    }
    for i in 0..nmin {
        names.push((minors.get(i).map_or(Name::ANON, |m| m.name), BI::Default));
    }
    names.extend(minor.fields.iter().map(|f| f.binder));
    let major = st.names.str(Name::ANON, "t");
    // The binders, then the body with its induction hypotheses' `λ xs` named.
    let mut doms = Vec::new();
    let mut cur = rhs;
    for _ in &names {
        let E::Lam(_, _, t, b) = st.get(cur) else { break };
        doms.push(t);
        cur = b;
    }
    let (f, args) = st.app_args(cur);
    let nf = minor.fields.len();
    let recursive = doms.get(np + nm + minor_index).map_or_else(Vec::new, |&dom| minor.recursive_fields(st, dom));
    let args: Vec<Expr> = (args.iter().enumerate())
        .map(|(j, &a)| match j.checked_sub(nf).and_then(|r| recursive.get(r)) {
            Some(&field) => minor.name_recursive_app(st, a, field, true, np + nm + nmin),
            None => a,
        })
        .collect();
    cur = st.apps(f, &args);
    for i in (0..doms.len()).rev() {
        let d = consume_annotations(st, doms[i]);
        let t = if i < np {
            copy_names(st, d, param_doms[i])
        } else if i < np + nm {
            match types.get(i - np) {
                Some(t) => name_motive(st, d, *t, np, major, &[]),
                None => name_nested_motive(st, d, occurrences, i - np - types.len(), major),
            }
        } else if i < np + nm + nmin {
            minors.get(i - np - nm).map_or(d, |m| m.name(st, d))
        } else {
            copy_names(st, d, minor.fields[i - np - nm - nmin].domain)
        };
        let (x, bi) = names[i];
        cur = st.lam(x, bi, t, cur);
    }
    cur
}

/// A motive's type `d`, `(indices) → (t : I params indices) → Sort u`, its indices named as its type's (`ty`'s) and
/// the major premise `major`.
fn name_motive(st: &mut Store, d: Expr, ty: Expr, np: usize, major: Name, params: &[Expr]) -> Expr {
    use crate::expr::BI;
    let n = binders(st, ty, usize::MAX).len() - np;
    let mut inner = binders(st, ty, np + n).split_off(np);
    let doms = domains(st, ty, np + n).split_off(np);
    inner.push((major, BI::Default));
    name_binders(st, d, false, &inner, &mut |st, j, d| {
        if j < doms.len() { copy_names(st, d, doms[j]) } else { copy_parameter_names(st, d, params) }
    }, |_, body| body)
}

struct NestedOccurrence {
    container: Name,
    family: Vec<Name>,
    ctors: Vec<Name>,
    ty: Expr,
    lparams: Vec<Name>,
    levels: Vec<Level>,
    /// Arguments in the context of the block's parameters.
    params: Vec<Expr>,
}

/// The nested occurrences that the motives of the recursor type `ty` after the block's `ntypes` own are about: each
/// container (`List` for `List T`), as `env` has it, with the occurrence's parameters. Each slot retains its index in the kernel
/// motive array.
fn nested_occurrences(st: &mut Store, mut ty: Expr, np: usize, nm: usize, ntypes: usize, env: &crate::env::Env) -> Vec<Option<NestedOccurrence>> {
    let mut out = Vec::new();
    for i in 0..np + nm {
        let E::Pi(_, _, d, b) = st.get(ty) else { break };
        ty = b;
        if i < np + ntypes {
            continue;
        }
        let mut m = d;
        let mut major = d;
        let mut binders = 0u32;
        while let E::Pi(_, _, a, b) = st.get(m) {
            major = a;
            m = b;
            binders += 1;
        }
        let (f, args) = st.app_args(major);
        let occurrence = (|| {
            let E::Const(container, levels) = st.get(f) else { return None };
            let Const { ty, lparams, kind: Kind::Induct { nparams, all, ctors, .. }, .. } = env.get(st, container)?.clone() else { return None };
            let args = args.get(..nparams as usize)?;
            // The major premise's domain is under earlier motives and this motive's indices.
            let extra = (i - np) as u32 + binders.checked_sub(1)?;
            if args.iter().any(|&a| st.has_loose_bvar_below(a, extra)) {
                return None;
            }
            let params = args.iter().map(|&a| st.lower_loose(a, 0, extra)).collect();
            let levels = st.lv.list_get(levels).to_vec();
            Some(NestedOccurrence { container, family: all, ctors, ty, lparams, levels, params })
        })();
        out.push(occurrence);
    }
    out
}

/// The motive `d` of a nested occurrence's auxiliary type, whose type is its container's with the parameters
/// instantiated (`instantiate_pi_params`): the indices named as the container's type names them, the major premise
/// `major`.
fn name_nested_motive(st: &mut Store, d: Expr, occurrences: &[Option<NestedOccurrence>], occurrence: usize, major: Name) -> Expr {
    occurrences.get(occurrence).and_then(Option::as_ref).map_or(d, |o| name_motive(st, d, o.ty, 0, major, &o.params))
}

fn instantiate_params(st: &mut Store, mut ty: Expr, params: &[Expr]) -> Expr {
    for &p in params {
        let E::Pi(_, _, _, body) = st.get(skip_mdata(st, ty)) else { break };
        ty = st.instantiate1(body, p);
    }
    ty
}

/// In a kernel query, a local stands for a metavariable that has no value. Stock's kernel computes past a metavariable, and refuses it
/// where it needs its type. So the local's type is `λ _, c` of a constant `c` that doesn't exist: the kernel looks at the body only to
/// learn the type's sort. This is the prefix of `c` and of the universe parameters that stand for open level metavariables.
const OPEN_METAVARIABLE: &str = "_leap_metavariable";

impl crate::meta::Meta {
    /// What a kernel query of the terms `roots` needs: the local variables of the current context they reach (in
    /// context order), the universe parameters, and the current declaration's auxiliary declarations they reach.
    /// The locals `open` stand for open metavariables, whose type is unknown: it isn't looked at.
    pub(crate) fn kernel_inputs(&mut self, roots: &[Expr], open: &[u32]) -> crate::meta::R<(Vec<u32>, Vec<Name>, Vec<Const>)> {
        use crate::meta::err;
        let mut xs = self.ctx_fvars(self.lctx);
        let mut locals = rustc_hash::FxHashSet::default();
        // The query's terms are closed over the context's locals, which would capture a loose bound variable: the
        // kernel refuses one, as Lean's `infer_type_core` does.
        if roots.iter().any(|&e| self.st.ex.lbr(e) > 0) {
            return err("type checker does not support loose bound variables, replace them with free variables before invoking it");
        }
        let mut roots = roots.to_vec();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut aux_names = rustc_hash::FxHashSet::default();
        let mut params = Vec::new();
        let mut levels = Vec::new();
        let mut level_seen = rustc_hash::FxHashSet::default();
        while let Some(x) = roots.pop() {
            if !seen.insert(x) { continue }
            // Locals' types and values may mention assigned metavariables.
            let x = if self.st.ex.has_any_mvar(x) { self.instantiate_mvars(x) } else { x };
            if self.st.ex.has_any_mvar(x) { return err("kernel check: metavariables are not allowed") }
            let mut name = None;
            match self.st.get(x) {
                E::Const(n, us) => { name = Some(n); levels.extend_from_slice(self.st.lv.list_get(us)); }
                E::Sort(l) => levels.push(l),
                E::App(f, a) => roots.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => roots.extend([t, b]),
                E::Let(_, t, v, b, _) => roots.extend([t, v, b]),
                E::Proj(n, _, a) => { name = Some(n); roots.push(a); }
                E::MData(_, a) => roots.push(a),
                E::FVar(i) => {
                    // A dependent declaration can still refer to the version of an FVarId from
                    // before replaceLocalDeclDefEq. Close over its declaration in this telescope.
                    let Some(i) = self.fvars.get(i as usize).and_then(|_| self.local_fvar(self.lctx, i)) else {
                        return err("kernel check: free variable outside the local context");
                    };
                    locals.insert(i);
                    if !open.contains(&i) {
                        let d = &self.fvars[i as usize];
                        roots.push(d.ty);
                        roots.extend(d.val);
                    }
                }
                _ => {}
            }
            if let Some(n) = name {
                if self.find(n).is_none() {
                    return err(format!("kernel check: unknown or hidden constant {}", self.st.names.display(n)));
                }
                if let Some(c) = self.aux_const(n)
                    && aux_names.insert(n)
                {
                    roots.push(c.ty);
                    roots.extend(c.ready_value());
                }
            }
        }
        while let Some(l) = levels.pop() {
            if !level_seen.insert(l) { continue }
            match self.st.lv.get(l) {
                LNode::Param(n) => { if !params.contains(&n) { params.push(n); } }
                LNode::Succ(a) => levels.push(a),
                LNode::Max(a, b) | LNode::IMax(a, b) => levels.extend([a, b]),
                LNode::MVar(_) => return err("kernel check: universe metavariables are not allowed"),
                LNode::Zero => {}
            }
        }
        // Only declarations reached from the expressions and their dependencies belong to the query.
        // Other locals can contain unresolved metavariables, as Lean's kernel local context permits.
        xs.retain(|x| locals.contains(x));
        let mut aux = Vec::new();
        for c in self.aux.iter().rev() {
            if aux_names.remove(&c.name) {
                let mut c = c.clone();
                c.ty = self.st.strip_mdata(c.ty);
                match &mut c.kind {
                    Kind::Def { value, .. } | Kind::Opaque { value, .. } => *value = self.st.strip_mdata(*value),
                    Kind::Thm { value, .. } => {
                        let v = self.env.thm_value(&self.st, value)
                            .ok_or_else(|| crate::meta::Ex::error("unfinished kernel auxiliary"))?;
                        *value = crate::env::LazyExpr::ready(self.st.strip_mdata(v));
                    }
                    _ => {}
                }
                if self.st.ex.has_fvar(c.ty) || self.env.value(&self.st, &c).is_some_and(|v| self.st.ex.has_fvar(v)) {
                    return err("kernel check: auxiliary declaration has free variables");
                }
                aux.push(c);
            }
        }
        aux.reverse();
        use crate::meta::aux::Check;
        aux.retain(|c| self.aux.check(c.name) != Check::Omitted);
        if aux.iter().any(|c| matches!(self.aux.check(c.name), Check::Staged(_))) {
            // A query before publication sees the same checked forms as a
            // dependent addDecl. Keep this probe out of the committed layers.
            self.select_kernel_branch();
            self.clear_kernel_report();
            let pending = self.kernel_pending.iter().map(|&n| self.env.get(&self.st, n)
                .ok_or_else(|| crate::meta::Ex::error("pending declaration is absent"))).collect::<crate::meta::R<Vec<_>>>()?;
            let staged: Vec<_> = aux.into_iter().map(|c| {
                let limit = match self.aux.check(c.name) {
                    Check::Staged(limit) => limit,
                    _ => worker::CheckLimit::default(),
                };
                (c, limit)
            }).collect();
            let kernel = self.kernel.as_mut().ok_or_else(|| crate::meta::Ex::error("no kernel environment"))?;
            let refused = match kernel.probe_declarations(&mut self.st, &self.env, &pending, &staged, &[], false, &worker::Limits::NONE) {
                Ok(refused) => refused,
                Err(e) => {
                    let mut decls: Vec<Const> = staged.into_iter().map(|(c, _)| c).collect();
                    decls.extend(pending.into_iter().cloned());
                    self.refusal_source = Some(crate::core::RefusalSource::decls(decls));
                    return Err(crate::meta::Ex::error(e));
                }
            };
            let forms: rustc_hash::FxHashMap<_, _> = refused.iter().map(|r| (r.name(&mut self.st), r.fallback)).collect();
            aux = staged.into_iter().filter_map(|(c, _)| match forms.get(&c.name) {
                Some(form) if matches!(self.aux.check(c.name), Check::Staged(_)) => form.replacement(&mut self.st, &c),
                _ => Some(c),
            }).collect();
        }
        Ok((xs, params, aux))
    }

    /// Drop any unconsumed refusal report and its paired source before starting a new kernel check,
    /// so a later failure or success never pairs an older refusal's report with a newer source.
    pub(crate) fn clear_kernel_report(&mut self) {
        self.refusal_source = None;
        if let Some(kernel) = self.kernel.as_mut() {
            let _ = kernel.take_report();
        }
    }

    /// Lean's `Kernel.check` in the current local context: `e` checked by the kernel (`Op::Check`), independently of
    /// the engine's unifier, and its type as the engine infers it, since the kernel's terms keep no binder names or
    /// binder infos for a type to read back with.
    pub fn check_with_kernel(&mut self, e: Expr) -> crate::meta::R<Expr> {
        let (_, staged) = self.kernel_query_with_aux(&[e], Op::Check)?;
        let mut axioms = self.kernel.as_mut().expect("completed kernel query").checked_axioms(&mut self.st, &self.env);
        axioms.extend(staged.into_iter().filter(|c| matches!(c.kind, Kind::Axiom)
            && matches!(self.aux.check(c.name), crate::meta::aux::Check::Staged(_))));
        self.infer_checked(e, &axioms)
    }

    /// Lean's `Kernel.whnf`, `Kernel.isDefEq` or `Kernel.check` (`op`) in the current local context: the terms closed
    /// over the locals they reach, let values kept, and a reduct opened over them again.
    pub fn kernel_query(&mut self, terms: &[Expr], op: Op) -> crate::meta::R<Answer> {
        self.kernel_query_with_aux(terms, op).map(|(answer, _)| answer)
    }

    fn kernel_query_with_aux(&mut self, terms: &[Expr], op: Op) -> crate::meta::R<(Answer, Vec<Const>)> {
        let terms: Vec<Expr> = terms.iter().map(|&t| self.instantiate_mvars(t)).collect();
        // `Kernel.check` infers every subterm's type: it never gets past a metavariable.
        let (mvars, lmvars, used) = if matches!(op, Op::Check) { Default::default() } else { self.open_metavariables(&terms) };
        if mvars.is_empty() && lmvars.is_empty() { return self.closed_kernel_query(&terms, &[], op); }
        let (point, lctx) = (self.point(), self.lctx);
        let prefix = self.st.names.of(OPEN_METAVARIABLE);
        let mut serial = 0;
        let mut free_name = |me: &mut Self, taken: &dyn Fn(&Self, Name) -> bool| loop {
            let name = me.st.names.num(prefix, serial);
            serial += 1;
            if !taken(me, name) { break name }
        };
        let unknown = free_name(self, &|me, n| me.find(n).is_some());
        let (prop, unknown) = (self.st.prop(), self.st.cnst(unknown, &[]));
        let ty = self.st.lam(Name::ANON, crate::expr::BI::Default, prop, unknown);
        let locals: Vec<Expr> = mvars.iter().map(|&m| {
            let local = self.push_local_raw(Name::ANON, ty, None, crate::expr::BI::Default);
            self.assign(m, local);
            local
        }).collect();
        let params: Vec<Name> = lmvars.iter().map(|&m| {
            let param = free_name(self, &|_, n| used.contains(&n));
            let level = self.st.lv.param(param);
            self.lassign_set(m, level);
            param
        }).collect();
        let result = {
            let terms: Vec<Expr> = terms.iter().map(|&t| self.instantiate_mvars(t)).collect();
            let first: Vec<u32> = locals.iter().map(|&x| self.fvar_id(x)).collect();
            self.closed_kernel_query(&terms, &first, op)
        };
        self.restore_point(point);
        self.lctx = lctx;
        match result {
            Ok((Answer::Whnf(e), aux)) => {
                let levels: Vec<Level> = lmvars.iter().map(|&m| self.st.lv.mvar(m)).collect();
                let e = self.st.instantiate_lparams(e, &params, &levels);
                let values: Vec<Expr> = mvars.iter().map(|&m| self.st.mvar(m)).collect();
                let ids: Vec<u32> = locals.iter().map(|&x| self.fvar_id(x)).collect();
                let e = self.st.abstract_fvars(e, &ids);
                Ok((Answer::Whnf(self.st.instantiate_rev(e, &values)), aux))
            }
            // Where two terms differ, stock's kernel has taken the left one's type on the way.
            Ok((Answer::IsDefEq(false), _)) if self.st.ex.has_mvar(terms[0]) => {
                crate::meta::err("kernel type checker does not support meta variables")
            }
            result => result,
        }
    }

    /// The metavariables that have no value, of terms and of levels, in `terms` and in the locals they reach, and the universe parameters there.
    fn open_metavariables(&mut self, terms: &[Expr]) -> (Vec<u32>, Vec<u32>, Vec<Name>) {
        let (mut mvars, mut lmvars, mut params) = (Vec::new(), Vec::new(), Vec::new());
        let (mut roots, mut levels) = (terms.to_vec(), Vec::new());
        let (mut seen, mut level_seen) = (rustc_hash::FxHashSet::default(), rustc_hash::FxHashSet::default());
        while let Some(x) = roots.pop() {
            let x = if self.st.ex.has_any_mvar(x) { self.instantiate_mvars(x) } else { x };
            if !seen.insert(x) || !(self.st.ex.has_any_mvar(x) || self.st.ex.has_fvar(x) || self.st.ex.has_lparam(x)) { continue }
            match self.st.get(x) {
                E::MVar(m) => mvars.push(m),
                E::Const(_, us) => levels.extend_from_slice(self.st.lv.list_get(us)),
                E::Sort(l) => levels.push(l),
                E::App(f, a) => roots.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => roots.extend([t, b]),
                E::Let(_, t, v, b, _) => roots.extend([t, v, b]),
                E::Proj(_, _, a) | E::MData(_, a) => roots.push(a),
                E::FVar(i) => if let Some(i) = self.local_fvar(self.lctx, i) {
                    let d = &self.fvars[i as usize];
                    roots.push(d.ty);
                    roots.extend(d.val);
                },
                _ => {}
            }
        }
        while let Some(l) = levels.pop() {
            if !level_seen.insert(l) { continue }
            match self.st.lv.get(l) {
                LNode::MVar(m) => lmvars.push(m),
                LNode::Succ(a) => levels.push(a),
                LNode::Max(a, b) | LNode::IMax(a, b) => levels.extend([a, b]),
                LNode::Param(n) => params.push(n),
                LNode::Zero => {}
            }
        }
        (mvars, lmvars, params)
    }

    /// [`Self::kernel_query`] of terms without metavariables, except that those of `first` stand for open ones: they come before the
    /// other locals.
    fn closed_kernel_query(&mut self, terms: &[Expr], first: &[u32], op: Op) -> crate::meta::R<(Answer, Vec<Const>)> {
        use crate::meta::{Ex, err};
        let (mut xs, params, aux) = self.kernel_inputs(terms, first)?;
        xs.sort_by_key(|x| !first.contains(x));
        let mut closed = Vec::with_capacity(terms.len());
        for &t in terms {
            let c = self.mk_binding_ext(true, &xs, t, false, true, false)?;
            let c = self.instantiate_mvars(c);
            let c = self.st.strip_mdata(c);
            if self.st.ex.has_fvar(c) || self.st.ex.has_any_mvar(c) {
                return err("kernel query: expression is not closed over its context");
            }
            closed.push(c);
        }
        self.clear_kernel_report();
        self.select_kernel_branch();
        let Some(mut kernel) = self.kernel.take() else {
            self.kernel_missed = true;
            return err("kernel query: no kernel environment");
        };
        // Submit pending declarations before the query so any refusal from `submit` carries the
        // pending declarations as its source, never the query's locals and terms.
        let pending = match self.kernel_pending.iter().map(|&n| {
            self.env.get(&self.st, n).ok_or_else(|| Ex::error("kernel check: pending declaration is absent"))
        }).collect::<crate::meta::R<Vec<_>>>() {
            Ok(pending) => pending,
            Err(e) => {
                self.kernel = Some(kernel);
                return Err(e);
            }
        };
        if !pending.is_empty() || kernel.has_parked() {
            let submit_res = kernel.submit(&self.st, &self.env, &pending).map_err(Ex::error);
            if let Err(e) = submit_res {
                let decls = pending.into_iter().cloned().collect();
                self.kernel = Some(kernel);
                self.refusal_source = Some(crate::core::RefusalSource::decls(decls));
                return Err(e);
            }
            self.clear_kernel_pending();
        }
        let _ = kernel.take_report();
        let result = kernel.query(&mut self.st, &self.env, &params, &aux, &closed, xs.len(), op);
        // The kernel doesn't check the terms of these queries. What it can't go on with is the type of a metavariable: it meets
        // the unknown constant, or a λ where it needs a sort or a function's type.
        let needs_type = result.is_err() && !first.is_empty() && kernel.refused();
        self.kernel = Some(kernel);
        if needs_type {
            self.clear_kernel_report();
            return err("kernel type checker does not support meta variables");
        }
        let result = result.map_err(Ex::error);
        if result.is_err() {
            let mut query_locals = Vec::with_capacity(xs.len());
            for &id in &xs {
                let d = self.fvars[id as usize].clone();
                let ty = self.instantiate_mvars(d.ty);
                let value = d.val.map(|v| self.instantiate_mvars(v));
                query_locals.push(crate::core::QueryLocal { fvar_id: id, name: d.name, bi: d.bi, ty, value });
            }
            self.refusal_source = Some(crate::core::RefusalSource {
                decls: aux,
                query_locals,
                query_terms: terms.to_vec(),
            });
            return Err(result.unwrap_err());
        }
        match result? {
            Answer::Whnf(mut e) => {
                for _ in 0..xs.len() {
                    e = match self.st.get(e) {
                        E::Lam(_, _, _, b) | E::Let(_, _, _, b, _) => b,
                        _ => return err("kernel query: the reduct is not closed over the query's locals"),
                    };
                }
                let fvars: Vec<Expr> = xs.iter().map(|&x| self.st.fvar(x)).collect();
                Ok((Answer::Whnf(self.st.instantiate_rev(e, &fvars)), aux))
            }
            answer => Ok((answer, aux)),
        }
    }
}

#[cfg(test)]
mod recursor_tests {
    use super::*;
    use crate::expr::BI::Default;
    use std::num::NonZeroUsize;

    fn named_inductive(kernel: &mut Kernel, st: &mut Store, block: &[Const], dependencies: &[Const]) -> Vec<Const> {
        let mut checked = kernel.inductive(st, block).unwrap();
        let mut m = crate::meta::Meta::new(
            std::mem::replace(st, Store::empty()),
            crate::env::Env::new(dependencies.to_vec()),
            crate::info::Info::default(),
        );
        m.name_inductive_recursors(&mut checked).unwrap();
        *st = m.st;
        checked
    }

    #[test]
    fn nested_recursor_names_hygienic_induction_hypotheses() {
        let mut st = Store::empty();
        let alpha = st.names.of("α");
        let argument = st.names.of("arg");
        let scope = st.names.of("a._@._internal._hyg");
        let field = st.names.num(scope, 0);
        let scope = st.names.of("a_ih._@._internal._hyg");
        let ih = st.names.num(scope, 0);
        let anon_ih = st.names.of("_ih");
        let one = st.lv.succ(Level(0));
        let sort = st.sort(one);
        let former_ty = st.pi(alpha, Default, sort, sort);
        let container = st.names.of("Container");
        let tree = st.names.of("Tree");
        let inductive = |name, ctor, unsafe_| Const {
            name, ty: former_ty, lparams: vec![], unsafe_,
            kind: Kind::Induct { nparams: 1, nindices: 0, all: vec![name], ctors: vec![ctor],
                is_rec: false, reflexive: false, nnested: 0 },
        };
        let constructor = |name, ty, induct, nfields, unsafe_| Const {
            name, ty, lparams: vec![], unsafe_,
            kind: Kind::Ctor { induct, cidx: 0, nparams: 1, nfields },
        };
        let c = st.cnst(container, &[]);
        let t = st.cnst(tree, &[]);
        let a0 = st.bvar(0);
        let a1 = st.bvar(1);
        let a2 = st.bvar(2);
        let a3 = st.bvar(3);
        let ca = st.app(c, a1);
        let ctor_ty = st.pi(Name::ANON, Default, a0, ca);
        let ctor_ty = st.pi(alpha, Default, sort, ctor_ty);
        let c_mk = st.names.str(container, "mk");
        let container_block = [inductive(container, c_mk, false), constructor(c_mk, ctor_ty, container, 1, false)];

        // The nested argument is `Container ((fun (T : Type) => T) (Tree α))`.
        let leaf = st.names.of("leaf");
        let result = st.app(t, a3);
        let type_name = st.names.of("T");
        let identity = st.lam(type_name, Default, sort, a0);
        let nested_arg = st.app(identity, result);
        let nested = st.app(c, nested_arg);
        let nested = st.pi(argument, Default, a2, nested);
        let ctor_ty = st.pi(field, Default, nested, result);
        let direct = st.app(t, a1);
        let ctor_ty = st.pi(Name::ANON, Default, direct, ctor_ty);
        let ctor_ty = st.pi(leaf, Default, a0, ctor_ty);
        let ctor_ty = st.pi(alpha, Default, sort, ctor_ty);
        let t_mk = st.names.str(tree, "mk");
        for unsafe_ in [false, true] {
            let mut kernel = Kernel::empty(NonZeroUsize::MIN);
            kernel.check(&st, &container_block.iter().collect::<Vec<_>>()).unwrap();
            let block = [inductive(tree, t_mk, unsafe_), constructor(t_mk, ctor_ty, tree, 3, unsafe_)];
            let out = named_inductive(&mut kernel, &mut st, &block, &container_block);
            for stem in ["rec", "rec_1"] {
                let name = st.names.str(tree, stem);
                let rec = out.iter().find(|c| c.name == name).unwrap();
                let minor_names: Vec<_> = binders(&st, rec.ty, 5)[3..].iter().map(|&(name, _)| name).collect();
                assert_eq!(minor_names, [st.names.of("mk"), st.names.of("mk")]);
                let doms = domains(&st, rec.ty, 6);
                let nested_motive = doms[2];
                let E::Pi(_, _, major, _) = st.get(nested_motive) else { unreachable!() };
                let check_parameter = |major| {
                    let arg = st.app_arg(major, 0);
                    let E::Lam(name, _, _, _) = st.get(st.app_fn(arg)) else { unreachable!() };
                    assert_eq!(name, type_name);
                };
                check_parameter(major);
                let mut nested_minor = doms[4];
                while let E::Pi(_, _, _, body) = st.get(nested_minor) {
                    nested_minor = body;
                }
                check_parameter(st.app_arg_rev(nested_minor, 0));
                if stem == "rec_1" {
                    check_parameter(doms[5]);
                }
                let minor = doms[3];
                let names: Vec<_> = binders(&st, minor, 5).into_iter().map(|(name, _)| name).collect();
                assert_eq!(names, [leaf, Name::ANON, field, anon_ih, ih]);
                assert_eq!(binders(&st, domains(&st, minor, 5)[4], 1), [(argument, Default)]);
            }
        }
    }

    #[test]
    fn recursor_keeps_let_binder_in_parameter_type() {
        let mut st = Store::empty();
        let name = st.names.of("LetParam");
        let ctor = st.names.str(name, "mk");
        let rec = st.names.str(name, "rec");
        let alpha = st.names.of("α");
        let scope = st.names.of("u._@.Test._hyg");
        let local = st.names.num(scope, 10);
        let one = st.lv.succ(Level(0));
        let two = st.lv.succ(one);
        let sort = st.sort(one);
        let sort_ty = st.sort(two);
        let var = st.bvar(0);
        let param = st.mk(E::Let(local, sort_ty, sort, var, false));
        let ty = st.pi(alpha, Default, param, sort);
        let ctor_ty = st.cnst(name, &[]);
        let ctor_ty = st.app(ctor_ty, var);
        let ctor_ty = st.pi(alpha, Default, param, ctor_ty);
        let block = [
            Const { name, lparams: vec![], ty, unsafe_: false,
                kind: Kind::Induct { nparams: 1, nindices: 0, all: vec![name], ctors: vec![ctor],
                    is_rec: false, reflexive: false, nnested: 0 } },
            Const { name: ctor, lparams: vec![], ty: ctor_ty, unsafe_: false,
                kind: Kind::Ctor { induct: name, cidx: 0, nparams: 1, nfields: 0 } },
        ];
        let mut kernel = Kernel::empty(NonZeroUsize::MIN);
        let out = named_inductive(&mut kernel, &mut st, &block, &[]);
        let generated = out.iter().find(|c| c.name == rec).unwrap();
        assert_eq!(domains(&st, generated.ty, 1), [param]);
        let Kind::Rec { rules, .. } = &generated.kind else { unreachable!() };
        let E::Lam(_, _, domain, _) = st.get(rules[0].rhs) else { unreachable!() };
        assert_eq!(domain, param);
    }

    #[test]
    fn revlex_style_recursor_keeps_binders_in_constructor_and_recursive_indices() {
        let mut st = Store::empty();
        let one = st.lv.succ(Level(0));
        let sort = st.sort(one);
        let prop = st.prop();
        let b0 = st.bvar(0);
        let b1 = st.bvar(1);
        let index = |st: &mut Store, scope| {
            let scoped = |st: &mut Store, base| {
                let marker = st.names.of(base);
                st.names.num(marker, scope)
            };
            let lam = scoped(st, "a._@._internal._hyg");
            let let_name = scoped(st, "T._@._internal._hyg");
            let pi_name = scoped(st, "p._@._internal._hyg");
            let id = st.lam(lam, Default, sort, b0);
            let pi = st.pi(pi_name, Default, b0, b1);
            let let_ = st.mk(E::Let(let_name, sort, prop, pi, false));
            st.app(id, let_)
        };
        let result_index = index(&mut st, 0);
        let recursive_index = index(&mut st, 1);
        let name = st.names.of("Indexed");
        let ctor = st.names.str(name, "mk");
        let rec = st.names.str(name, "rec");
        let two = st.lv.succ(one);
        let result_sort = st.sort(two);
        let ty = st.pi(Name::ANON, Default, sort, result_sort);
        let family = st.cnst(name, &[]);
        let result = st.app(family, result_index);
        let field = st.app(family, recursive_index);
        let arg = st.names.of("arg");
        let field = st.pi(arg, Default, sort, field);
        let ctor_ty = st.pi(Name::ANON, Default, field, result);
        let block = [
            Const { name, lparams: vec![], ty, unsafe_: false,
                kind: Kind::Induct { nparams: 0, nindices: 1, all: vec![name], ctors: vec![ctor],
                    is_rec: true, reflexive: true, nnested: 0 } },
            Const { name: ctor, lparams: vec![], ty: ctor_ty, unsafe_: false,
                kind: Kind::Ctor { induct: name, cidx: 0, nparams: 0, nfields: 1 } },
        ];
        let mut kernel = Kernel::empty(NonZeroUsize::MIN);
        let out = named_inductive(&mut kernel, &mut st, &block, &[]);
        let generated = out.iter().find(|c| c.name == rec).unwrap();
        let minor = domains(&st, generated.ty, 2)[1];
        let E::Pi(_, _, _, tail) = st.get(minor) else { unreachable!() };
        let E::Pi(_, _, ih, result) = st.get(tail) else { unreachable!() };
        let E::Pi(_, _, _, ih) = st.get(ih) else { unreachable!() };
        assert_eq!(st.app_arg(ih, 0), recursive_index);
        assert_eq!(st.app_arg(result, 0), result_index);

        let Kind::Rec { rules, .. } = &generated.kind else { unreachable!() };
        let mut rhs = rules[0].rhs;
        for _ in 0..3 {
            let E::Lam(_, _, _, body) = st.get(rhs) else { unreachable!() };
            rhs = body;
        }
        let E::Lam(_, _, _, call) = st.get(st.app_arg_rev(rhs, 0)) else { unreachable!() };
        assert_eq!(st.app_arg(call, 2), recursive_index);
    }
}

#[cfg(test)]
mod kernel_query_tests {
    use super::*;
    use crate::core::Core;
    use crate::expr::BI;
    use crate::meta::{Ctx, MKind, Meta};
    use std::num::NonZeroUsize;

    fn meta() -> Meta {
        configure_rules();
        let mut m = Meta::new(Store::empty(), crate::env::Env::new(Vec::new()), Default::default());
        m.kernel = Some(worker::BuildKernel::Local(Kernel::empty(NonZeroUsize::new(1).unwrap())));
        m
    }

    fn identity(m: &mut Meta, text: &str) -> Const {
        let name = m.st.names.of(text);
        let p = m.st.prop();
        let x = m.st.bvar(0);
        let y = m.st.bvar(1);
        let body_ty = m.st.pi(Name::ANON, BI::Default, x, y);
        let ty = m.st.pi(Name::ANON, BI::Default, p, body_ty);
        let body = m.st.lam(Name::ANON, BI::Default, x, x);
        let value = m.st.lam(Name::ANON, BI::Default, p, body);
        Const { name, lparams: vec![], ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false }
    }

    #[test]
    fn conversion_memo_pages_are_local_to_a_generation() {
        let mut st = Store::empty();
        let mut to = ToKernel::new();
        let cp = to.checkpoint();
        let base = st.ex.base_len();
        let start = base + ToKernel::LOCAL_DENSE_LIMIT as u32;
        let last = base + crate::expr::LOCAL_CAP as u32 - 1;
        let offsets = [start - 1, start, start + 1023, start + 1024, last];
        for (h, x) in offsets.into_iter().enumerate() {
            to.put(&st, Expr(x), h as u32);
        }
        assert_eq!(to.local_tail.0.iter().flatten().count(), 3);
        assert!(to.local_exprs.is_empty());
        assert_eq!(to.get(&st, Expr(start + 1)), None);
        assert_eq!(to.get(&st, Expr(last - 1024)), None);
        let mut ours = FxHashMap::default();
        to.local_tail.record_binders(start, &mut ours);
        for (h, x) in offsets.into_iter().enumerate() {
            assert_eq!(to.get(&st, Expr(x)), Some(h as u32));
            if x >= start { assert_eq!(ours[&(h as u32)], Expr(x)); }
        }
        to.rollback(cp);
        for x in offsets { assert_eq!(to.get(&st, Expr(x)), None); }
        to.put(&st, Expr(start), 5);
        to.rename(st.names.of("a"), st.names.of("b"));
        assert_eq!(to.get(&st, Expr(start)), None);
        to.put(&st, Expr(start), 6);
        assert_eq!(to.get(&st, Expr(start)), Some(6));
        to.reset();
        assert_eq!(to.get(&st, Expr(start)), None);
    }

    #[test]
    fn conversion_memo_rollback_preserves_prefix_and_separates_renames() {
        let mut st = Store::empty();
        let c = st.names.of("c");
        let renamed = st.names.of("renamed");
        let prop = st.prop();
        let term = st.cnst(c, &[]);
        st.ex.set_checkpoint();
        let mut k = Input::new(NonZeroUsize::MIN);
        let mut to = ToKernel::new();
        let p = to.expr(&st, &mut k, prop);
        let cp = k.checkpoint().unwrap();
        let memo = to.checkpoint();
        let h = to.expr(&st, &mut k, term);
        to.rename(c, renamed);
        let r = to.expr(&st, &mut k, term);
        assert_ne!(h, r);
        k.rollback(cp).unwrap();
        to.rollback(memo);
        assert_eq!(to.get(&st, prop), Some(p));
        assert_eq!(to.get(&st, term), None);
        let fresh = to.expr(&st, &mut k, term);
        let name = to.name(&st, &mut k, c);
        assert_eq!(k.get_node(fresh), Node::Const(name, kt::universe_args(&[])));
    }

    /// A view-generation change clears the lasting expression memo without shrinking or shifting the name/level
    /// rollback logs, so rolling back to an earlier checkpoint never panics out-of-bounds.
    #[test]
    fn conversion_memo_rollback_survives_view_generation_change() {
        use leap_kernel::parse::artifact::{Module as ArtifactModule, Provenance};
        let mut st = Store::empty();
        let dup = st.names.of("dup");
        let e1 = st.prop();
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let e2 = st.sort(one);
        let e3 = st.app(e1, e2);
        let e4 = st.app(e2, e1);
        st.ex.set_checkpoint();
        st.lv.checkpoint();

        let mut k = Input::new(NonZeroUsize::MIN);
        k.name_native_module(0, "HiddenA").unwrap();
        k.name_native_module(1, "TargetB").unwrap();
        let mod_a = ArtifactModule { index: 0, name: "HiddenA", toolchain: [0; 32], imports: &[], partial_axioms: &[], expose_all: true, expose_private_of: &[] };
        let cp_a = k.begin_module_artifact(&mod_a).unwrap();
        let dup_a = k.str_name(0, "dup");
        let zero_a = k.level(Univ::Zero);
        let prop_a = k.node(Node::Sort(zero_a));
        k.declare(Declaration::Axiom {
            signature: Signature { name: dup_a, params: Vec::new(), ty: prop_a },
            unsafe_: false,
        }).unwrap();
        k.commit_module_artifact(cp_a, &mod_a, Provenance::Source).unwrap();

        let mod_b = ArtifactModule { index: 1, name: "TargetB", toolchain: [0; 32], imports: &[], partial_axioms: &[], expose_all: true, expose_private_of: &[] };
        let _cp_b = k.begin_module_artifact(&mod_b).unwrap();
        let mut to = ToKernel::new();
        // Populate lasting expression entries before the checkpoint.
        let _ = to.expr(&st, &mut k, e1);
        let _ = to.expr(&st, &mut k, e2);
        let _ = to.expr(&st, &mut k, e3);
        let _ = to.expr(&st, &mut k, e4);

        let cp = k.checkpoint().unwrap();
        let memo = to.checkpoint();
        // Declaring `dup` in `TargetB` mints a copy and bumps `k.view_generation()`.
        let dup_raw = to.name(&st, &mut k, dup);
        let _ = k.declaration_name(dup_raw);
        let _ = to.expr(&st, &mut k, e1);
        k.rollback(cp).unwrap();
        to.rollback(memo);
        assert!(to.get(&st, e1).is_none());
        assert!(!to.names.contains_key(&dup));
    }

    /// Even when enough names and levels are logged after a view-generation bump to grow past an earlier checkpoint,
    /// rollback still removes every post-checkpoint name and level so later declarations cannot alias freed handles.
    #[test]
    fn conversion_memo_rollback_drops_post_checkpoint_names_and_levels_after_view_change() {
        use leap_kernel::parse::artifact::{Module as ArtifactModule, Provenance};
        let mut st = Store::empty();
        let dup = st.names.of("dup");
        let n1 = st.names.of("post_a");
        let n2 = st.names.of("post_b");
        let n3 = st.names.of("post_c");
        let other = st.names.of("after_rollback");
        let u = st.names.of("u");
        let v = st.names.of("v");
        let lu = st.lv.param(u);
        let lv = st.lv.param(v);
        let l_max = st.lv.max(lu, lv);
        let l_succ = st.lv.succ(crate::level::LevelStore::ZERO);
        let e1 = st.prop();
        let e2 = st.app(e1, e1);
        let e3 = st.app(e2, e1);
        st.ex.set_checkpoint();
        st.lv.checkpoint();

        let mut k = Input::new(NonZeroUsize::MIN);
        k.name_native_module(0, "HiddenA").unwrap();
        k.name_native_module(1, "TargetB").unwrap();
        let mod_a = ArtifactModule { index: 0, name: "HiddenA", toolchain: [0; 32], imports: &[], partial_axioms: &[], expose_all: true, expose_private_of: &[] };
        let cp_a = k.begin_module_artifact(&mod_a).unwrap();
        let dup_a = k.str_name(0, "dup");
        let zero_a = k.level(Univ::Zero);
        let prop_a = k.node(Node::Sort(zero_a));
        k.declare(Declaration::Axiom {
            signature: Signature { name: dup_a, params: Vec::new(), ty: prop_a },
            unsafe_: false,
        }).unwrap();
        k.commit_module_artifact(cp_a, &mod_a, Provenance::Source).unwrap();

        let mod_b = ArtifactModule { index: 1, name: "TargetB", toolchain: [0; 32], imports: &[], partial_axioms: &[], expose_all: true, expose_private_of: &[] };
        let _cp_b = k.begin_module_artifact(&mod_b).unwrap();
        let mut to = ToKernel::new();
        // Record 3 lasting expression entries before the checkpoint.
        let _ = to.expr(&st, &mut k, e1);
        let _ = to.expr(&st, &mut k, e2);
        let _ = to.expr(&st, &mut k, e3);

        let cp = k.checkpoint().unwrap();
        let memo = to.checkpoint();
        let dup_raw = to.name(&st, &mut k, dup);
        let _ = k.declaration_name(dup_raw);
        let _ = to.expr(&st, &mut k, e1);
        // Log more than 3 new names/levels after the view-generation bump.
        let _ = to.name(&st, &mut k, n1);
        let _ = to.name(&st, &mut k, n2);
        let _ = to.name(&st, &mut k, n3);
        let _ = to.level(&st, &mut k, l_max);

        k.rollback(cp).unwrap();
        to.rollback(memo);
        assert!(!to.names.contains_key(&n1));
        assert!(!to.names.contains_key(&n2));
        assert!(!to.names.contains_key(&n3));
        assert!(!to.levels.contains_key(&l_max));

        // Re-interning different names and levels after rollback reuses the freed kernel indices;
        // looking up the rolled-back entries afterwards must intern fresh handles rather than aliasing them.
        let h_other = to.name(&st, &mut k, other);
        let h_succ = to.level(&st, &mut k, l_succ);
        let h_n1 = to.name(&st, &mut k, n1);
        let h_max = to.level(&st, &mut k, l_max);
        assert_ne!(h_n1, h_other);
        assert_ne!(h_max, h_succ);
        assert!(matches!(k.get_level(h_max), Univ::Max(_, _)));
    }

    #[test]
    fn synchronous_declaration_checks_allow_a_retry_with_the_same_name() {
        let mut m = meta();
        let dependency = identity(&mut m, "dependency");
        let mut candidate = identity(&mut m, "candidate");
        m.add_const(dependency.clone(), crate::modules::Exported::AsIs);
        candidate.kind = Kind::Thm { value: m.st.prop().into(), all: Block::Alone };
        assert!(m.check_declarations(&[&candidate]).is_err());
        candidate.kind = Kind::Thm { value: m.st.cnst(dependency.name, &[]).into(), all: Block::Alone };
        m.check_declarations(&[&candidate]).unwrap();
        let kernel = m.kernel.as_mut().unwrap();
        assert!(!kernel.declared(&m.st, candidate.name));
        assert!(!kernel.declared(&m.st, dependency.name));
        kernel.check(&m.st, &m.env, &[&dependency, &candidate]).unwrap();
    }

    #[test]
    fn kernel_query_checks_locals_and_dependent_let_values() {
        let mut m = meta();
        let prop = m.st.prop();
        let p = m.push_local_raw(Name::ANON, prop, None, BI::Default);
        let h = m.push_local_raw(Name::ANON, p, None, BI::Default);
        let good = m.push_local_raw(Name::ANON, p, Some(h), BI::Default);
        assert_eq!(m.check_with_kernel(good).unwrap(), p);
        // The local context is not checked, as in Lean: an ill-typed let value is the local's definition.
        let saved = m.lctx;
        let bad = m.push_local_raw(Name::ANON, p, Some(prop), BI::Default);
        let id = m.fvar_id(bad);
        m.fvars[id as usize].nondep = true;
        assert_eq!(m.check_with_kernel(bad).unwrap(), p);
        m.lctx = saved;
        assert_eq!(m.check_with_kernel(good).unwrap(), p);
    }

    #[test]
    fn kernel_query_rejects_bad_terms_metavariables_and_out_of_context_locals() {
        let mut m = meta();
        let prop = m.st.prop();
        let bad = m.st.app(prop, prop);
        assert!(m.check_with_kernel(bad).is_err());
        let mv = m.new_mvar(prop, MKind::Natural);
        assert!(m.check_with_kernel(mv).is_err());
        let lv = m.new_lmvar();
        let sort = m.st.sort(lv);
        assert!(m.check_with_kernel(sort).is_err());
        let local = m.push_local_raw(Name::ANON, prop, None, BI::Default);
        // A loose bound variable is refused, not captured by the context's binders.
        let loose = m.st.bvar(0);
        assert!(m.kernel_query(&[local, loose], Op::IsDefEq).is_err());
        m.lctx = Ctx(0);
        assert!(m.check_with_kernel(local).is_err());
        assert!(m.check_with_kernel(prop).is_ok());
    }

    /// As stock's kernel: a metavariable is refused only where its type is needed.
    #[test]
    fn kernel_query_computes_past_open_metavariables() {
        let mut m = meta();
        let (prop, ty) = (m.st.prop(), m.st.sort(Level(0)));
        let equal = |m: &mut crate::meta::Meta, a, b| match m.kernel_query(&[a, b], Op::IsDefEq) {
            Ok(Answer::IsDefEq(equal)) => Some(equal),
            Ok(_) => unreachable!(),
            Err(_) => None,
        };
        let a = m.new_mvar(ty, MKind::Natural);
        let b = m.new_mvar(ty, MKind::Natural);
        assert_eq!(equal(&mut m, a, a), Some(true));
        assert_eq!(equal(&mut m, a, b), None);
        assert_eq!(equal(&mut m, a, prop), None);
        assert_eq!(equal(&mut m, prop, a), Some(false));
        // `(fun x y => x) Prop ?a` and `(fun x y => x) ?b Prop`, in which another variable of the context has type `?a`.
        let x = m.st.bvar(1);
        let inner = m.st.lam(Name::ANON, BI::Default, prop, x);
        let first = m.st.lam(Name::ANON, BI::Default, prop, inner);
        let h = m.push_local_raw(Name::ANON, a, None, BI::Default);
        let forget = m.st.app(first, h);
        let forget = m.st.app(forget, a);
        assert_eq!(equal(&mut m, forget, h), Some(true));
        let keep = m.st.app(first, b);
        let keep = m.st.app(keep, prop);
        let Ok(Answer::Whnf(w)) = m.kernel_query(&[keep], Op::Whnf) else { panic!("the reduct") };
        assert_eq!(w, b);
        let Ok(Answer::Whnf(w)) = m.kernel_query(&[a], Op::Whnf) else { panic!("the reduct") };
        assert_eq!(w, a);
        for x in [a, b] {
            let E::MVar(x) = m.st.get(x) else { unreachable!() };
            assert!(!m.is_assigned(x));
        }
        let (u, v) = (m.new_lmvar(), m.new_lmvar());
        let (su, sv) = (m.st.sort(u), m.st.sort(v));
        assert_eq!(equal(&mut m, su, su), Some(true));
        assert_eq!(equal(&mut m, su, sv), Some(false));
        let Ok(Answer::Whnf(w)) = m.kernel_query(&[su], Op::Whnf) else { panic!("the reduct") };
        assert_eq!(w, su);
        // The terms' own universe parameters stay apart from the one that stands for `?u`, also by name.
        let prefix = m.st.names.of(OPEN_METAVARIABLE);
        for i in 0..3 {
            let own = m.st.names.num(prefix, i);
            let own = m.st.lv.param(own);
            let sum = m.st.lv.max(own, u);
            let sort = m.st.sort(sum);
            let Ok(Answer::Whnf(w)) = m.kernel_query(&[sort], Op::Whnf) else { panic!("the reduct") };
            assert_eq!(w, sort);
            let own = m.st.sort(own);
            assert_eq!(equal(&mut m, own, su), Some(false));
        }
    }

    /// Nothing of a query with open metavariables is left for a declaration after it, whether the query has an answer or is refused: not
    /// the constant and the parameters it stands metavariables by, nor what it found equal.
    #[test]
    fn a_query_with_open_metavariables_leaves_nothing_to_declarations() {
        fn local(m: &mut Meta) -> &mut Kernel {
            let Some(worker::BuildKernel::Local(k)) = m.kernel.as_mut() else { unreachable!() };
            k
        }
        fn size(m: &mut Meta) -> ((usize, usize), usize, usize) {
            let k = local(m);
            (k.input.term_counts(), k.input.name_count(), k.input.count())
        }
        let mut m = meta();
        let (prop, ty) = (m.st.prop(), m.st.sort(Level(0)));
        let one = m.st.lv.succ(Level(0));
        let two = m.st.lv.succ(one);
        let (type_, type1) = (m.st.sort(one), m.st.sort(two));
        let a = m.new_mvar(ty, MKind::Natural);
        let u = m.new_lmvar();
        let prefix = m.st.names.of(OPEN_METAVARIABLE);
        let (c, p) = (m.st.names.num(prefix, 0), m.st.names.num(prefix, 1));
        let def = |m: &mut Meta, name: &str, lparams: Vec<Name>, ty: Expr, value: Expr| Const {
            name: m.st.names.of(name), lparams, ty, unsafe_: false,
            kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false },
        };
        // The query `(fun _ => Prop) ?a =?= Prop` is true. `(fun _ => Type) Prop` has the places of its terms afterwards, and isn't `Prop`.
        let constant = m.st.lam(Name::ANON, BI::Default, type_, prop);
        let equal = m.st.app(constant, a);
        let su = m.st.sort(u);
        let constant = m.st.lam(Name::ANON, BI::Default, type1, type_);
        let other = m.st.app(constant, type_);
        for round in 0..2 {
            for (x, y, answer) in [(equal, prop, Some(true)), (su, prop, Some(false)), (a, prop, None)] {
                let before = size(&mut m);
                match m.kernel_query(&[x, y], Op::IsDefEq) {
                    Ok(Answer::IsDefEq(equal)) => assert_eq!(Some(equal), answer),
                    Ok(_) => unreachable!(),
                    Err(_) => assert_eq!(answer, None),
                }
                assert_eq!(size(&mut m), before);
                let unknown = m.st.cnst(c, &[]);
                let unknown = def(&mut m, &format!("unknown{round}"), vec![], prop, unknown);
                let level = m.st.lv.param(p);
                let sort = m.st.sort(level);
                let next = m.st.lv.succ(level);
                let next = m.st.sort(next);
                let free = def(&mut m, &format!("free{round}"), vec![], next, sort);
                // `Type` has the type `(fun _ => Type) Type` only if a leftover says that this is `Type 1`.
                let wrong = def(&mut m, &format!("wrong{round}"), vec![], other, type_);
                for bad in [unknown, free, wrong] {
                    let Meta { st, kernel: Some(worker::BuildKernel::Local(k)), .. } = &mut m else { unreachable!() };
                    assert!(k.check_finished(st, &[&bad]).is_err());
                }
            }
            let bound = {
                let level = m.st.lv.param(p);
                let sort = m.st.sort(level);
                let next = m.st.lv.succ(level);
                let next = m.st.sort(next);
                def(&mut m, &format!("bound{round}"), vec![p], next, sort)
            };
            let good = def(&mut m, &format!("good{round}"), vec![], other, prop);
            for good in [bound, good] {
                let Meta { st, kernel: Some(worker::BuildKernel::Local(k)), .. } = &mut m else { unreachable!() };
                k.check_finished(st, &[&good]).unwrap();
            }
        }
    }

    #[test]
    fn kernel_query_closes_only_referenced_local_dependencies() {
        let mut m = meta();
        let prop = m.st.prop();
        let unknown = m.new_mvar(prop, MKind::Natural);
        let unused = m.push_local_raw(Name::ANON, unknown, None, BI::Default);
        let unused_let = m.push_local_raw(Name::ANON, prop, Some(unknown), BI::Default);
        let level = m.new_lmvar();
        let sort = m.st.sort(level);
        let unused_level = m.push_local_raw(Name::ANON, sort, None, BI::Default);
        // The independent query must not check unrelated context entries.
        assert!(m.check_with_kernel(prop).is_ok());
        assert!(m.check_with_kernel(unknown).is_err());
        assert!(m.check_with_kernel(unused).is_err());
        assert!(m.check_with_kernel(unused_let).is_err());
        assert!(m.check_with_kernel(unused_level).is_err());
        // An indirect local dependency still has to be closed and checked.
        let dependent = m.push_local_raw(Name::ANON, unused, None, BI::Default);
        assert!(m.check_with_kernel(dependent).is_err());
        assert!(m.check_with_kernel(prop).is_ok());
    }

    #[test]
    fn kernel_query_checks_current_auxiliary_proofs_and_rolls_back() {
        let mut m = meta();
        let c = identity(&mut m, "proof");
        m.kernel.as_mut().unwrap().check(&m.st, &m.env, &[&c]).unwrap();
        m.env.push(c.clone());
        let term = m.st.cnst(c.name, &[]);
        let base = {
            let worker::BuildKernel::Local(k) = m.kernel.as_ref().unwrap() else { unreachable!() };
            (k.input.term_counts(), k.input.name_count(), k.input.count())
        };
        let mut bad = c.clone();
        bad.kind = Kind::Thm { value: m.st.prop().into(), all: Block::Alone };
        m.add_aux(bad, crate::modules::Exported::Absent);
        // The valid stock declaration of the same name cannot conceal the invalid current proof.
        assert!(m.check_with_kernel(term).is_err());
        m.aux.clear();
        m.add_aux(c.clone(), crate::modules::Exported::Absent);
        let ty = m.check_with_kernel(term).unwrap();
        assert!(m.defeq(ty, c.ty).unwrap());
        let worker::BuildKernel::Local(k) = m.kernel.as_ref().unwrap() else { unreachable!() };
        assert_eq!((k.input.term_counts(), k.input.name_count(), k.input.count()), base);
        m.aux.clear();
        m.set_hidden_names(&[c.name]);
        assert!(m.check_with_kernel(term).is_err());
    }

    #[test]
    fn kernel_query_checks_universe_parameters() {
        let mut m = meta();
        let name = m.st.names.of("declared");
        let u = m.st.names.of("u");
        let level = m.st.lv.param(u);
        let sort = m.st.sort(level);
        let next = m.st.lv.succ(level);
        let ty = m.st.sort(next);
        let c = Const { name, lparams: vec![u], ty, kind: Kind::Def { value: sort, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: false };
        m.kernel.as_mut().unwrap().check(&m.st, &m.env, &[&c]).unwrap();
        m.env.push(c);
        let term = m.st.cnst(name, &[level]);
        let result = m.check_with_kernel(term).unwrap();
        assert_eq!(result, ty);
    }

    #[test]
    fn configure_rules_repeat_with_same_rules_is_ok() {
        configure_rules();
        assert!(leap_kernel::limits::configure(kernel_rules()).is_ok());
        assert!(leap_kernel::limits::configure(kernel_rules()).is_ok());
    }

    #[test]
    fn configure_rules_allows_query_before_any_declaration() {
        configure_rules();
        let mut st = Store::empty();
        let prop = st.prop();
        let mut k = Kernel::empty(NonZeroUsize::MIN);
        let ans = k.query(&mut st, &[], &[], &[prop], 0, Op::Check).unwrap();
        assert!(matches!(ans, Answer::Checked));
    }

    #[test]
    fn configure_rules_visible_to_fresh_worker_thread() {
        configure_rules();
        std::thread::spawn(|| {
            // Do not call `configure_rules()` on this worker thread: it must see the parent's configuration.
            let mut st = Store::empty();
            let prop = st.prop();
            let mut k = Kernel::from_input(Input::new(NonZeroUsize::MIN));
            let ans = k.query(&mut st, &[], &[], &[prop], 0, Op::Check).unwrap();
            assert!(matches!(ans, Answer::Checked));
            let mut m = Meta::new(Store::empty(), crate::env::Env::new(Vec::new()), Default::default());
            m.kernel = Some(worker::BuildKernel::Local(k));
            let c = identity(&mut m, "worker_thread_id");
            m.kernel.as_mut().unwrap().check(&m.st, &m.env, &[&c]).unwrap();
        }).join().unwrap();
    }

    #[test]
    fn configure_rules_preserved_across_nested_with_limits() {
        use std::sync::atomic::AtomicBool;
        static NEVER: AtomicBool = AtomicBool::new(false);
        configure_rules();
        let mut m = meta();
        let prop = m.st.prop();
        let c = identity(&mut m, "nested_limits_id");
        leap_kernel::limits::with_limits(0, 0, &NEVER, || {
            assert!(m.check_with_kernel(prop).is_ok());
            leap_kernel::limits::with_limits(0, 0, &NEVER, || {
                m.kernel.as_mut().unwrap().check(&m.st, &m.env, &[&c]).unwrap();
                assert!(leap_kernel::limits::configure(kernel_rules()).is_ok());
            });
            assert!(m.check_with_kernel(prop).is_ok());
        });
    }

    #[test]
    fn copy_names_preserves_mdata_on_matching_shapes_only() {
        let mut st = Store::empty();
        let nil_key = st.names.of("noImplicitLambda");
        let kv = st.kv(&[(nil_key, crate::expr::KVal::Bool(true))]);
        let f_name = st.names.of("P");
        let f = st.cnst(f_name, &[]);
        let g_name = st.names.of("Q");
        let g = st.cnst(g_name, &[]);
        let x_name = st.names.of("x");

        // Matching shape with shifted BVar index (as in a recursor minor premise vs constructor type).
        let b4 = st.bvar(4);
        let b7 = st.bvar(7);
        let s_inner = st.app(f, b4);
        let s_body = st.mdata(kv, s_inner);
        let s = st.pi(x_name, crate::expr::BI::Default, g, s_body);
        let t_inner = st.app(f, b7);
        let t = st.pi(Name::ANON, crate::expr::BI::Implicit, g, t_inner);
        let expected_body = st.mdata(kv, t_inner);
        let expected = st.pi(x_name, crate::expr::BI::Default, g, expected_body);
        assert_eq!(copy_names(&mut st, t, s), expected);

        // Unwrapping `optParam` keeps metadata on the inner type, not on the stripped `optParam` wrapper.
        let opt_name = st.names.of("optParam");
        let opt = st.cnst(opt_name, &[]);
        let v = st.nat_lit(0);
        let opt_inner_m = st.mdata(kv, s_inner);
        let s_opt = st.apps(opt, &[opt_inner_m, v]);
        assert_eq!(copy_names(&mut st, t_inner, s_opt), expected_body);

        // If `t` already carries its own `MData`, recurse under it without discarding it or enclosing metadata.
        let t_wrapped = st.mdata(kv, t_inner);
        let t_pi_wrapped = st.pi(Name::ANON, crate::expr::BI::Implicit, g, t_wrapped);
        let s_pi_wrapped = st.mdata(kv, s);
        let expected_pi_inner = st.pi(x_name, crate::expr::BI::Default, g, t_wrapped);
        let expected_pi_wrapped = st.mdata(kv, expected_pi_inner);
        assert_eq!(copy_names(&mut st, t_pi_wrapped, s_pi_wrapped), expected_pi_wrapped);

        // Mismatched shape: metadata on `s` must not wrap an unrelated `t`.
        let s_mismatch = st.mdata(kv, s_inner);
        assert_eq!(copy_names(&mut st, g, s_mismatch), g);
    }
}
