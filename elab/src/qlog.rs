//! The query log: every query the elaborator puts to the core (`isDefEq`, `whnf`, `inferType`,
//! `instantiateMVars` of terms with metavariables, instance synthesis), with the metavariable
//! context it ran in and its answer, one binary file per declaration; and its replay, which runs
//! a core over the log and checks each answer.
//!
//! A file is a stream of records. Names, levels, level lists and terms made after the environment
//! is loaded are defined before their first use; earlier ones are referred to by their ids, which
//! loading the same environment reproduces. The local context, metavariable and level
//! metavariable declarations are appended as they appear; assignments, delayed assignments and
//! kinds are written whenever they change. A query record carries the core's configuration and
//! inputs and is followed by its result and the state changes it made.
use crate::core::Core;
use crate::env::{Const, Hints, Block, Kind};
use crate::expr::{BI, E, Expr, KVal, KV};
use crate::level::{LNode, Level, Levels};
use crate::meta::{Ctx, CtxNode, Delayed, Ex, FVarDecl, LMVarDecl, MKind, MVarDecl, Meta, Postponed, R, Transparency};
use crate::name::{Name, Part};
use num_bigint::{BigInt, BigUint, Sign};
use rustc_hash::{FxHashMap, FxHashSet};
use std::io::Write;

const T_DECL: u8 = 1;
const T_NAME: u8 = 2;
const T_LEVEL: u8 = 3;
const T_LIST: u8 = 4;
const T_EXPR: u8 = 5;
const T_FVAR: u8 = 6;
const T_CTX: u8 = 7;
const T_MVAR: u8 = 8;
const T_LMVAR: u8 = 9;
const T_ASSIGN: u8 = 10;
const T_LASSIGN: u8 = 11;
const T_DELAYED: u8 = 12;
const T_KIND: u8 = 13;
const T_POSTPONED: u8 = 14;
const T_SCOPE: u8 = 15;
const T_QUERY: u8 = 16;
const T_RESULT: u8 = 17;
const T_END: u8 = 18;
const T_HIDDEN: u8 = 19;
const T_AUX: u8 = 20;

pub const Q_DEFEQ: u8 = 0;
pub const Q_WHNF: u8 = 1;
pub const Q_INFER: u8 = 2;
pub const Q_IMV: u8 = 3;
pub const Q_SYNTH: u8 = 4;
pub const KIND_NAMES: [&str; 5] = ["isDefEq", "whnf", "inferType", "instantiateMVars", "synthInstance"];

/// The boundary between the environment's part of the store and the declaration's.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Bases {
    name: u32,
    level: u32,
    list: u32,
    expr: u32,
    str_: u32,
    big: u32,
}

/// The bases of a core whose environment is loaded and which has made `names` names since.
fn bases(m: &Meta, names: u32) -> Bases {
    let (lv, ls) = m.st.lv.checkpoint_lens();
    let (ex, bg, sr) = m.st.ex.checkpoint_lens();
    Bases { name: names, level: lv, list: ls, expr: ex, str_: sr, big: bg }
}

/// The answer of a query.
pub enum Answer<'a> {
    Bool(&'a R<bool>),
    Expr(Expr),
    RExpr(&'a R<Expr>),
    ROpt(&'a R<Option<Expr>>),
}

#[derive(Default)]
struct Enc {
    buf: Vec<u8>,
}

impl Enc {
    fn u(&mut self, mut x: u64) {
        loop {
            let b = (x & 0x7f) as u8;
            x >>= 7;
            if x == 0 {
                self.buf.push(b);
                return;
            }
            self.buf.push(b | 0x80);
        }
    }
    fn b(&mut self, x: u8) {
        self.buf.push(x);
    }
    fn bytes(&mut self, s: &[u8]) {
        self.u(s.len() as u64);
        self.buf.extend_from_slice(s);
    }
}

fn bi_u8(b: BI) -> u8 {
    match b {
        BI::Default => 0,
        BI::Implicit => 1,
        BI::StrictImplicit => 2,
        BI::Inst => 3,
    }
}
fn bi_of(x: u8) -> BI {
    [BI::Default, BI::Implicit, BI::StrictImplicit, BI::Inst][x as usize]
}
fn kind_u8(k: MKind) -> u8 {
    match k {
        MKind::Natural => 0,
        MKind::Synthetic => 1,
        MKind::SyntheticOpaque => 2,
    }
}
fn kind_of(x: u8) -> MKind {
    [MKind::Natural, MKind::Synthetic, MKind::SyntheticOpaque][x as usize]
}
const TRANSPARENCIES: [Transparency; 6] =
    [Transparency::Reducible, Transparency::Instances, Transparency::Implicit, Transparency::Default, Transparency::All, Transparency::None];
fn tr_u8(t: Transparency) -> u8 {
    TRANSPARENCIES.iter().position(|&x| x == t).unwrap() as u8
}
fn tr_of(x: u8) -> Transparency {
    TRANSPARENCIES[x as usize]
}

/// The logger, owned by the reference core while it writes a log.
pub struct QLog {
    dir: std::path::PathBuf,
    out: Enc,
    rec: Enc,
    index: usize,
    bases: Bases,
    names: FxHashSet<u32>,
    levels: FxHashSet<u32>,
    lists: FxHashSet<u32>,
    exprs: FxHashSet<u32>,
    n_fvars: usize,
    n_ctx: usize,
    n_mvars: usize,
    n_lmvars: usize,
    /// The number of auxiliary declarations written.
    n_aux: usize,
    postponed: Vec<(u32, u32)>,
    scope: Option<(Vec<Name>, Vec<(Name, u32)>, Vec<Name>)>,
    /// The number of names right after the environment and elaboration data are loaded.
    name_base: u32,
    pub queries: u64,
    pub bytes: u64,
}

impl QLog {
    /// A logger for core `m`. Names made after its environment and elaboration data were loaded are
    /// defined in the log, so that a log depends on the data, not on the binary.
    pub fn new(dir: &str, m: &Meta) -> QLog {
        std::fs::create_dir_all(dir).expect("query log dir");
        QLog {
            dir: dir.into(),
            out: Enc::default(),
            rec: Enc::default(),
            index: 0,
            bases: Bases { name: 0, level: 0, list: 0, expr: 0, str_: 0, big: 0 },
            names: FxHashSet::default(),
            levels: FxHashSet::default(),
            lists: FxHashSet::default(),
            exprs: FxHashSet::default(),
            n_fvars: 0,
            n_ctx: 0,
            n_mvars: 0,
            n_lmvars: 0,
            n_aux: 0,
            postponed: Vec::new(),
            scope: None,
            name_base: m.data_names,
            queries: 0,
            bytes: 0,
        }
    }

    fn name(&mut self, m: &Meta, n: Name) {
        if n.0 < self.bases.name || self.names.contains(&n.0) {
            return;
        }
        let pre = m.st.names.prefix(n);
        self.name(m, pre);
        self.names.insert(n.0);
        let o = &mut self.out;
        o.b(T_NAME);
        o.u(n.0 as u64);
        o.u(pre.0 as u64);
        match m.st.names.part(n) {
            Part::Str(s) => {
                o.b(0);
                o.bytes(m.st.names.sym_str(s).as_bytes());
            }
            Part::Num(k) => {
                o.b(1);
                o.u(k);
            }
        }
    }
    fn level(&mut self, m: &Meta, l: Level) {
        if l.0 < self.bases.level || self.levels.contains(&l.0) {
            return;
        }
        let node = m.st.lv.get(l);
        match node {
            LNode::Succ(a) => self.level(m, a),
            LNode::Max(a, b) | LNode::IMax(a, b) => {
                self.level(m, a);
                self.level(m, b);
            }
            LNode::Param(n) => self.name(m, n),
            LNode::Zero | LNode::MVar(_) => {}
        }
        self.levels.insert(l.0);
        let o = &mut self.out;
        o.b(T_LEVEL);
        o.u(l.0 as u64);
        match node {
            LNode::Zero => o.b(0),
            LNode::Succ(a) => {
                o.b(1);
                o.u(a.0 as u64);
            }
            LNode::Max(a, b) => {
                o.b(2);
                o.u(a.0 as u64);
                o.u(b.0 as u64);
            }
            LNode::IMax(a, b) => {
                o.b(3);
                o.u(a.0 as u64);
                o.u(b.0 as u64);
            }
            LNode::Param(n) => {
                o.b(4);
                o.u(n.0 as u64);
            }
            LNode::MVar(i) => {
                o.b(5);
                o.u(i as u64);
            }
        }
    }
    fn list(&mut self, m: &Meta, ls: Levels) {
        if ls.0 < self.bases.list || self.lists.contains(&ls.0) {
            return;
        }
        let items = m.st.lv.list_get(ls).to_vec();
        for &l in &items {
            self.level(m, l);
        }
        self.lists.insert(ls.0);
        let o = &mut self.out;
        o.b(T_LIST);
        o.u(ls.0 as u64);
        o.u(items.len() as u64);
        for l in items {
            o.u(l.0 as u64);
        }
    }
    /// Define `e` and the parts of it not yet defined, children first.
    fn expr(&mut self, m: &Meta, e: Expr) {
        if e.0 < self.bases.expr || self.exprs.contains(&e.0) {
            return;
        }
        let mut stack = vec![(e, false)];
        while let Some((e, ready)) = stack.pop() {
            if e.0 < self.bases.expr || self.exprs.contains(&e.0) {
                continue;
            }
            let node = m.st.get(e);
            if !ready {
                stack.push((e, true));
                match node {
                    E::App(f, a) => stack.extend([(a, false), (f, false)]),
                    E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([(b, false), (t, false)]),
                    E::Let(_, t, v, b, _) => stack.extend([(b, false), (v, false), (t, false)]),
                    E::Proj(_, _, x) | E::MData(_, x) => stack.push((x, false)),
                    _ => {}
                }
                continue;
            }
            match node {
                E::Sort(l) => self.level(m, l),
                E::Const(n, us) => {
                    self.name(m, n);
                    self.list(m, us);
                }
                E::Lam(n, ..) | E::Pi(n, ..) | E::Let(n, ..) | E::Proj(n, ..) => self.name(m, n),
                E::MData(kv, _) => {
                    for (k, v) in m.st.kv_entries(kv) {
                        self.name(m, *k);
                        if let KVal::Name(n) = v {
                            self.name(m, *n);
                        }
                    }
                }
                _ => {}
            }
            self.exprs.insert(e.0);
            let o = &mut self.out;
            o.b(T_EXPR);
            o.u(e.0 as u64);
            match node {
                E::BVar(i) => {
                    o.b(0);
                    o.u(i as u64);
                }
                E::FVar(i) => {
                    o.b(1);
                    o.u(i as u64);
                }
                E::MVar(i) => {
                    o.b(2);
                    o.u(i as u64);
                }
                E::Sort(l) => {
                    o.b(3);
                    o.u(l.0 as u64);
                }
                E::Const(n, us) => {
                    o.b(4);
                    o.u(n.0 as u64);
                    o.u(us.0 as u64);
                }
                E::App(f, a) => {
                    o.b(5);
                    o.u(f.0 as u64);
                    o.u(a.0 as u64);
                }
                E::Lam(n, bi, t, b) | E::Pi(n, bi, t, b) => {
                    o.b(if matches!(node, E::Lam(..)) { 6 } else { 7 });
                    o.u(n.0 as u64);
                    o.b(bi_u8(bi));
                    o.u(t.0 as u64);
                    o.u(b.0 as u64);
                }
                E::Let(n, t, v, b, nd) => {
                    o.b(8);
                    o.u(n.0 as u64);
                    o.u(t.0 as u64);
                    o.u(v.0 as u64);
                    o.u(b.0 as u64);
                    o.b(nd as u8);
                }
                E::Nat(k) => {
                    o.b(9);
                    o.u(k);
                }
                E::BigNat(i) => {
                    o.b(10);
                    if i < self.bases.big {
                        o.b(0);
                        o.u(i as u64);
                    } else {
                        o.b(1);
                        o.bytes(&m.st.ex.bignats[i as usize].to_bytes_le());
                    }
                }
                E::Str(i) => {
                    o.b(11);
                    if i < self.bases.str_ {
                        o.b(0);
                        o.u(i as u64);
                    } else {
                        o.b(1);
                        o.bytes(m.st.ex.strs[i as usize].as_bytes());
                    }
                }
                E::Proj(n, crate::expr::ProjIndex::Small(i), x) => {
                    o.b(12);
                    o.u(n.0 as u64);
                    o.u(i as u64);
                    o.u(x.0 as u64);
                }
                E::Proj(n, crate::expr::ProjIndex::Big(i), x) => {
                    o.b(14);
                    o.u(n.0 as u64);
                    o.bytes(&m.st.ex.bignats[i as usize].to_bytes_le());
                    o.u(x.0 as u64);
                }
                E::MData(kv, x) => {
                    o.b(13);
                    let es = m.st.kv_entries(kv);
                    o.u(es.len() as u64);
                    for (k, v) in es {
                        o.u(k.0 as u64);
                        match v {
                            KVal::Str(s) => {
                                o.b(0);
                                o.bytes(s.as_bytes());
                            }
                            KVal::Bool(b) => {
                                o.b(1);
                                o.b(*b as u8);
                            }
                            KVal::Name(n) => {
                                o.b(2);
                                o.u(n.0 as u64);
                            }
                            KVal::Nat(k) => {
                                o.b(3);
                                o.bytes(&k.to_bytes_le());
                            }
                            KVal::Int(k) => {
                                o.b(4);
                                let (sign, mag) = k.to_bytes_le();
                                o.b((sign == Sign::Minus) as u8);
                                o.bytes(&mag);
                            }
                            KVal::Syntax(s) => {
                                o.b(5);
                                o.bytes(&bincode::serialize(s).expect("serialize syntax"));
                            }
                        }
                    }
                    o.u(x.0 as u64);
                }
            }
        }
    }
    fn opt_expr(&mut self, m: &Meta, e: Option<Expr>) {
        match e {
            Some(e) => {
                self.expr(m, e);
                self.rec.b(1);
                self.rec.u(e.0 as u64);
            }
            None => self.rec.b(0),
        }
    }
    fn rec_expr(&mut self, m: &Meta, e: Expr) {
        self.expr(m, e);
        self.rec.u(e.0 as u64);
    }
    /// Move the record under construction to the output, after the definitions it needs.
    fn flush_rec(&mut self) {
        self.out.buf.append(&mut self.rec.buf);
    }

    /// Write the state changes since the last sync.
    fn sync(&mut self, m: &mut Meta) {
        while self.n_fvars < m.fvars.len() {
            let i = self.n_fvars;
            let d = m.fvars[i].clone();
            self.name(m, d.name);
            self.rec.b(T_FVAR);
            self.rec.u(i as u64);
            self.rec.u(d.name.0 as u64);
            self.rec_expr(m, d.ty);
            self.opt_expr(m, d.val);
            self.rec.b(bi_u8(d.bi));
            self.rec.b(d.nondep as u8);
            self.rec.u(d.home.0 as u64);
            self.rec.b(d.inst as u8);
            self.flush_rec();
            self.n_fvars += 1;
        }
        while self.n_ctx < m.ctx_nodes.len() {
            let c = m.ctx_nodes[self.n_ctx];
            self.name(m, c.name);
            let o = &mut self.out;
            o.b(T_CTX);
            o.u(self.n_ctx as u64);
            o.u(c.fvar as u64);
            o.u(c.name.0 as u64);
            o.u(c.prev.0 as u64);
            o.u(c.len as u64);
            o.u(c.last_inst.0 as u64);
            self.n_ctx += 1;
        }
        while self.n_mvars < m.mvars.len() {
            let i = self.n_mvars;
            let d = m.mvars[i].clone();
            self.name(m, d.user_name);
            self.rec.b(T_MVAR);
            self.rec.u(i as u64);
            self.rec_expr(m, d.ty);
            self.rec.u(d.lctx.0 as u64);
            self.rec.b(kind_u8(d.kind));
            self.rec.u(d.depth as u64);
            self.rec.u(d.user_name.0 as u64);
            self.rec.u(d.num_scope_args as u64);
            self.rec.b(d.instance_typed as u8);
            self.flush_rec();
            self.n_mvars += 1;
        }
        while self.n_lmvars < m.lmvars.len() {
            let d = m.lmvars[self.n_lmvars];
            self.name(m, d.order.lean_name);
            let o = &mut self.out;
            o.b(T_LMVAR);
            o.u(self.n_lmvars as u64);
            o.u(d.depth as u64);
            o.u(d.order.created_after as u64);
            o.u(d.order.lean_name.0 as u64);
            self.n_lmvars += 1;
        }
        let mut dm = std::mem::take(&mut m.dirty_m);
        dm.sort_unstable();
        dm.dedup();
        for &i in &dm {
            if i as usize >= m.mvars.len() {
                continue;
            }
            self.rec.b(T_ASSIGN);
            self.rec.u(i as u64);
            self.opt_expr(m, m.massign[i as usize]);
            self.flush_rec();
            self.rec.b(T_DELAYED);
            self.rec.u(i as u64);
            match m.dassign.get(&i) {
                Some(d) => {
                    self.rec.b(1);
                    self.rec.u(d.fvars.len() as u64);
                    for &x in &d.fvars {
                        self.rec.u(x as u64);
                    }
                    self.rec.u(d.pending as u64);
                }
                None => self.rec.b(0),
            }
            self.flush_rec();
            self.out.b(T_KIND);
            self.out.u(i as u64);
            self.out.b(kind_u8(m.mvars[i as usize].kind));
        }
        dm.clear();
        m.dirty_m = dm;
        let mut dl = std::mem::take(&mut m.dirty_l);
        dl.sort_unstable();
        dl.dedup();
        for &i in &dl {
            if i as usize >= m.lmvars.len() {
                continue;
            }
            let a = m.lassign[i as usize];
            if let Some(l) = a {
                self.level(m, l);
            }
            let o = &mut self.out;
            o.b(T_LASSIGN);
            o.u(i as u64);
            match a {
                Some(l) => {
                    o.b(1);
                    o.u(l.0 as u64);
                }
                None => o.b(0),
            }
        }
        dl.clear();
        m.dirty_l = dl;
        let pp: Vec<(u32, u32)> = m.postponed.iter().map(|p| (p.lhs.0, p.rhs.0)).collect();
        if pp != self.postponed {
            for p in &m.postponed {
                self.level(m, p.lhs);
                self.level(m, p.rhs);
            }
            let o = &mut self.out;
            o.b(T_POSTPONED);
            o.u(pp.len() as u64);
            for &(a, b) in &pp {
                o.u(a as u64);
                o.u(b as u64);
            }
            self.postponed = pp;
        }
        let scope = (m.active_ns.clone(), m.local_insts.clone(), m.erased_insts.clone());
        if self.scope.as_ref() != Some(&scope) {
            for ns in [&scope.0, &scope.2] {
                for &n in ns {
                    self.name(m, n);
                }
            }
            for &(n, _) in &scope.1 {
                self.name(m, n);
            }
            let o = &mut self.out;
            o.b(T_SCOPE);
            o.u(scope.0.len() as u64);
            for &n in &scope.0 {
                o.u(n.0 as u64);
            }
            o.u(scope.1.len() as u64);
            for &(n, prio) in &scope.1 {
                o.u(n.0 as u64);
                o.u(prio as u64);
            }
            o.u(scope.2.len() as u64);
            for &n in &scope.2 {
                o.u(n.0 as u64);
            }
            self.scope = Some(scope);
        }
        for c in m.aux.iter().skip(self.n_aux) {
            let (value, kind) = match &c.kind {
                Kind::Def { value, hints: Hints::Opaque, .. } => (*value, 0),
                Kind::Def { value, hints: Hints::Abbrev, .. } => (*value, 1),
                Kind::Def { value, hints: Hints::Regular(h), .. } => (*value, 2 + *h as u64),
                Kind::Thm { value, .. } => (value.expect_ready(), u64::MAX),
                Kind::Opaque { value, .. } => (*value, u64::MAX - 1),
                // The type stands in for the value an axiom lacks.
                Kind::Axiom => (c.ty, u64::MAX - 2),
                _ => panic!("query log: an auxiliary declaration is a definition, theorem, opaque constant or axiom"),
            };
            self.name(m, c.name);
            for &p in &c.lparams {
                self.name(m, p);
            }
            self.expr(m, c.ty);
            self.expr(m, value);
            let o = &mut self.out;
            o.b(T_AUX);
            o.u(c.name.0 as u64);
            o.u(c.lparams.len() as u64);
            for &p in &c.lparams {
                o.u(p.0 as u64);
            }
            o.u(c.ty.0 as u64);
            o.u(value.0 as u64);
            o.u(kind);
        }
        self.n_aux = m.aux.len();
    }

    fn write_file(&mut self) {
        if self.out.buf.is_empty() {
            return;
        }
        let path = self.dir.join(format!("{:04}.qlog", self.index));
        let mut f = std::fs::File::create(path).expect("query log file");
        f.write_all(&self.out.buf).unwrap();
        self.bytes += self.out.buf.len() as u64;
        self.out.buf.clear();
    }
}

impl Meta {
    fn qlog_armed(&self) -> bool {
        self.qlog.is_some() && self.qdepth == 0
    }

    /// Start the log of declaration `index`, after the core is reset for it.
    pub fn qlog_start(&mut self, index: usize) {
        let Some(mut q) = self.qlog.take() else { return };
        q.write_file();
        q.index = index;
        q.bases = bases(self, q.name_base);
        q.names.clear();
        q.levels.clear();
        q.lists.clear();
        q.exprs.clear();
        q.n_fvars = self.fvars.len();
        q.n_ctx = self.ctx_nodes.len();
        q.n_mvars = self.mvars.len();
        q.n_lmvars = self.lmvars.len();
        q.n_aux = 0;
        q.postponed.clear();
        q.scope = None;
        self.dirty_m.clear();
        self.dirty_l.clear();
        self.track = true;
        let b = q.bases;
        let o = &mut q.out;
        o.b(T_DECL);
        o.u(index as u64);
        for x in [b.name, b.level, b.list, b.expr, b.str_, b.big] {
            o.u(x as u64);
        }
        o.u(q.n_fvars as u64);
        o.u(q.n_ctx as u64);
        let hidden: Vec<Name> = self.hidden_names().collect();
        for &h in &hidden {
            q.name(self, h);
        }
        q.out.b(T_HIDDEN);
        q.out.u(hidden.len() as u64);
        for &h in &hidden {
            q.out.u(h.0 as u64);
        }
        self.qlog = Some(q);
    }
    pub fn qlog_finish(&mut self) {
        if let Some(q) = self.qlog.as_mut() {
            q.write_file();
        }
    }

    fn q_begin(&mut self, kind: u8, ins: &[Expr]) {
        let mut q = self.qlog.take().unwrap();
        q.sync(self);
        q.queries += 1;
        q.rec.b(T_QUERY);
        q.rec.b(kind);
        q.rec.b(tr_u8(self.transparency));
        q.rec.u(self.cfg.bits() as u64 | (!self.opts.canon_instances as u64) << 32);
        q.rec.b(self.opts.defeq_options_key());
        q.rec.u(self.depth as u64);
        q.rec.b(self.allow_level_assign as u8);
        q.rec.u(self.lctx.0 as u64);
        q.rec.u(self.synth.pending_depth as u64);
        q.rec.u(self.opts.max_synth_pending_depth as u64);
        q.rec.u(self.fresh);
        q.rec.u(ins.len() as u64);
        for &e in ins {
            q.rec_expr(self, e);
        }
        q.flush_rec();
        self.qlog = Some(q);
        self.qdepth += 1;
    }

    fn q_end(&mut self, a: Answer) {
        self.qdepth -= 1;
        let mut q = self.qlog.take().unwrap();
        q.rec.b(T_RESULT);
        let err = |q: &mut QLog, x: &Ex| match err_tag(x) {
            1 => {
                q.rec.b(1);
                q.rec.bytes(x.message().expect("an error's message").native_text().as_bytes());
            }
            tag => q.rec.b(tag),
        };
        match a {
            Answer::Bool(r) => match r {
                Ok(b) => {
                    q.rec.b(0);
                    q.rec.b(*b as u8);
                }
                Err(x) => err(&mut q, x),
            },
            Answer::Expr(e) => {
                q.rec.b(0);
                q.rec_expr(self, e);
            }
            Answer::RExpr(r) => match r {
                Ok(e) => {
                    q.rec.b(0);
                    q.rec_expr(self, *e);
                }
                Err(x) => err(&mut q, x),
            },
            Answer::ROpt(r) => match r {
                Ok(e) => {
                    q.rec.b(0);
                    q.opt_expr(self, *e);
                }
                Err(x) => err(&mut q, x),
            },
        }
        q.flush_rec();
        q.sync(self);
        q.out.b(T_END);
        self.qlog = Some(q);
    }

    pub fn q_defeq(&mut self, t: Expr, s: Expr) -> Option<R<bool>> {
        if !self.qlog_armed() {
            return None;
        }
        self.q_begin(Q_DEFEQ, &[t, s]);
        let r = self.is_def_eq(t, s);
        self.q_end(Answer::Bool(&r));
        Some(r)
    }
    pub fn q_whnf(&mut self, e: Expr) -> Option<R<Expr>> {
        if !self.qlog_armed() {
            return None;
        }
        self.q_begin(Q_WHNF, &[e]);
        let r = self.whnf(e);
        self.q_end(Answer::RExpr(&r));
        Some(r)
    }
    pub fn q_infer(&mut self, e: Expr) -> Option<R<Expr>> {
        if !self.qlog_armed() {
            return None;
        }
        self.q_begin(Q_INFER, &[e]);
        let r = self.infer(e);
        self.q_end(Answer::RExpr(&r));
        Some(r)
    }
    pub fn q_imv(&mut self, e: Expr) -> Option<Expr> {
        if !self.qlog_armed() {
            return None;
        }
        self.q_begin(Q_IMV, &[e]);
        let r = self.instantiate_mvars(e);
        self.q_end(Answer::Expr(r));
        Some(r)
    }
    pub fn q_synth(&mut self, ty: Expr) -> Option<R<Option<Expr>>> {
        if !self.qlog_armed() {
            return None;
        }
        self.q_begin(Q_SYNTH, &[ty]);
        let r = self.synth_instance(ty);
        self.q_end(Answer::ROpt(&r));
        Some(r)
    }
}

// Reading.

struct Dec<'a> {
    b: &'a [u8],
    p: usize,
}

impl Dec<'_> {
    fn u(&mut self) -> u64 {
        let mut x = 0u64;
        let mut s = 0;
        loop {
            let c = self.b[self.p];
            self.p += 1;
            x |= ((c & 0x7f) as u64) << s;
            if c & 0x80 == 0 {
                return x;
            }
            s += 7;
        }
    }
    fn u32(&mut self) -> u32 {
        self.u() as u32
    }
    fn b(&mut self) -> u8 {
        let c = self.b[self.p];
        self.p += 1;
        c
    }
    fn bytes(&mut self) -> &[u8] {
        let n = self.u() as usize;
        let s = &self.b[self.p..self.p + n];
        self.p += n;
        s
    }
    fn done(&self) -> bool {
        self.p >= self.b.len()
    }
}

/// Maps from a log's ids to the replaying core's.
struct Ids {
    bases: Bases,
    names: FxHashMap<u32, Name>,
    levels: FxHashMap<u32, Level>,
    lists: FxHashMap<u32, Levels>,
    exprs: FxHashMap<u32, Expr>,
}

impl Ids {
    fn name(&self, x: u32) -> Name {
        if x < self.bases.name { Name(x) } else { self.names[&x] }
    }
    fn level(&self, x: u32) -> Level {
        if x < self.bases.level { Level(x) } else { self.levels[&x] }
    }
    fn list(&self, x: u32) -> Levels {
        if x < self.bases.list { Levels(x) } else { self.lists[&x] }
    }
    fn expr(&self, x: u32) -> Expr {
        if x < self.bases.expr { Expr(x) } else { self.exprs[&x] }
    }
}

/// A logged answer, in the replaying core's terms.
#[derive(PartialEq, Debug)]
enum Res {
    Bool(bool),
    Expr(Expr),
    Opt(Option<Expr>),
    Err(u8),
}

/// One state change, in the replaying core's terms.
enum Change {
    FVar(usize, FVarDecl),
    Ctx(usize, CtxNode),
    MVar(usize, MVarDecl),
    LMVar(usize, LMVarDecl),
    Assign(u32, Option<Expr>),
    LAssign(u32, Option<Level>),
    Delayed(u32, Option<Delayed>),
    Kind(u32, MKind),
    Postponed(Vec<Postponed>),
    Scope(Vec<Name>, Vec<(Name, u32)>, Vec<Name>),
    Aux(Const),
}

struct Query {
    kind: u8,
    transparency: Transparency,
    cfg: u64,
    opts: u8,
    depth: u32,
    allow_level_assign: bool,
    lctx: Ctx,
    pending_depth: u32,
    max_pending_depth: u32,
    fresh: u64,
    ins: Vec<Expr>,
}

#[derive(Default, Clone, Copy)]
pub struct KindStats {
    pub count: u64,
    pub instructions: u64,
    pub result_mismatch: u64,
    pub state_mismatch: u64,
    /// Of the mismatches, those whose results and assignments are definitionally equal to the logged ones.
    pub result_defeq: u64,
    pub state_defeq: u64,
}

#[derive(Default)]
pub struct Stats {
    pub kinds: [KindStats; 5],
    pub decls: u64,
    pub first_mismatches: Vec<String>,
    pub first_defeq: Vec<String>,
    /// With `LEAP_REUSE`: work that recurs across declarations.
    pub reuse: Option<Reuse>,
}

/// Work that recurs across declarations, by replay instructions: per kind, queries on inputs without free
/// variables or metavariables (for instance problems: with or without local instances), and instance problems
/// up to renaming of free variables and metavariables (with the local instances and the types of those
/// variables); and of each, the queries an earlier declaration already put.
#[derive(Default)]
pub struct Reuse {
    seen: FxHashMap<(u8, u64, u64), u64>,
    pub closed: [(u64, u64); 7],
    pub repeated: [(u64, u64); 7],
    memo: FxHashMap<Expr, u64>,
    decl: u64,
    /// When given, the module of each declaration: only reuse within a module counts.
    pub modules: Option<Vec<u64>>,
}

const REUSE_ROWS: [&str; 7] = [
    "isDefEq",
    "whnf",
    "inferType",
    "instantiateMVars",
    "synthInstance (no local instances)",
    "synthInstance (local instances)",
    "synthInstance up to renaming",
];

fn mix(h: u64, x: u64) -> u64 {
    (h ^ x).wrapping_mul(0x100_0000_01b3).rotate_left(17) ^ 0x9e37_79b9_7f4a_7c15
}
fn level_hash(m: &Meta, l: Level) -> u64 {
    match m.st.lv.get(l) {
        LNode::Zero => 1,
        LNode::Succ(a) => mix(2, level_hash(m, a)),
        LNode::Max(a, b) => mix(mix(3, level_hash(m, a)), level_hash(m, b)),
        LNode::IMax(a, b) => mix(mix(4, level_hash(m, a)), level_hash(m, b)),
        LNode::Param(n) => mix(5, n.0 as u64),
        LNode::MVar(i) => mix(6, i as u64),
    }
}
/// A hash of `e`'s structure that is the same in every declaration (names are shared, levels and terms are not).
fn term_hash(m: &Meta, e: Expr, memo: &mut FxHashMap<Expr, u64>) -> u64 {
    if let Some(&h) = memo.get(&e) {
        return h;
    }
    let h = match m.st.get(e) {
        E::BVar(i) => mix(11, i as u64),
        E::FVar(i) => mix(12, i as u64),
        E::MVar(i) => mix(13, i as u64),
        E::Sort(l) => mix(14, level_hash(m, l)),
        E::Const(n, us) => m.st.lv.list_get(us).iter().fold(mix(15, n.0 as u64), |h, &l| mix(h, level_hash(m, l))),
        E::App(f, a) => mix(mix(16, term_hash(m, f, memo)), term_hash(m, a, memo)),
        E::Lam(_, bi, t, b) => mix(mix(mix(17, bi_u8(bi) as u64), term_hash(m, t, memo)), term_hash(m, b, memo)),
        E::Pi(_, bi, t, b) => mix(mix(mix(18, bi_u8(bi) as u64), term_hash(m, t, memo)), term_hash(m, b, memo)),
        E::Let(_, t, v, b, _) => mix(mix(mix(19, term_hash(m, t, memo)), term_hash(m, v, memo)), term_hash(m, b, memo)),
        E::Nat(k) => mix(20, k),
        E::BigNat(i) => mix(21, m.st.ex.bignats[i as usize].iter_u64_digits().fold(0, mix)),
        E::Str(i) => mix(22, m.st.ex.strs[i as usize].bytes().fold(0u64, |h, b| mix(h, b as u64))),
        E::Proj(n, i, x) => mix(mix(mix(23, n.0 as u64), m.st.ex.proj_index_hash(i)), term_hash(m, x, memo)),
        E::MData(kv, x) => mix(mix(24, kv_hash(m, kv)), term_hash(m, x, memo)),
    };
    memo.insert(e, h);
    h
}
/// A hash of `e` with free variables and metavariables numbered by first occurrence (in `vars`).
fn canon_hash(m: &Meta, e: Expr, vars: &mut Vec<(bool, u32)>) -> u64 {
    if !m.st.ex.has_fvar(e) && !m.st.ex.has_any_mvar(e) {
        return term_hash(m, e, &mut FxHashMap::default());
    }
    let var = |fv: bool, i: u32, vars: &mut Vec<(bool, u32)>| match vars.iter().position(|&v| v == (fv, i)) {
        Some(k) => k as u64,
        None => {
            vars.push((fv, i));
            vars.len() as u64 - 1
        }
    };
    match m.st.get(e) {
        E::FVar(i) => mix(31, var(true, i, vars)),
        E::MVar(i) => mix(32, var(false, i, vars)),
        E::Sort(l) => mix(14, level_canon(m, l)),
        E::Const(n, us) => m.st.lv.list_get(us).iter().fold(mix(15, n.0 as u64), |h, &l| mix(h, level_canon(m, l))),
        E::App(f, a) => {
            let hf = canon_hash(m, f, vars);
            mix(mix(16, hf), canon_hash(m, a, vars))
        }
        E::Lam(_, bi, t, b) | E::Pi(_, bi, t, b) => {
            let ht = canon_hash(m, t, vars);
            let k = if matches!(m.st.get(e), E::Lam(..)) { 17 } else { 18 };
            mix(mix(mix(k, bi_u8(bi) as u64), ht), canon_hash(m, b, vars))
        }
        E::Let(_, t, v, b, _) => {
            let ht = canon_hash(m, t, vars);
            let hv = canon_hash(m, v, vars);
            mix(mix(mix(19, ht), hv), canon_hash(m, b, vars))
        }
        E::Proj(n, i, x) => mix(mix(mix(23, n.0 as u64), m.st.ex.proj_index_hash(i)), canon_hash(m, x, vars)),
        E::MData(kv, x) => mix(mix(24, kv_hash(m, kv)), canon_hash(m, x, vars)),
        _ => term_hash(m, e, &mut FxHashMap::default()),
    }
}
/// A hash of a metadata map's entries, in order.
fn kv_hash(m: &Meta, kv: KV) -> u64 {
    let bytes = |h: u64, b: &[u8]| b.iter().fold(h, |h, &b| mix(h, b as u64));
    m.st.kv_entries(kv).iter().fold(25, |h, (k, v)| {
        let h = mix(h, k.0 as u64);
        match v {
            KVal::Str(s) => bytes(mix(h, 0), s.as_bytes()),
            KVal::Bool(b) => mix(mix(h, 1), *b as u64),
            KVal::Name(n) => mix(mix(h, 2), n.0 as u64),
            KVal::Nat(k) => bytes(mix(h, 3), &k.to_bytes_le()),
            KVal::Int(k) => bytes(mix(h, 4), &k.to_signed_bytes_le()),
            KVal::Syntax(s) => bytes(mix(h, 5), &bincode::serialize(s).expect("serialize syntax")),
        }
    })
}
/// Universe metavariables count alike.
fn level_canon(m: &Meta, l: Level) -> u64 {
    match m.st.lv.get(l) {
        LNode::MVar(_) => 6,
        LNode::Succ(a) => mix(2, level_canon(m, a)),
        LNode::Max(a, b) => mix(mix(3, level_canon(m, a)), level_canon(m, b)),
        LNode::IMax(a, b) => mix(mix(4, level_canon(m, a)), level_canon(m, b)),
        _ => level_hash(m, l),
    }
}

impl Reuse {
    fn count(&mut self, row: usize, key: (u8, u64, u64), instr: u64, decl: u64) {
        let key = match &self.modules {
            Some(ms) => (key.0, mix(key.1, ms[decl as usize]), key.2),
            None => key,
        };
        self.closed[row].0 += 1;
        self.closed[row].1 += instr;
        match self.seen.get(&key) {
            Some(&d) if d != decl => {
                self.repeated[row].0 += 1;
                self.repeated[row].1 += instr;
            }
            Some(_) => {}
            None => {
                self.seen.insert(key, decl);
            }
        }
    }
    fn record(&mut self, m: &Meta, q: &Query, instr: u64, decl: u64) {
        if self.decl != decl {
            self.memo.clear();
            self.decl = decl;
        }
        let conf = (q.transparency as u64) << 8 | q.cfg;
        if q.kind == Q_SYNTH {
            let mut vars = Vec::new();
            let mut h = canon_hash(m, q.ins[0], &mut vars);
            for x in m.ctx_insts(q.lctx) {
                h = mix(h, canon_hash(m, m.fvars[x as usize].ty, &mut vars));
            }
            let mut k = 0;
            while k < vars.len() {
                let (fv, i) = vars[k];
                let t = if fv { m.fvars[i as usize].ty } else { m.mvars[i as usize].ty };
                h = mix(h, canon_hash(m, t, &mut vars));
                k += 1;
            }
            self.count(6, (9, mix(h, conf), 0), instr, decl);
        }
        if q.ins.iter().any(|&e| m.st.ex.has_fvar(e) || m.st.ex.has_any_mvar(e)) {
            return;
        }
        let mut h = 0;
        for &e in &q.ins {
            h = mix(h, term_hash(m, e, &mut self.memo));
        }
        let mut row = q.kind as usize;
        let mut insts = 0;
        if q.kind == Q_SYNTH {
            let li = m.ctx_insts(q.lctx);
            if !li.is_empty() {
                row = 5;
                for x in li {
                    insts = mix(insts, term_hash(m, m.fvars[x as usize].ty, &mut self.memo));
                }
            }
        }
        self.count(row, (q.kind, mix(h, conf), insts), instr, decl);
    }
    pub fn print(&self) {
        eprintln!("{:<36} {:>9} {:>10} {:>14} {:>10}", "recurring work", "count", "instr (M)", "earlier decl", "instr (M)");
        for (i, name) in REUSE_ROWS.iter().enumerate() {
            let (c, r) = (self.closed[i], self.repeated[i]);
            eprintln!("{:<36} {:>9} {:>10.1} {:>14} {:>10.1}", name, c.0, c.1 as f64 / 1e6, r.0, r.1 as f64 / 1e6);
        }
    }
}

/// Replay one declaration's log on the core `c`, checking each answer and state change
/// exactly.
/// `names` is the number of names `m` had right after loading its environment.
pub fn replay_file(c: &mut Meta, names: u32, bytes: &[u8], stats: &mut Stats) {
    let mut d = Dec { b: bytes, p: 0 };
    assert_eq!(d.b(), T_DECL);
    let index = d.u();
    let mut bs = [0u32; 6];
    for x in bs.iter_mut() {
        *x = d.u32();
    }
    let bases_logged = Bases { name: bs[0], level: bs[1], list: bs[2], expr: bs[3], str_: bs[4], big: bs[5] };
    let (n_fvars, n_ctx) = (d.u() as usize, d.u() as usize);
    Core::reset(c);
    let m = &mut *c;
    m.track = true;
    assert_eq!(bases(m, names), bases_logged, "log {index} was written against a different environment");
    assert_eq!((m.fvars.len(), m.ctx_nodes.len()), (n_fvars, n_ctx));
    let mut ids = Ids { bases: bases_logged, names: FxHashMap::default(), levels: FxHashMap::default(), lists: FxHashMap::default(), exprs: FxHashMap::default() };
    let mut lens = (m.fvars.len(), m.ctx_nodes.len(), m.mvars.len(), m.lmvars.len());
    stats.decls += 1;
    while !d.done() {
        let t = d.b();
        if t == T_QUERY {
            let q = read_query(&mut d, &ids);
            // The definitions the answer needs, then the answer and the changes.
            let mut res = None;
            let mut changes = Vec::new();
            loop {
                let t = d.b();
                match t {
                    T_RESULT => res = Some(read_res(&mut d, &ids, q.kind)),
                    T_END => break,
                    _ => {
                        if let Some(ch) = read_rec(t, &mut d, c, &mut ids) {
                            changes.push(ch);
                        }
                    }
                }
            }
            run_query(c, &q, res.unwrap(), changes, &mut lens, stats, index);
        } else if t == T_HIDDEN {
            let n = d.u() as usize;
            let hidden: Vec<Name> = (0..n).map(|_| ids.name(d.u32())).collect();
            c.set_hidden_names(&hidden);
        } else if let Some(ch) = read_rec(t, &mut d, c, &mut ids) {
            apply(c, ch, &mut lens);
        }
    }
}

fn read_query(d: &mut Dec, ids: &Ids) -> Query {
    let kind = d.b();
    let transparency = tr_of(d.b());
    let cfg = d.u();
    let opts = d.b();
    let depth = d.u32();
    let allow_level_assign = d.b() != 0;
    let lctx = Ctx(d.u32());
    let pending_depth = d.u32();
    let max_pending_depth = d.u32();
    let fresh = d.u();
    let n = d.u() as usize;
    let ins = (0..n).map(|_| ids.expr(d.u32())).collect();
    Query { kind, transparency, cfg, opts, depth, allow_level_assign, lctx, pending_depth, max_pending_depth, fresh, ins }
}

fn read_res(d: &mut Dec, ids: &Ids, kind: u8) -> Res {
    match d.b() {
        0 => match kind {
            Q_DEFEQ => Res::Bool(d.b() != 0),
            Q_SYNTH => Res::Opt(if d.b() != 0 { Some(ids.expr(d.u32())) } else { None }),
            _ => Res::Expr(ids.expr(d.u32())),
        },
        1 => {
            d.bytes();
            Res::Err(1)
        }
        e => Res::Err(e),
    }
}

/// Read one non-query record: definitions are made at once, state changes returned.
fn read_rec(t: u8, d: &mut Dec, m: &mut Meta, ids: &mut Ids) -> Option<Change> {
    match t {
        T_NAME => {
            let id = d.u32();
            let pre = ids.name(d.u32());
            let p = match d.b() {
                0 => {
                    let s = std::str::from_utf8(d.bytes()).unwrap().to_string();
                    Part::Str(m.st.names.sym(&s))
                }
                _ => Part::Num(d.u()),
            };
            let n = m.st.names.mk(pre, p);
            ids.names.insert(id, n);
            None
        }
        T_LEVEL => {
            let id = d.u32();
            let node = match d.b() {
                0 => LNode::Zero,
                1 => LNode::Succ(ids.level(d.u32())),
                2 => {
                    let a = ids.level(d.u32());
                    LNode::Max(a, ids.level(d.u32()))
                }
                3 => {
                    let a = ids.level(d.u32());
                    LNode::IMax(a, ids.level(d.u32()))
                }
                4 => LNode::Param(ids.name(d.u32())),
                _ => LNode::MVar(d.u32()),
            };
            let l = m.st.lv.mk(node);
            ids.levels.insert(id, l);
            None
        }
        T_LIST => {
            let id = d.u32();
            let n = d.u() as usize;
            let v: Vec<Level> = (0..n).map(|_| ids.level(d.u32())).collect();
            let l = m.st.lv.list(&v);
            ids.lists.insert(id, l);
            None
        }
        T_EXPR => {
            let id = d.u32();
            let node = match d.b() {
                0 => E::BVar(d.u32()),
                1 => E::FVar(d.u32()),
                2 => E::MVar(d.u32()),
                3 => E::Sort(ids.level(d.u32())),
                4 => {
                    let n = ids.name(d.u32());
                    E::Const(n, ids.list(d.u32()))
                }
                5 => {
                    let f = ids.expr(d.u32());
                    E::App(f, ids.expr(d.u32()))
                }
                k @ (6 | 7) => {
                    let n = ids.name(d.u32());
                    let bi = bi_of(d.b());
                    let t = ids.expr(d.u32());
                    let b = ids.expr(d.u32());
                    if k == 6 { E::Lam(n, bi, t, b) } else { E::Pi(n, bi, t, b) }
                }
                8 => {
                    let n = ids.name(d.u32());
                    let t = ids.expr(d.u32());
                    let v = ids.expr(d.u32());
                    let b = ids.expr(d.u32());
                    E::Let(n, t, v, b, d.b() != 0)
                }
                9 => E::Nat(d.u()),
                10 => {
                    if d.b() == 0 {
                        E::BigNat(d.u32())
                    } else {
                        let v = BigUint::from_bytes_le(d.bytes());
                        E::BigNat(m.st.ex.bignats.intern(v))
                    }
                }
                11 => {
                    if d.b() == 0 {
                        E::Str(d.u32())
                    } else {
                        let s = std::str::from_utf8(d.bytes()).unwrap();
                        E::Str(m.st.ex.strs.intern(s.into()))
                    }
                }
                12 => {
                    let n = ids.name(d.u32());
                    let i = d.u32();
                    E::Proj(n, crate::expr::ProjIndex::Small(i), ids.expr(d.u32()))
                }
                13 => {
                    let es: Vec<(Name, KVal)> = (0..d.u())
                        .map(|_| {
                            let k = ids.name(d.u32());
                            let v = match d.b() {
                                0 => KVal::Str(std::str::from_utf8(d.bytes()).unwrap().into()),
                                1 => KVal::Bool(d.b() != 0),
                                2 => KVal::Name(ids.name(d.u32())),
                                3 => KVal::Nat(BigUint::from_bytes_le(d.bytes())),
                                4 => {
                                    let sign = if d.b() != 0 { Sign::Minus } else { Sign::Plus };
                                    KVal::Int(BigInt::from_bytes_le(sign, d.bytes()))
                                }
                                5 => KVal::Syntax(bincode::deserialize(d.bytes()).expect("query log syntax")),
                                _ => panic!("unknown query log metadata value"),
                            };
                            (k, v)
                        })
                        .collect();
                    E::MData(m.st.kv(&es), ids.expr(d.u32()))
                }
                14 => {
                    let n = ids.name(d.u32());
                    let i = m.st.ex.proj_index(BigUint::from_bytes_le(d.bytes()));
                    E::Proj(n, i, ids.expr(d.u32()))
                }
                _ => unreachable!("query log: bad term tag"),
            };
            let e = m.st.mk(node);
            ids.exprs.insert(id, e);
            None
        }
        T_FVAR => {
            let i = d.u() as usize;
            let name = ids.name(d.u32());
            let ty = ids.expr(d.u32());
            let val = if d.b() != 0 { Some(ids.expr(d.u32())) } else { None };
            let bi = bi_of(d.b());
            let nondep = d.b() != 0;
            let home = Ctx(d.u32());
            let inst = d.b() != 0;
            Some(Change::FVar(i, FVarDecl { name, ty, val, bi, nondep, home, inst, kind: Default::default() }))
        }
        T_CTX => {
            let i = d.u() as usize;
            let fvar = d.u32();
            let name = ids.name(d.u32());
            let prev = Ctx(d.u32());
            let len = d.u32();
            let last_inst = Ctx(d.u32());
            Some(Change::Ctx(i, CtxNode { fvar, name, prev, len, last_inst, run: Ctx(i as u32), jump: Ctx(0) }))
        }
        T_MVAR => {
            let i = d.u() as usize;
            let ty = ids.expr(d.u32());
            let lctx = Ctx(d.u32());
            let kind = kind_of(d.b());
            let depth = d.u32();
            let user_name = ids.name(d.u32());
            let num_scope_args = d.u32();
            let instance_typed = d.b() != 0;
            Some(Change::MVar(i, MVarDecl { ty, lctx, kind, depth, user_name, num_scope_args, instance_typed }))
        }
        T_LMVAR => {
            let i = d.u() as usize;
            let depth = d.u32();
            let created_after = d.u32();
            let lean_name = ids.name(d.u32());
            Some(Change::LMVar(i, LMVarDecl { depth, order: crate::meta::LMVarOrder { created_after, lean_name } }))
        }
        T_ASSIGN => {
            let i = d.u32();
            let v = if d.b() != 0 { Some(ids.expr(d.u32())) } else { None };
            Some(Change::Assign(i, v))
        }
        T_LASSIGN => {
            let i = d.u32();
            let v = if d.b() != 0 { Some(ids.level(d.u32())) } else { None };
            Some(Change::LAssign(i, v))
        }
        T_DELAYED => {
            let i = d.u32();
            let v = if d.b() != 0 {
                let n = d.u() as usize;
                let fvars = (0..n).map(|_| d.u32()).collect();
                Some(Delayed { fvars, pending: d.u32() })
            } else {
                None
            };
            Some(Change::Delayed(i, v))
        }
        T_KIND => {
            let i = d.u32();
            Some(Change::Kind(i, kind_of(d.b())))
        }
        T_POSTPONED => {
            let n = d.u() as usize;
            let v = (0..n)
                .map(|_| {
                    let lhs = ids.level(d.u32());
                    Postponed::native(lhs, ids.level(d.u32()), crate::syntax::Syntax::missing(), None)
                })
                .collect();
            Some(Change::Postponed(v))
        }
        T_AUX => {
            let name = ids.name(d.u32());
            let n = d.u() as usize;
            let lparams = (0..n).map(|_| ids.name(d.u32())).collect();
            let ty = ids.expr(d.u32());
            let value = ids.expr(d.u32());
            let kind = match d.u() {
                0 => Kind::Def { value, hints: Hints::Opaque, all: Block::Alone, partial: false },
                1 => Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false },
                u64::MAX => Kind::Thm { value: value.into(), all: Block::Alone },
                k if k == u64::MAX - 1 => Kind::Opaque { value, all: Block::Alone },
                k if k == u64::MAX - 2 => Kind::Axiom,
                h => Kind::Def { value, hints: Hints::Regular((h - 2) as u32), all: Block::Alone, partial: false },
            };
            Some(Change::Aux(Const { name, lparams, ty, kind, unsafe_: false }))
        }
        T_SCOPE => {
            let rd = |d: &mut Dec| -> Vec<Name> {
                let n = d.u() as usize;
                (0..n).map(|_| ids.name(d.u32())).collect()
            };
            let a = rd(d);
            let n = d.u() as usize;
            let l = (0..n).map(|_| (ids.name(d.u32()), d.u32())).collect();
            let e = rd(d);
            Some(Change::Scope(a, l, e))
        }
        _ => panic!("query log: unknown record {t}"),
    }
}

/// Apply a logged change; `lens` tracks the logged lengths of the growing vectors.
fn apply(m: &mut Meta, c: Change, lens: &mut (usize, usize, usize, usize)) {
    fn put<T>(v: &mut Vec<T>, i: usize, x: T) {
        if i < v.len() {
            v[i] = x;
        } else {
            assert_eq!(i, v.len(), "query log: gap in a declaration vector");
            v.push(x);
        }
    }
    match c {
        Change::FVar(i, x) => {
            m.clear_ctx_membership();
            put(&mut m.fvars, i, x);
            lens.0 = lens.0.max(i + 1);
        }
        Change::Ctx(i, mut x) => {
            m.clear_ctx_membership();
            x.index(&m.ctx_nodes, Ctx(i as u32));
            put(&mut m.ctx_nodes, i, x);
            lens.1 = lens.1.max(i + 1);
        }
        Change::MVar(i, x) => {
            put(&mut m.mvars, i, x);
            if i >= m.massign.len() {
                m.massign.resize(i + 1, None);
            }
            m.massign[i] = None;
            m.dassign.remove(&(i as u32));
            lens.2 = lens.2.max(i + 1);
        }
        Change::LMVar(i, decl) => {
            put(&mut m.lmvars, i, decl);
            if i >= m.lassign.len() {
                m.lassign.resize(i + 1, None);
            }
            m.lassign[i] = None;
            lens.3 = lens.3.max(i + 1);
        }
        Change::Assign(i, v) => m.massign[i as usize] = v,
        Change::LAssign(i, v) => m.lassign[i as usize] = v,
        Change::Delayed(i, v) => match v {
            Some(v) => {
                m.dassign.insert(i, v);
            }
            None => {
                m.dassign.remove(&i);
            }
        },
        Change::Kind(i, k) => m.mvars[i as usize].kind = k,
        Change::Postponed(v) => m.postponed = v,
        Change::Scope(a, l, e) => m.set_scope(&a, &l, &e),
        Change::Aux(c) => m.aux.push(c, crate::modules::Exported::AsIs),
    }
    m.bump_epoch();
}

fn run_query(c: &mut Meta, q: &Query, logged: Res, changes: Vec<Change>, lens: &mut (usize, usize, usize, usize), stats: &mut Stats, index: u64) {
    let m = &mut *c;
    m.transparency = q.transparency;
    m.cfg = crate::meta::defeq::Cfg::of_bits(q.cfg as u32);
    m.opts.set_defeq_options_key(q.opts);
    m.opts.canon_instances = q.cfg & (1 << 32) == 0;
    m.depth = q.depth;
    m.native_mctx_scopes.clear();
    m.allow_level_assign = q.allow_level_assign;
    m.lctx = q.lctx;
    m.synth.pending_depth = q.pending_depth;
    m.opts.max_synth_pending_depth = q.max_pending_depth;
    m.fresh = q.fresh;
    m.dirty_m.clear();
    m.dirty_l.clear();
    let saved = m.save();
    let i0 = crate::instr::count();
    let got = match q.kind {
        Q_DEFEQ => match Core::is_def_eq(c, q.ins[0], q.ins[1]) {
            Ok(b) => Res::Bool(b),
            Err(x) => Res::Err(err_tag(&x)),
        },
        Q_WHNF => match Core::whnf(c, q.ins[0]) {
            Ok(e) => Res::Expr(e),
            Err(x) => Res::Err(err_tag(&x)),
        },
        Q_INFER => match Core::infer(c, q.ins[0]) {
            Ok(e) => Res::Expr(e),
            Err(x) => Res::Err(err_tag(&x)),
        },
        Q_IMV => Res::Expr(Core::instantiate_mvars(c, q.ins[0])),
        _ => match Core::synth_instance(c, q.ins[0]) {
            Ok(e) => Res::Opt(e),
            Err(x) => Res::Err(err_tag(&x)),
        },
    };
    let m = &mut *c;
    let instr = crate::instr::count() - i0;
    if let Some(r) = &mut stats.reuse {
        r.record(m, q, instr, index);
    }
    let ks = &mut stats.kinds[q.kind as usize];
    ks.count += 1;
    ks.instructions += instr;
    let mut problems = Vec::new();
    // Differences to check up to definitional equality once the logged state is restored: (ours with our
    // assignments instantiated, logged).
    let mut checks: Vec<(Expr, Expr)> = Vec::new();
    let mut result_check = false;
    if got != logged {
        ks.result_mismatch += 1;
        problems.push(format!("result {got:?}, logged {logged:?}"));
        if let (Res::Expr(a), Res::Expr(b)) | (Res::Opt(Some(a)), Res::Opt(Some(b))) = (&got, &logged) {
            let a = m.instantiate_mvars(*a);
            checks.push((a, *b));
            result_check = true;
        }
    }
    // The core's state changes must be the logged ones.
    let mut logged_m: FxHashMap<u32, Option<Expr>> = FxHashMap::default();
    let mut logged_l: FxHashMap<u32, Option<Level>> = FxHashMap::default();
    let mut logged_mvars = 0;
    for c in &changes {
        match c {
            Change::Assign(i, v) => {
                logged_m.insert(*i, *v);
            }
            Change::LAssign(i, v) => {
                logged_l.insert(*i, *v);
            }
            Change::MVar(i, _) => logged_mvars = logged_mvars.max(*i + 1),
            _ => {}
        }
    }
    let mut state_checks = 0;
    for (&i, &v) in &logged_m {
        let ours = m.massign.get(i as usize).copied().flatten();
        if !same_assignment(m, ours, v) {
            problems.push(format!("?m{i} assigned {ours:?}, logged {v:?}"));
            if let (Some(a), Some(b)) = (ours, v) {
                let a = m.instantiate_mvars(a);
                checks.push((a, b));
                state_checks += 1;
            }
        }
    }
    for (&i, &v) in &logged_l {
        let ours = m.lassign.get(i as usize).copied().flatten();
        if !same_lassignment(m, ours, v) {
            problems.push(format!("?u{i} assigned {:?}, logged {v:?}", m.lassign.get(i as usize).copied().flatten()));
        }
    }
    let extra_m: Vec<(u32, Option<Expr>)> = m.dirty_m.iter().filter(|i| !logged_m.contains_key(i)).map(|&i| (i, m.massign.get(i as usize).copied().flatten())).collect();
    let extra_l: Vec<(u32, Option<Level>)> = m.dirty_l.iter().filter(|i| !logged_l.contains_key(i)).map(|&i| (i, m.lassign.get(i as usize).copied().flatten())).collect();
    m.restore(saved);
    // A change the log does not have must leave the logged state after the query as it is.
    for c in changes {
        apply(m, c, lens);
    }
    for (i, v) in extra_m {
        if (i as usize) < lens.2 && !same_assignment(m, m.massign[i as usize], v) {
            problems.push(format!("?m{i} assigned {v:?}, not logged"));
        }
    }
    for (i, v) in extra_l {
        if (i as usize) < lens.3 && !same_lassignment(m, m.lassign[i as usize], v) {
            problems.push(format!("?u{i} assigned {v:?}, not logged"));
        }
    }
    let _ = logged_mvars;
    let state_problems = problems.len() - (got != logged) as usize;
    // Up to definitional equality, in the logged state, by the reference.
    let ok: Vec<bool> = checks.iter().map(|&(a, b)| defeq_in_logged_state(m, a, b, lens.2)).collect();
    let result_ok = result_check && ok[0];
    let state_ok = ok[result_check as usize..].iter().all(|&x| x) && state_problems == state_checks;
    let ks = &mut stats.kinds[q.kind as usize];
    if got != logged && result_ok {
        ks.result_defeq += 1;
    }
    if !problems.is_empty() {
        if got == logged {
            ks.state_mismatch += 1;
            if state_ok {
                ks.state_defeq += 1;
            }
        }
        let line = format!("decl {index} {}: {}", KIND_NAMES[q.kind as usize], problems.join("; "));
        let defeq = (got == logged || result_ok) && state_ok;
        let list = if defeq { &mut stats.first_defeq } else { &mut stats.first_mismatches };
        if list.len() < 20 {
            list.push(line);
        }
    }
    // A stuck matcher WHNF can mention the fresh locals standing for its alternatives.
    // Replay reuses the discarded IDs for the next logged query.
    if m.fvars.len() > lens.0 {
        m.caches.matcher.clear();
    }
    m.fvars.truncate(lens.0);
    m.ctx_nodes.truncate(lens.1);
    m.clear_ctx_membership();
    m.mvars.truncate(lens.2);
    m.massign.truncate(lens.2);
    m.dassign.retain(|&i, _| (i as usize) < lens.2);
    m.lmvars.truncate(lens.3);
    m.lassign.truncate(lens.3);
    m.bump_epoch();
    m.dirty_m.clear();
    m.dirty_l.clear();
}

/// Whether two assignments of a metavariable (or level metavariable) are the same up to instantiating
/// the assignments they mention: instantiation compresses an assignment's path only when its memo
/// misses, and the memo depends on the assignment epochs, which a replay does not reproduce.
fn same_assignment(m: &mut Meta, a: Option<Expr>, b: Option<Expr>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => x == y || m.instantiate_mvars(x) == m.instantiate_mvars(y),
        _ => a == b,
    }
}

fn same_lassignment(m: &mut Meta, a: Option<Level>, b: Option<Level>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => x == y || m.instantiate_level(x) == m.instantiate_level(y),
        _ => a == b,
    }
}

/// Whether the reference core finds `a` (with metavariables below `nmvars`) and `b` definitionally equal
/// in the current state, without assigning anything.
fn defeq_in_logged_state(m: &mut Meta, a: Expr, b: Expr, nmvars: usize) -> bool {
    if m.collect_mvars(a).iter().any(|&i| i as usize >= nmvars) {
        return false;
    }
    let saved = m.save();
    let b = m.instantiate_mvars(b);
    let r = m.new_depth(|m| m.with_transparency(Transparency::Default, |m| m.is_def_eq(a, b)));
    m.restore(saved);
    matches!(r, Ok(true))
}

fn err_tag(x: &Ex) -> u8 {
    // An error or a runtime limit is 1; the others are raised by the elaborator only.
    if x.is_stuck() { 2 } else if x.is_postpone() { 3 } else if x.message().is_some() { 1 } else { unreachable!("raised by the elaborator only") }
}

pub fn print_stats(s: &Stats) {
    eprintln!("{} declarations", s.decls);
    eprintln!("{:<18} {:>9} {:>10} {:>10} {:>9} {:>9} {:>9} {:>9}", "query", "count", "instr (M)", "instr/q", "result≠", "≡ defeq", "state≠", "≡ defeq");
    let mut tot = KindStats::default();
    let row = |name: &str, ks: &KindStats| {
        eprintln!(
            "{:<18} {:>9} {:>10.1} {:>10.0} {:>9} {:>9} {:>9} {:>9}",
            name,
            ks.count,
            ks.instructions as f64 / 1e6,
            ks.instructions as f64 / ks.count.max(1) as f64,
            ks.result_mismatch,
            ks.result_defeq,
            ks.state_mismatch,
            ks.state_defeq
        )
    };
    for (k, ks) in s.kinds.iter().enumerate() {
        row(KIND_NAMES[k], ks);
        tot.count += ks.count;
        tot.instructions += ks.instructions;
        tot.result_mismatch += ks.result_mismatch;
        tot.state_mismatch += ks.state_mismatch;
        tot.result_defeq += ks.result_defeq;
        tot.state_defeq += ks.state_defeq;
    }
    row("all", &tot);
    eprintln!("mismatches:");
    for m in &s.first_mismatches {
        eprintln!("  {m}");
    }
    eprintln!("mismatches up to definitional equality:");
    for m in &s.first_defeq {
        eprintln!("  {m}");
    }
}
