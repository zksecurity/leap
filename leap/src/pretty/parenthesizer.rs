//! Lean's parenthesizer (`Lean.PrettyPrinter.Parenthesizer`): parentheses inserted into syntax where its parse would
//! otherwise differ, along the parsers that produce it. A right-to-left traversal runs each parser's parenthesizer
//! (the parser graph walked as Lean's combinator parenthesizers walk it), collecting for each Pratt parser call the
//! precedences that decide whether its syntax is parenthesized.
use crate::name::{Name, Names};
use crate::parse::engine::{Graph, Pid};
use crate::parse::flat_parsers::PView;
use crate::parse::parsers::{Parsers, Src};
use crate::parse::stx::{Info, Stx};
use crate::syntax::Pre;
use rustc_hash::FxHashSet;

/// `Parser.maxPrec`.
const MAX_PREC: u32 = 1024;

pub enum Fail {
    Backtrack,
    Error(String),
}

type R<T> = Result<T, Fail>;

fn err<T>(m: impl Into<String>) -> R<T> {
    Err(Fail::Error(m.into()))
}

#[derive(Clone)]
struct Frame {
    stx: Stx,
    idx: usize,
    /// Whether `stx` was modified relative to its own parent's child slot.
    dirty: bool,
}

/// `Syntax.Traverser` with dirty-tracked copy-on-write so unmodified subtrees never reallocate their parent arrays.
struct Trav {
    cur: Stx,
    /// Whether `cur` was modified relative to `parents.last().stx.args()[idx]`.
    cur_dirty: bool,
    parents: Vec<Frame>,
}

fn set_arg(s: &Stx, i: usize, x: Stx) -> Stx {
    match s {
        Stx::Node(info, k, a) if i < a.len() => {
            let mut v = a.to_vec();
            v[i] = x;
            Stx::Node(*info, *k, v.into())
        }
        _ => s.clone(),
    }
}

impl Trav {
    fn new(cur: Stx) -> Self {
        Self { cur, cur_dirty: false, parents: Vec::new() }
    }
    fn mark_dirty(&mut self) {
        self.cur_dirty = true;
    }
    fn flush_into_top(&mut self) {
        if !self.cur_dirty {
            return;
        }
        if let Some(frame) = self.parents.last_mut()
            && frame.idx < frame.stx.args().len()
        {
            let cur = std::mem::replace(&mut self.cur, Stx::Missing);
            frame.stx = set_arg(&frame.stx, frame.idx, cur);
            frame.dirty = true;
        }
        self.cur_dirty = false;
    }
    fn down(&mut self, i: usize) {
        let dirty = std::mem::replace(&mut self.cur_dirty, false);
        let parent = std::mem::replace(&mut self.cur, Stx::Missing);
        if i < parent.args().len() {
            self.cur = parent.args()[i].clone();
        }
        self.parents.push(Frame { stx: parent, idx: i, dirty });
    }
    fn up(&mut self) {
        if let Some(frame) = self.parents.pop() {
            let cur = std::mem::replace(&mut self.cur, Stx::Missing);
            let child_dirty = std::mem::replace(&mut self.cur_dirty, false);
            if child_dirty && frame.idx < frame.stx.args().len() {
                self.cur = set_arg(&frame.stx, frame.idx, cur);
                self.cur_dirty = true;
            } else {
                self.cur = frame.stx;
                self.cur_dirty = frame.dirty;
            }
        }
    }
    fn left(&mut self) {
        if self.parents.is_empty() {
            return;
        }
        self.flush_into_top();
        let frame = self.parents.last_mut().expect("non-empty parents");
        frame.idx = frame.idx.saturating_sub(1);
        self.cur = frame.stx.args().get(frame.idx).cloned().unwrap_or(Stx::Missing);
    }
    fn right(&mut self) {
        if self.parents.is_empty() {
            return;
        }
        self.flush_into_top();
        let frame = self.parents.last_mut().expect("non-empty parents");
        frame.idx += 1;
        self.cur = frame.stx.args().get(frame.idx).cloned().unwrap_or(Stx::Missing);
    }
    fn idx(&self) -> usize {
        self.parents.last().map_or(0, |f| f.idx)
    }
}

/// `Parenthesizer.State`.
struct State {
    trav: Trav,
    cont_prec: Option<u32>,
    cont_cat: Name,
    min_prec: Option<u32>,
    trail_prec: Option<u32>,
    trail_cat: Name,
    visited_token: bool,
}

#[derive(Clone, Copy)]
struct KindIds {
    choice: Name,
    null: Name,
    ident: Name,
    atom: Name,
    missing: Name,
    token_antiquot: Name,
    interpolated_str_lit: Name,
    term: Name,
    tactic: Name,
    level: Name,
    raw_stx: Name,
    decl_body: Name,
    binder_default: Name,
    by_tactic: Name,
    term_ident: Name,
    num: Name,
    scientific: Name,
    ch: Name,
    str_lit: Name,
    term_num: Name,
    term_scientific: Name,
    term_char: Name,
    term_str: Name,
    term_paren: Name,
    hygienic_lparen: Name,
    hygiene_info: Name,
    tactic_paren: Name,
    tactic_seq: Name,
    tactic_seq1: Name,
    level_paren: Name,
}

impl KindIds {
    fn new(names: &mut Names) -> Self {
        Self {
            choice: names.of("choice"),
            null: names.of("null"),
            ident: names.of("ident"),
            atom: names.of("atom"),
            missing: names.of("missing"),
            token_antiquot: names.of("token_antiquot"),
            interpolated_str_lit: names.of("interpolatedStrLitKind"),
            term: names.of("term"),
            tactic: names.of("tactic"),
            level: names.of("level"),
            raw_stx: names.of("rawStx"),
            decl_body: names.of("Lean.Parser.Command.declBody"),
            binder_default: names.of("Lean.Parser.Term.binderDefault"),
            by_tactic: names.of("Lean.Parser.Term.byTactic"),
            term_ident: names.of("Lean.Parser.Term.ident"),
            num: names.of("num"),
            scientific: names.of("scientific"),
            ch: names.of("char"),
            str_lit: names.of("str"),
            term_num: names.of("Lean.Parser.Term.num"),
            term_scientific: names.of("Lean.Parser.Term.scientific"),
            term_char: names.of("Lean.Parser.Term.char"),
            term_str: names.of("Lean.Parser.Term.str"),
            term_paren: names.of("Lean.Parser.Term.paren"),
            hygienic_lparen: names.of("Lean.Parser.Term.hygienicLParen"),
            hygiene_info: names.of("hygieneInfo"),
            tactic_paren: names.of("Lean.Parser.Tactic.paren"),
            tactic_seq: names.of("Lean.Parser.Tactic.tacticSeq"),
            tactic_seq1: names.of("Lean.Parser.Tactic.tacticSeq1Indented"),
            level_paren: names.of("Lean.Parser.Level.paren"),
        }
    }
}

pub struct Parenthesizer<'a, 'b, 'c> {
    pub ps: &'a mut Parsers,
    pub src: &'a mut Src<'b>,
    cats: FxHashSet<Name>,
    k: KindIds,
    /// `pp.parens`.
    force_parens: bool,
    /// The category of the Pratt parser call being parenthesized (`Context.cat`).
    cat: Name,
    allow_kind: &'c mut dyn FnMut(Name) -> bool,
    hygiene_cache: Option<Stx>,
    st: State,
}

impl<'a, 'b, 'c> Parenthesizer<'a, 'b, 'c> {
    pub fn new(
        ps: &'a mut Parsers,
        src: &'a mut Src<'b>,
        force_parens: bool,
        allow_kind: &'c mut dyn FnMut(Name) -> bool,
    ) -> Parenthesizer<'a, 'b, 'c> {
        let k = KindIds::new(src.names_mut());
        let st = State { trav: Trav::new(Stx::Missing), cont_prec: None, cont_cat: Name::ANON, min_prec: None, trail_prec: None, trail_cat: Name::ANON, visited_token: false };
        Parenthesizer { ps, src, cats: FxHashSet::default(), k, force_parens, cat: Name::ANON, allow_kind, hygiene_cache: None, st }
    }

    /// `parenthesizeCategory cat stx`.
    pub fn parenthesize_category(&mut self, cat: Name, stx: &Stx) -> Result<Stx, String> {
        self.st = State { trav: Trav::new(stx.clone()), cont_prec: None, cont_cat: Name::ANON, min_prec: None, trail_prec: None, trail_cat: Name::ANON, visited_token: false };
        match self.category(cat, 0) {
            Ok(()) => Ok(std::mem::replace(&mut self.st.trav.cur, Stx::Missing)),
            Err(Fail::Backtrack) => Err("parenthesize: uncaught backtrack exception".into()),
            Err(Fail::Error(m)) => Err(m),
        }
    }

    fn names(&self) -> &Names {
        self.src.names()
    }
    fn n(&mut self, s: &str) -> Name {
        self.src.names_mut().of(s)
    }
    fn g(&self) -> &Graph {
        &self.ps.g
    }
    fn cur(&self) -> &Stx {
        &self.st.trav.cur
    }
    fn cur_kind_name(&self) -> Name {
        match self.cur() {
            Stx::Missing => self.k.missing,
            Stx::Atom(..) => self.k.atom,
            Stx::Ident(..) => self.k.ident,
            Stx::Node(_, k, _) => *k,
        }
    }
    fn cur_ends_with_antiquot(&self) -> bool {
        let Stx::Node(_, k, _) = self.cur() else { return false };
        self.names().last_str(*k).is_some_and(|s| s.ends_with("antiquot") || s.ends_with("antiquot_scope"))
    }
    fn cur_ends_with_antiquot_suffix_splice(&self) -> bool {
        let Stx::Node(_, k, _) = self.cur() else { return false };
        self.names().last_str(*k).is_some_and(|s| s.ends_with("antiquot_suffix_splice"))
    }

    /// `addPrecCheck`.
    fn add_prec_check(&mut self, prec: u32) {
        self.st.cont_prec = Some(self.st.cont_prec.unwrap_or(prec).min(prec));
        self.st.min_prec = Some(self.st.min_prec.unwrap_or(prec).min(prec));
    }
    /// `visitArgs`.
    fn visit_args(&mut self, x: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        let n = self.cur().args().len();
        if n > 0 {
            self.st.trav.down(n - 1);
            x(self)?;
            self.st.trav.up();
        }
        self.st.trav.left();
        Ok(())
    }
    /// `visitToken`.
    fn visit_token(&mut self) -> R<()> {
        self.st.cont_prec = None;
        self.st.cont_cat = Name::ANON;
        self.st.visited_token = true;
        self.st.trav.left();
        Ok(())
    }
    fn orelse(&mut self, p1: impl FnOnce(&mut Self) -> R<()>, p2: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        // `p1` only descends/ascends within its own subtrees (`visit_args`) and moves horizontally at the
        // current depth, so `parents[..saved_len - 1]` is untouched; saving only `cur` and the top frame
        // avoids cloning the ancestor stack on every `orelse`.
        let saved_cur = self.st.trav.cur.clone();
        let saved_cur_dirty = self.st.trav.cur_dirty;
        let saved_len = self.st.trav.parents.len();
        let saved_top = self.st.trav.parents.last().cloned();
        let saved_cont_prec = self.st.cont_prec;
        let saved_cont_cat = self.st.cont_cat;
        let saved_min_prec = self.st.min_prec;
        let saved_trail_prec = self.st.trail_prec;
        let saved_trail_cat = self.st.trail_cat;
        let saved_visited_token = self.st.visited_token;
        match p1(self) {
            Err(Fail::Backtrack) => {
                self.st.trav.parents.truncate(saved_len);
                if let (Some(slot), Some(top)) = (self.st.trav.parents.last_mut(), saved_top) {
                    *slot = top;
                }
                self.st.trav.cur = saved_cur;
                self.st.trav.cur_dirty = saved_cur_dirty;
                self.st.cont_prec = saved_cont_prec;
                self.st.cont_cat = saved_cont_cat;
                self.st.min_prec = saved_min_prec;
                self.st.trail_prec = saved_trail_prec;
                self.st.trail_cat = saved_trail_cat;
                self.st.visited_token = saved_visited_token;
                p2(self)
            }
            r => r,
        }
    }
    fn check_kind(&mut self, k: Name) -> R<()> {
        if self.cur_kind_name() == k { Ok(()) } else { Err(Fail::Backtrack) }
    }
    fn is_token(&self, sym: &str) -> bool {
        matches!(self.cur(), Stx::Atom(_, v) if v.trim() == sym.trim())
    }

    /// The parenthesizer of parser `p`.
    fn run(&mut self, p: Pid) -> R<()> {
        if let Some((d, _, _)) = self.g().decl_node_get(p) {
            if d == self.k.decl_body {
                // `declBody.parenthesizer`.
                return self.category(self.k.term, 0);
            }
            if d == self.k.binder_default {
                // `binderDefault.parenthesizer`: `:= by tac` parenthesized, apart from `binderTactic`.
                return self.binder_default();
            }
        }
        match self.g().node_view(p) {
            PView::Hole(n) => err(format!("parenthesizer of {} while it is being defined", self.names().display(n))),
            PView::Alias(q) => self.run(q),
            PView::AndThen(a, b) => {
                self.run(b)?;
                self.run(a)
            }
            PView::OrElse(a, b) => self.orelse_par(a, b),
            PView::Node(k, q) => {
                self.check_kind(k)?;
                self.visit_args(|f| f.run(q))
            }
            PView::LeadingNode { kind, prec, p: q, .. } => {
                self.check_kind(kind)?;
                self.visit_args(|f| f.run(q))?;
                self.add_prec_check(prec);
                self.st.cont_prec = Some((MAX_PREC - 1).min(prec));
                Ok(())
            }
            PView::TrailingNode { kind, prec, lhs_prec, p: q, .. } => {
                self.check_kind(kind)?;
                self.visit_args(|f| {
                    f.run(q)?;
                    f.add_prec_check(prec);
                    let cat = f.cat;
                    f.st.cont_cat = cat;
                    f.category(cat, lhs_prec)
                })
            }
            PView::TrailingNodeAux(k, q) => {
                self.check_kind(k)?;
                self.visit_args(|f| f.run(q))
            }
            PView::CheckPrec(prec) => {
                self.add_prec_check(prec);
                Ok(())
            }
            PView::Error(_) | PView::ErrorAtSavedPos(..) | PView::CheckLhsPrec(_) | PView::SetLhsPrec(_) | PView::Lookahead(_) | PView::NotFollowedBy(..) | PView::CheckWsBefore(_) | PView::CheckNoWsBefore(_) => Ok(()),
            PView::CheckLinebreakBefore(_) | PView::CheckColEq(_) | PView::CheckColGe(_) | PView::CheckColGt(_) | PView::CheckLineEq(_) | PView::CheckNoImmediateColon | PView::Eoi | PView::Skip | PView::CheckStackTop(..) | PView::Pp(_) => Ok(()),
            PView::WithPosition(q) | PView::WithPositionAfterLinebreak(q) => {
                self.st.cont_prec = None;
                self.run(q)
            }
            PView::AddQuotDepth(_, q) | PView::SuppressInsideQuot(q) | PView::Atomic(q) | PView::WithoutPosition(q) | PView::WithForbidden(_, q) | PView::WithoutForbidden(q) | PView::WithCache(_, q) | PView::WithResetCache(q) | PView::SetExpected(_, q) | PView::WithoutInfo(q) | PView::WithForbiddens(_, q) | PView::WithoutVerso(q) | PView::WithOpen(q, _) | PView::Recover(q, _) | PView::Mk(q, _) | PView::PpWrap(_, q) => self.run(q),
            PView::SepByIndent { inner, .. } => self.run(inner),
            PView::OptionalNoAntiquot(q) => self.visit_args(|f| f.run(q)),
            PView::ManyNoAntiquot(q) | PView::Many1NoAntiquot(q) => self.many(q),
            PView::Many1Unbox(q) => {
                if self.cur_kind_name() == self.k.null { self.many(q) } else { self.run(q) }
            }
            PView::SepByNoAntiquot { p: q, sep, .. } => {
                let n = self.cur().args().len();
                self.visit_args(|f| {
                    for i in (0..n).rev() {
                        f.run(if i % 2 == 0 { q } else { sep })?;
                    }
                    Ok(())
                })
            }
            PView::SymbolNoAntiquot(sym) | PView::NonReservedSymbolNoAntiquot(sym, _) | PView::DocCommentOpen(sym) => {
                let ok = self.is_token(sym);
                if ok { self.visit_token() } else { Err(Fail::Backtrack) }
            }
            PView::UnicodeSymbolNoAntiquot(sym, ascii) => {
                let ok = self.is_token(sym) || self.is_token(ascii);
                if ok { self.visit_token() } else { Err(Fail::Backtrack) }
            }
            PView::Ch(..) | PView::Lit { .. } | PView::HexnumNoAntiquot | PView::FieldIdxFn | PView::CommentBody | PView::RawIdentNoAntiquot | PView::IdentEq(_) => self.visit_token(),
            PView::IdentNoAntiquot => {
                self.check_kind(self.k.ident)?;
                self.visit_token()
            }
            PView::TokenWithAntiquot(q) => {
                if self.cur_kind_name() == self.k.token_antiquot { self.visit_args(|f| f.run(q)) } else { self.run(q) }
            }
            PView::HygieneInfoNoAntiquot(_) | PView::PushNone => {
                self.st.trav.left();
                Ok(())
            }
            PView::Category(cat, prec) => self.category(cat, prec),
            PView::WithAntiquot(anti, q, _) => {
                if self.cur_ends_with_antiquot() { self.orelse_par(anti, q) } else { self.run(q) }
            }
            PView::WithAntiquotSuffixSplice(_, q, suffix) => {
                if self.cur_ends_with_antiquot_suffix_splice() {
                    self.visit_args(|f| {
                        f.run(suffix)?;
                        f.run(q)
                    })
                } else {
                    self.run(q)
                }
            }
            PView::InterpolatedStr(q) => {
                let k = self.k.interpolated_str_lit;
                let chunks: Vec<bool> = self.cur().args().iter().rev().map(|c| c.node_kind() == Some(k)).collect();
                self.visit_args(|f| {
                    for lit in chunks {
                        if lit {
                            f.st.trav.left();
                        } else {
                            f.run(q)?;
                        }
                    }
                    Ok(())
                })
            }
            PView::ParserOfStack(offset, _) => {
                let Some(frame) = self.st.trav.parents.last() else { return err("parserOfStack at the root") };
                let target = frame.idx.wrapping_sub(offset as usize);
                let k = if target == frame.idx {
                    self.st.trav.cur.node_kind()
                } else {
                    frame.stx.args().get(target).and_then(Stx::node_kind)
                }
                .unwrap_or(Name::ANON);
                self.for_kind(k)
            }
            PView::IfVerso(_, q, _) => self.run(q),
            PView::Unsupported(n) => err(format!("no parenthesizer for the unsupported parser {}", self.names().display(n))),
            PView::Lean(_, n, _) => err(format!("the parenthesizer of the Lean parser {}", self.names().display(n))),
            other => err(format!("no parenthesizer for parser node {:?}", std::mem::discriminant(&other))),
        }
    }

    fn orelse_par(&mut self, a: Pid, b: Pid) -> R<()> {
        if self.cur_kind_name() == self.k.choice {
            let n = self.cur().args().len();
            self.visit_args(|f| {
                for _ in 0..n {
                    f.orelse_par(a, b)?;
                }
                Ok(())
            })
        } else {
            self.orelse(|f| f.run(a), |f| f.run(b))
        }
    }

    fn many(&mut self, q: Pid) -> R<()> {
        let n = self.cur().args().len();
        self.visit_args(|f| {
            for _ in 0..n {
                f.run(q)?;
            }
            Ok(())
        })
    }

    /// `binderDefault.parenthesizer`.
    fn binder_default(&mut self) -> R<()> {
        let by = self.k.by_tactic;
        let prec = match self.cur().args().get(1) {
            Some(Stx::Node(_, k, _)) if *k == by => MAX_PREC,
            _ => 0,
        };
        self.visit_args(|f| {
            f.term(prec)?;
            f.visit_token()
        })
    }

    /// `categoryParser.parenthesizer cat prec`: the category's parenthesizer (`term`, `tactic` and `level` have
    /// one), or none.
    fn category(&mut self, cat: Name, prec: u32) -> R<()> {
        if cat == self.k.term {
            self.term(prec)
        } else if cat == self.k.tactic || cat == self.k.level {
            self.maybe_parenthesize(cat, false, prec, |f| f.category_core(cat))
        } else if cat == self.k.raw_stx {
            self.st.trav.left();
            Ok(())
        } else {
            self.category_core(cat)
        }
    }

    /// `term.parenthesizer`.
    fn term(&mut self, prec: u32) -> R<()> {
        let term = self.k.term;
        self.maybe_parenthesize(term, true, prec, |f| f.category_core(term))
    }

    /// `parenthesizeCategoryCore cat`.
    fn category_core(&mut self, cat: Name) -> R<()> {
        let saved = self.cat;
        self.cat = cat;
        let r = (|| {
            let k = self.cur_kind_name();
            if k == self.k.choice {
                let n = self.cur().args().len();
                self.visit_args(|f| {
                    for _ in 0..n {
                        f.category_core(cat)?;
                    }
                    Ok(())
                })
            } else if self.cur_ends_with_antiquot() {
                err("an antiquotation in pretty-printed syntax")
            } else {
                self.for_kind(k)
            }
        })();
        self.cat = saved;
        r?;
        self.st.cont_cat = cat;
        Ok(())
    }

    /// `parenthesizerForKind k`.
    fn for_kind(&mut self, k: Name) -> R<()> {
        if k == self.k.missing {
            return Ok(());
        }
        if !(self.allow_kind)(k) {
            return err(format!("custom parenthesizer for kind {}", self.names().display(k)));
        }
        let decl = if k == self.k.ident {
            self.k.term_ident
        } else if k == self.k.num {
            self.k.term_num
        } else if k == self.k.scientific {
            self.k.term_scientific
        } else if k == self.k.ch {
            self.k.term_char
        } else if k == self.k.str_lit {
            self.k.term_str
        } else {
            k
        };
        let p = match self.ps.cached_decl(self.src, decl) {
            Some(p) => p,
            None => {
                if self.cats.is_empty() {
                    self.cats = self.ps.builtin.cats.keys().copied().collect();
                }
                let cats = self.cats.clone();
                self.ps.parser_of_decl(self.src, &cats, decl).map_err(|e| Fail::Error(format!("no parenthesizer for kind {}: {e}", self.names().display(k))))?.1
            }
        };
        self.run(p)
    }

    /// `maybeParenthesize cat canJuxtapose mkParen prec x`.
    fn maybe_parenthesize(&mut self, cat: Name, can_juxtapose: bool, prec: u32, x: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        let idx = self.st.trav.idx();
        let has_parents = !self.st.trav.parents.is_empty();
        let saved_cont_prec = self.st.cont_prec.take();
        let saved_cont_cat = std::mem::replace(&mut self.st.cont_cat, Name::ANON);
        let saved_min_prec = self.st.min_prec.take();
        let saved_trail_prec = self.st.trail_prec.take();
        let saved_trail_cat = std::mem::replace(&mut self.st.trail_cat, Name::ANON);
        let saved_visited_token = std::mem::replace(&mut self.st.visited_token, false);
        x(self)?;
        let Some(min_prec) = self.st.min_prec else {
            // A syntax tree without precedences: left as it is.
            return Ok(());
        };
        let (trail_prec, trail_cat) = (self.st.trail_prec, self.st.trail_cat);
        let juxtaposed = can_juxtapose && matches!((trail_prec, saved_cont_prec), (Some(t), Some(c)) if trail_cat == saved_cont_cat && t <= c);
        if (self.force_parens && has_parents && min_prec < MAX_PREC) || prec > min_prec || juxtaposed {
            if idx > 0 {
                self.st.trav.right();
            }
            // The whitespace around the syntax goes around the parentheses.
            let mut stx = self.st.trav.cur.clone();
            if let Some(Info::Orig { pos, trail, end, .. }) = stx.head_info() {
                stx = stx.set_head_info(Info::Orig { lead: pos, pos, trail, end });
            }
            if let Some(Info::Orig { lead, pos, end, .. }) = stx.tail_info() {
                stx = stx.set_tail_info(Info::Orig { lead, pos, trail: end, end });
            }
            let mut wrapped = self.wrap(cat, stx.clone())?;
            if let Some(Info::Orig { lead, pos, end, .. }) = stx.head_info() {
                wrapped = wrapped.set_head_info(Info::Orig { lead, pos, trail: end, end });
            }
            if let Some(Info::Orig { pos, trail, end, .. }) = stx.tail_info() {
                wrapped = wrapped.set_tail_info(Info::Orig { lead: pos, pos, trail, end });
            }
            self.st.trav.cur = wrapped;
            self.st.trav.mark_dirty();
            self.st.trav.left();
            self.st.cont_prec = Some(MAX_PREC);
            self.st.cont_cat = cat;
            self.st.trail_prec = None;
        }
        let trail_prec = self.st.trail_prec;
        if saved_visited_token {
            self.st.trail_prec = saved_trail_prec;
            self.st.trail_cat = saved_trail_cat;
        } else {
            self.st.trail_prec = Some(trail_prec.map_or(prec, |t| t.min(prec)));
            self.st.trail_cat = cat;
        }
        self.st.min_prec = saved_min_prec;
        Ok(())
    }

    /// The parenthesized syntax of category `cat` (`term.parenthesizer`'s `wrapParens`, and the tactic and level
    /// parentheses), the source information of `stx` moved to the parentheses.
    fn wrap(&mut self, cat: Name, stx: Stx) -> R<Stx> {
        let a = |s: &str| Stx::Atom(Info::None, s.into());
        if cat == self.k.term {
            // `SourceInfo.fromRef stx`.
            let info = match (stx.head_info(), stx.tail_info()) {
                (Some(h), Some(t)) => match (pos_of(h), end_of(t)) {
                    (Some(p), Some(e)) => Info::Synth { pos: p, end: e, canonical: false },
                    _ => Info::None,
                },
                _ => Info::None,
            };
            let inner = set_info_none(&stx);
            let hyg = self.hygiene_info();
            let lparen = Stx::node(self.k.hygienic_lparen, vec![a("("), hyg]);
            Ok(Stx::Node(info, self.k.term_paren, vec![lparen, inner, a(")")].into()))
        } else if cat == self.k.tactic {
            let seq = self.tactic_seq(stx);
            Ok(Stx::node(self.k.tactic_paren, vec![a("("), seq, a(")")]))
        } else if cat == self.k.level {
            Ok(Stx::node(self.k.level_paren, vec![a("("), stx, a(")")]))
        } else {
            err(format!("parentheses for category {}", self.names().display(cat)))
        }
    }

    /// The `hygieneInfo` of the parentheses `wrapParens` makes: the identifier of the quotation's context with
    /// the namespaces open where it is.
    fn hygiene_info(&mut self) -> Stx {
        if let Some(cached) = &self.hygiene_cache {
            return cached.clone();
        }
        let n = {
            let names = self.src.names_mut();
            let at = names.str(Name::ANON, "_@");
            let m = names.str(at, "UnhygienicMain");
            let h = names.str(m, "_hyg");
            names.num(h, 1)
        };
        let pre = ["Lean.PrettyPrinter.Parenthesizer.term", "Lean.Syntax.MonadTraverser", "Std.Format", "Lean.Parser", "Lean.Core"].iter().map(|s| Pre::Namespace(self.n(s))).collect();
        let stx = Stx::node(self.k.hygiene_info, vec![Stx::Ident(Info::None, crate::parse::stx::IdentRaw::EMPTY, n, pre)]);
        self.hygiene_cache = Some(stx.clone());
        stx
    }

    /// `(tacticSeq| $stx)` as the tactic parentheses hold it.
    fn tactic_seq(&mut self, stx: Stx) -> Stx {
        Stx::node(self.k.tactic_seq, vec![Stx::node(self.k.tactic_seq1, vec![Stx::node(self.k.null, vec![stx])])])
    }
}

fn pos_of(i: Info) -> Option<u32> {
    match i {
        Info::Orig { pos, .. } | Info::Synth { pos, .. } => Some(pos),
        Info::None => None,
    }
}
fn end_of(i: Info) -> Option<u32> {
    match i {
        Info::Orig { end, .. } | Info::Synth { end, .. } => Some(end),
        Info::None => None,
    }
}

/// `Syntax.setInfo .none` on the node itself (atoms and identifiers lose theirs).
fn set_info_none(s: &Stx) -> Stx {
    match s {
        Stx::Node(_, k, a) => Stx::Node(Info::None, *k, a.clone()),
        Stx::Atom(_, v) => Stx::Atom(Info::None, v.clone()),
        Stx::Ident(_, r, n, p) => Stx::Ident(Info::None, r.clone(), *n, p.clone()),
        Stx::Missing => Stx::Missing,
    }
}
