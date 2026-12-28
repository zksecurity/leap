//! Lean's formatter (`Lean.PrettyPrinter.Formatter`): syntax back to a `Format`, along the parsers that produce
//! it. A right-to-left traversal of the syntax tree runs each parser's formatter (the parser graph walked as the
//! combinator formatters Lean registers walk it), pushing formats on a stack; going right to left, a token knows
//! the text after it, and whether whitespace must separate them.
use super::format::Format;
use crate::name::{Name, Names};
use crate::parse::engine::{Graph, P, Pid, PpOp, Written};
use crate::parse::lex::Lexer;
use crate::parse::parsers::{Parsers, Src};
use crate::parse::stx::{Info, Stx};
use crate::parse::tokens::TokenTable;
use rustc_hash::FxHashSet;

/// The options the formatter reads.
#[derive(Clone, Copy)]
pub struct Opts {
    /// `pp.unicode`.
    pub unicode: bool,
    /// `format.indent`.
    pub indent: i64,
}

impl Default for Opts {
    fn default() -> Opts {
        Opts { unicode: true, indent: super::format::DEF_INDENT }
    }
}

pub enum Fail {
    /// A formatter that does not fit the syntax: the alternative is tried (`backtrackExceptionId`).
    Backtrack,
    Error(String),
}

type R<T> = Result<T, Fail>;

fn err<T>(m: impl Into<String>) -> R<T> {
    Err(Fail::Error(m.into()))
}

/// `Syntax.Traverser`: the current node, its parents and its index in each.
#[derive(Clone)]
struct Trav {
    cur: Stx,
    parents: Vec<Stx>,
    idxs: Vec<usize>,
}

impl Trav {
    fn down(&mut self, i: usize) {
        let c = self.cur.args().get(i).cloned().unwrap_or(Stx::Missing);
        self.parents.push(std::mem::replace(&mut self.cur, c));
        self.idxs.push(i);
    }
    fn up(&mut self) {
        if let Some(p) = self.parents.pop() {
            self.cur = p;
            self.idxs.pop();
        }
    }
    fn left(&mut self) {
        if let (Some(p), Some(i)) = (self.parents.last(), self.idxs.last_mut()) {
            *i = i.saturating_sub(1);
            self.cur = p.args().get(*i).cloned().unwrap_or(Stx::Missing);
        }
    }
}

/// The formatter's state (`Formatter.State`).
#[derive(Clone)]
struct State {
    trav: Trav,
    lead_word: String,
    lead_word_ident: bool,
    is_ungrouped: bool,
    must_be_grouped: bool,
    stack: Vec<Format>,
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
    hexnum: Name,
    field_idx: Name,
    raw_stx: Name,
    num: Name,
    scientific: Name,
    ch: Name,
    str_lit: Name,
    term_ident: Name,
    term_num: Name,
    term_scientific: Name,
    term_char: Name,
    term_str: Name,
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
            hexnum: names.of("hexnum"),
            field_idx: names.of("fieldIdx"),
            raw_stx: names.of("rawStx"),
            num: names.of("num"),
            scientific: names.of("scientific"),
            ch: names.of("char"),
            str_lit: names.of("str"),
            term_ident: names.of("Lean.Parser.Term.ident"),
            term_num: names.of("Lean.Parser.Term.num"),
            term_scientific: names.of("Lean.Parser.Term.scientific"),
            term_char: names.of("Lean.Parser.Term.char"),
            term_str: names.of("Lean.Parser.Term.str"),
        }
    }
}

pub struct Formatter<'a, 'b, 'c> {
    pub ps: &'a mut Parsers,
    pub src: &'a mut Src<'b>,
    /// The token table (the environment's, `Parser.getTokenTable`).
    pub tokens: &'a TokenTable,
    /// The categories, for reading parser declarations.
    pub cats: FxHashSet<Name>,
    k: KindIds,
    cat: Name,
    pub opts: Opts,
    /// The text source information of the syntax refers to (empty for syntax that has none).
    pub text: &'a str,
    allow_kind: &'c mut dyn FnMut(Name) -> bool,
    st: State,
}

impl<'a, 'b, 'c> Formatter<'a, 'b, 'c> {
    pub fn new(
        ps: &'a mut Parsers,
        src: &'a mut Src<'b>,
        tokens: &'a TokenTable,
        opts: Opts,
        text: &'a str,
        allow_kind: &'c mut dyn FnMut(Name) -> bool,
    ) -> Formatter<'a, 'b, 'c> {
        let k = KindIds::new(src.names_mut());
        let cats = FxHashSet::default();
        let st = State { trav: Trav { cur: Stx::Missing, parents: Vec::new(), idxs: Vec::new() }, lead_word: String::new(), lead_word_ident: false, is_ungrouped: false, must_be_grouped: true, stack: Vec::new() };
        Formatter { ps, src, tokens, cats, k, cat: Name::ANON, opts, text, allow_kind, st }
    }

    /// `formatCategory cat stx`.
    pub fn format_category(&mut self, cat: Name, stx: &Stx) -> Result<Format, String> {
        self.st = State { trav: Trav { cur: stx.clone(), parents: Vec::new(), idxs: Vec::new() }, lead_word: String::new(), lead_word_ident: false, is_ungrouped: false, must_be_grouped: true, stack: Vec::new() };
        let r = self.concat(|f| f.fill(|f| f.indent(|f| f.category_core(cat), None)));
        match r {
            Ok(()) => Ok(Format::fill(self.st.stack.first().cloned().unwrap_or(Format::Nil))),
            Err(Fail::Backtrack) => Err("format: uncaught backtrack exception".into()),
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

    fn push(&mut self, f: Format) {
        self.st.stack.push(f);
        self.st.is_ungrouped = false;
    }
    fn reset_lead_word(&mut self) {
        self.st.lead_word.clear();
        self.st.lead_word_ident = false;
    }
    fn push_whitespace(&mut self, f: Format) {
        self.push(f);
        self.reset_lead_word();
        self.st.is_ungrouped = false;
    }
    fn push_line(&mut self) {
        self.push_whitespace(Format::Line);
    }
    fn modify_top(&mut self, f: impl FnOnce(Format) -> Format) {
        if let Some(top) = self.st.stack.pop() {
            self.st.stack.push(f(top));
        }
    }

    /// `visitArgs`: `x` from the last child of the current node, then go left.
    fn visit_args(&mut self, x: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        let n = self.cur().args().len();
        self.st.trav.down(n.wrapping_sub(1));
        x(self)?;
        self.st.trav.up();
        self.st.trav.left();
        Ok(())
    }
    /// `concat`: `x`'s formats, the last pushed first, as one.
    fn concat(&mut self, x: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        let sp = self.st.stack.len();
        x(self)?;
        let parts = self.st.stack.split_off(sp.min(self.st.stack.len()));
        let mut acc = Format::Nil;
        for f in parts {
            acc = if acc.is_nil() { f } else { f.append(acc) };
        }
        self.st.stack.push(acc);
        Ok(())
    }
    fn indent(&mut self, x: impl FnOnce(&mut Self) -> R<()>, by: Option<i64>) -> R<()> {
        self.concat(x)?;
        let n = by.unwrap_or(self.opts.indent);
        self.modify_top(|f| Format::nest(n, f));
        Ok(())
    }
    fn fill(&mut self, x: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        self.concat(x)?;
        self.modify_top(Format::fill);
        self.st.is_ungrouped = false;
        Ok(())
    }
    fn group(&mut self, x: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        self.concat(x)?;
        self.modify_top(Format::group);
        self.st.is_ungrouped = false;
        Ok(())
    }
    /// `withMaybeTag`: `x`'s format tagged with the position of synthetic source information.
    fn with_maybe_tag(&mut self, pos: Option<u32>, x: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        let Some(p) = pos else { return x(self) };
        self.concat(x)?;
        self.modify_top(|f| if matches!(f, Format::Tag(..)) { f } else { Format::tag(p as u64, f) });
        Ok(())
    }
    /// `p1 <|> p2`: `p2` from the state before `p1` when `p1` backtracks.
    fn orelse(&mut self, p1: impl FnOnce(&mut Self) -> R<()>, p2: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        let saved = self.st.clone();
        match p1(self) {
            Err(Fail::Backtrack) => {
                self.st = saved;
                p2(self)
            }
            r => r,
        }
    }
    fn check_kind(&mut self, k: Name) -> R<()> {
        let ok = match self.cur() {
            Stx::Node(_, j, _) => *j == k,
            Stx::Ident(..) => k == self.k.ident,
            Stx::Atom(..) => false,
            Stx::Missing => k == self.k.missing,
        };
        if ok { Ok(()) } else { Err(Fail::Backtrack) }
    }

    /// `getExprPos?`: the position of synthetic source information.
    fn expr_pos(s: &Stx) -> Option<u32> {
        let i = match s {
            Stx::Node(i, ..) | Stx::Atom(i, _) | Stx::Ident(i, ..) => *i,
            Stx::Missing => return None,
        };
        match i {
            Info::Synth { pos, .. } => Some(pos),
            _ => None,
        }
    }

    /// The formatter of parser `p`.
    fn run(&mut self, p: Pid) -> R<()> {
        let node = self.g().node_owned(p);
        match node {
            P::Hole(n) => err(format!("formatter of {} while it is being defined", self.names().display(n))),
            P::Alias(q) => self.run(q),
            P::AndThen(a, b) => {
                self.run(b)?;
                self.run(a)
            }
            P::OrElse(a, b) => self.orelse_fmt(a, b),
            P::Node(k, q) => {
                self.check_kind(k)?;
                self.visit_args(|f| f.run(q))
            }
            P::TrailingNodeAux(k, q) => {
                self.check_kind(k)?;
                self.visit_args(|f| {
                    f.run(q)?;
                    // The leading term, which `q` does not produce.
                    let cat = f.cat;
                    f.category(cat)
                })
            }
            P::Error(_) | P::ErrorAtSavedPos(..) | P::CheckPrec(_) | P::CheckLhsPrec(_) | P::SetLhsPrec(_) | P::Lookahead(_) | P::NotFollowedBy(..) => Ok(()),
            P::CheckLinebreakBefore(_) | P::CheckColEq(_) | P::CheckColGe(_) | P::CheckColGt(_) | P::CheckLineEq(_) | P::CheckNoImmediateColon | P::Eoi | P::Skip | P::CheckStackTop(..) => Ok(()),
            P::CheckWsBefore(_) => {
                if !self.st.lead_word.is_empty() {
                    self.push_line();
                }
                Ok(())
            }
            P::CheckNoWsBefore(_) => {
                self.reset_lead_word();
                Ok(())
            }
            P::AddQuotDepth(_, q) | P::SuppressInsideQuot(q) | P::Atomic(q) | P::WithPosition(q) | P::WithPositionAfterLinebreak(q) | P::WithoutPosition(q) | P::WithForbidden(_, q) | P::WithoutForbidden(q) | P::WithCache(_, q) | P::WithResetCache(q) | P::SetExpected(_, q) | P::WithoutInfo(q) | P::WithForbiddens(_, q) | P::WithoutVerso(q) | P::WithOpen(q, _) | P::Recover(q, _) => self.run(q),
            P::Mk(q, _) => self.run(q),
            P::OptionalNoAntiquot(q) => {
                let empty = self.cur().args().is_empty();
                self.visit_args(|f| if empty { Ok(()) } else { f.run(q) })
            }
            P::ManyNoAntiquot(q) | P::Many1NoAntiquot(q) => self.many(q),
            P::Many1Unbox(q) => {
                if self.cur_kind_name() == self.k.null { self.many(q) } else { self.run(q) }
            }
            P::SepByNoAntiquot { p: q, sep, .. } => {
                let n = self.cur().args().len();
                self.visit_args(|f| {
                    for i in (0..n).rev() {
                        f.run(if i % 2 == 0 { q } else { sep })?;
                    }
                    Ok(())
                })
            }
            P::SepByIndent { p: q, psep, .. } => self.sep_by_indent(q, psep),
            // `leadingNode` has no formatter of its own; `trailingNode`'s is its unfolding's (`trailingNodeAux`).
            P::LeadingNode { inner, .. } | P::TrailingNode { inner, .. } => self.run(inner),
            P::SymbolNoAntiquot(sym) | P::NonReservedSymbolNoAntiquot(sym, _) | P::DocCommentOpen(sym) => {
                let written = self.g().symbol_get(p).map_or_else(|| sym.to_string(), |w| w.sym.to_string());
                self.symbol(&sym, &written)
            }
            P::UnicodeSymbolNoAntiquot(pair) => {
                let (sym, ascii) = &*pair;
                let w = self.g().symbol_get(p).map(std::borrow::Cow::into_owned).unwrap_or(Written { sym: sym.clone(), ascii: Some(ascii.clone()), preserve: false });
                self.unicode_symbol(sym, ascii, &w)
            }
            P::TokenWithAntiquot(q) => {
                if self.cur_kind_name() == self.k.token_antiquot { self.visit_args(|f| f.run(q)) } else { self.run(q) }
            }
            P::Lit(lit) => self.visit_atom(Some(lit.kind)),
            P::HexnumNoAntiquot => self.visit_atom(Some(self.k.hexnum)),
            P::FieldIdxFn => self.visit_atom(Some(self.k.field_idx)),
            P::CommentBody => self.visit_atom(None),
            P::IdentNoAntiquot => self.ident(false),
            P::RawIdentNoAntiquot | P::IdentEq(_) => self.ident(true),
            P::HygieneInfoNoAntiquot(_) | P::PushNone => {
                self.st.trav.left();
                Ok(())
            }
            P::Category(cat, _) => self.category(cat),
            P::WithAntiquot(anti, q, _) => self.orelse_fmt(anti, q),
            P::WithAntiquotSuffixSplice(_, q, suffix) => {
                if self.cur_ends_with_antiquot_suffix_splice() {
                    self.visit_args(|f| {
                        f.run(suffix)?;
                        f.run(q)
                    })
                } else {
                    self.run(q)
                }
            }
            P::Pp(op) => {
                match op {
                    PpOp::HardSpace => self.push_whitespace(Format::text(" ")),
                    PpOp::Space => self.push_line(),
                    PpOp::Line => self.push_whitespace(Format::text("\n")),
                    PpOp::AllowUngrouped => self.st.must_be_grouped = false,
                    PpOp::HardLineUnlessUngrouped => {
                        if self.st.is_ungrouped { self.push_line() } else { self.push_whitespace(Format::text("\n")) }
                    }
                    _ => return err("a pretty-printing combinator without its parser"),
                }
                Ok(())
            }
            P::PpWrap(op, q) => match op {
                PpOp::RealFill => self.fill(|f| f.run(q)),
                PpOp::RealGroup => self.group(|f| f.run(q)),
                PpOp::Indent => self.indent(|f| f.run(q), None),
                PpOp::Dedent => {
                    let n = -self.opts.indent;
                    self.indent(|f| f.run(q), Some(n))
                }
                PpOp::DedentIfGrouped => {
                    self.concat(|f| f.run(q))?;
                    if !self.st.is_ungrouped {
                        let n = -self.opts.indent;
                        self.modify_top(|f| Format::nest(n, f));
                    }
                    Ok(())
                }
                _ => err("a pretty-printing combinator around a parser"),
            },
            P::InterpolatedStr(q) => self.interpolated_str(q),
            P::ParserOfStack(offset, _) => {
                let (parent, idx) = (self.st.trav.parents.last().cloned(), self.st.trav.idxs.last().copied());
                let (Some(parent), Some(idx)) = (parent, idx) else { return err("parserOfStack at the root") };
                let stx = parent.args().get(idx.wrapping_sub(offset as usize)).cloned().unwrap_or(Stx::Missing);
                let k = stx.node_kind().unwrap_or(Name::ANON);
                self.for_kind(k)
            }
            P::IfVerso(_, q, _) => self.run(q),
            P::Ch(c, trailing) => {
                if !trailing {
                    self.reset_lead_word();
                }
                let s = c.to_string();
                self.symbol(&s, &s)
            }
            P::Unsupported(n) => err(format!("no formatter for the unsupported parser {}", self.names().display(n))),
            P::Lean(_, n, _) => err(format!("the formatter of the Lean parser {}", self.names().display(n))),
            other => err(format!("no formatter for parser node {:?}", std::mem::discriminant(&other))),
        }
    }

    fn orelse_fmt(&mut self, a: Pid, b: Pid) -> R<()> {
        if self.cur_kind_name() == self.k.choice {
            // The last choice only.
            self.visit_args(|f| f.orelse_fmt(a, b))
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

    /// `sepByIndent.formatter`.
    fn sep_by_indent(&mut self, q: Pid, psep: Pid) -> R<()> {
        let n = self.cur().args().len();
        let null = self.k.null;
        let is_empty_null = |s: &Stx| matches!(s, Stx::Node(_, k, a) if *k == null && a.is_empty());
        let has_newline_sep = self.cur().args().iter().enumerate().any(|(i, a)| i % 2 == 1 && is_empty_null(a) && i != n - 1);
        self.visit_args(|f| {
            for i in (0..n).rev() {
                if i % 2 == 0 {
                    f.run(q)?;
                } else {
                    // A newline separator: the final one is skipped.
                    f.orelse(
                        |f| f.run(psep),
                        |f| {
                            if i != n - 1 {
                                f.push_whitespace(Format::text("\n"));
                            }
                            f.st.trav.left();
                            Ok(())
                        },
                    )?;
                }
            }
            Ok(())
        })?;
        if has_newline_sep {
            self.push_whitespace(Format::Align(true));
        }
        Ok(())
    }

    fn interpolated_str(&mut self, q: Pid) -> R<()> {
        let k = self.k.interpolated_str_lit;
        let chunks: Vec<Stx> = self.cur().args().iter().rev().cloned().collect();
        self.visit_args(|f| {
            for c in chunks {
                match &c {
                    Stx::Node(_, kk, a) if *kk == k => {
                        if let Some(Stx::Atom(_, v)) = a.first() {
                            f.push(Format::text(v));
                        }
                        f.st.trav.left();
                    }
                    _ => f.run(q)?,
                }
            }
            Ok(())
        })
    }

    /// `symbolNoAntiquot.formatter sym`: the atom `sym` (as written in the parser).
    fn symbol(&mut self, trimmed: &str, written: &str) -> R<()> {
        let (info, pos) = match self.cur() {
            Stx::Atom(info, v) if v.trim() == trimmed.trim() => (*info, Self::expr_pos(self.cur())),
            _ => return Err(Fail::Backtrack),
        };
        self.with_maybe_tag(pos, |f| f.push_token(info, written, false))?;
        self.st.trav.left();
        Ok(())
    }

    /// `unicodeSymbolNoAntiquot.formatter`.
    fn unicode_symbol(&mut self, sym: &str, ascii: &str, w: &Written) -> R<()> {
        let (info, pos, uses_unicode) = match self.cur() {
            Stx::Atom(info, v) => {
                let (u, a) = (v.trim() == sym.trim(), v.trim() == ascii.trim());
                if !(u || a) { return Err(Fail::Backtrack); }
                (*info, Self::expr_pos(self.cur()), u)
            }
            _ => return Err(Fail::Backtrack),
        };
        let tk: &str = if self.opts.unicode && (!w.preserve || uses_unicode) {
            &w.sym
        } else {
            w.ascii.as_deref().unwrap_or(ascii)
        };
        self.with_maybe_tag(pos, |f| f.push_token(info, tk, false))?;
        self.st.trav.left();
        Ok(())
    }

    /// `visitAtom k`.
    fn visit_atom(&mut self, k: Option<Name>) -> R<()> {
        if let Some(k) = k {
            self.check_kind(k)?;
        }
        let (info, v) = match self.cur() {
            Stx::Node(_, _, a) => match a.first() {
                Some(Stx::Atom(info, v)) => (*info, v.clone()),
                _ => return err("not an atom"),
            },
            Stx::Atom(info, v) => (*info, v.clone()),
            _ => return err("not an atom"),
        };
        self.push_token(info, &v, false)?;
        self.st.trav.left();
        Ok(())
    }

    /// `identNoAntiquot.formatter` (`raw`: `rawIdentNoAntiquot.formatter`).
    fn ident(&mut self, raw: bool) -> R<()> {
        let (info, pos, id) = match self.cur() {
            Stx::Ident(info, _, id, _) => (*info, Self::expr_pos(self.cur()), *id),
            _ => return Err(Fail::Backtrack),
        };
        let s = if raw {
            super::names::to_string_with_token(self.src.names(), id, &|_| false)
        } else {
            let id = super::names::simp_macro_scopes(self.src.names_mut(), id);
            let tokens = self.tokens;
            super::names::to_string_with_token(self.src.names(), id, &|s| tokens.contains(s))
        };
        self.with_maybe_tag(pos, |f| f.push_token(info, &s, true))?;
        self.st.trav.left();
        Ok(())
    }

    /// `parseToken`: where the token read from `s` (after whitespace) stops, its trailing whitespace included.
    fn parse_token(&self, s: &str) -> usize {
        let lx = Lexer::new(s, self.tokens);
        match lx.whitespace(0) {
            Ok(i) => match lx.token(i) {
                Ok(t) => t.trail,
                Err(e) => e.pos,
            },
            Err(e) => e.pos,
        }
    }

    /// `pushToken`.
    fn push_token(&mut self, info: Info, tk: &str, ident: bool) -> R<()> {
        // Trailing comments (pushed before the token in right-to-left traversal).
        if let Info::Orig { end, trail, .. } = info
            && end < trail
        {
            let ss = self.text.get(end as usize..trail as usize).unwrap_or("");
            self.push_comments_before(ss);
        }
        if !self.st.lead_word.is_empty() && tk.trim_ascii_end() == tk {
            let insert_space = if ident && self.st.lead_word_ident {
                true
            } else {
                let tk2 = tk.trim_ascii_start();
                let joined = format!("{tk2}{}", self.st.lead_word);
                self.parse_token(&joined) > tk2.len()
            };
            if !insert_space {
                self.push(Format::text(tk));
                self.st.lead_word = if tk.trim_ascii_start() == tk { format!("{tk}{}", self.st.lead_word) } else { String::new() };
            } else {
                self.push_line();
                self.push(Format::text(tk));
                self.st.lead_word = if tk.trim_ascii_start() == tk { tk.to_string() } else { String::new() };
            }
            self.st.lead_word_ident = ident;
        } else {
            if self.st.lead_word.is_empty() {
                self.push(Format::text(tk.trim_ascii_end()));
            } else if tk.ends_with(' ') {
                self.push_line();
                self.push(Format::text(tk.trim_ascii_end()));
            } else {
                self.push(Format::text(tk));
            }
            self.st.lead_word = if tk.trim_ascii_start() == tk { tk.to_string() } else { String::new() };
            self.st.lead_word_ident = ident;
        }
        // Leading comments (pushed after the token in right-to-left traversal).
        if let Info::Orig { lead, pos, .. } = info
            && lead < pos
        {
            let ss = self.text.get(lead as usize..pos as usize).unwrap_or("");
            self.push_comments_after(ss)?;
        }
        Ok(())
    }

    fn push_comments_before(&mut self, ss: &str) {
        let t = ss.trim();
        if t.is_empty() {
            return;
        }
        let start = ss.find(t).unwrap_or(0);
        let (pre, post) = (&ss[..start], &ss[start + t.len()..]);
        if post.contains('\n') {
            self.push_whitespace(Format::text("\n"));
        } else if !self.st.lead_word.is_empty() {
            self.push_line();
        }
        self.push(Format::text(t));
        if pre.contains('\n') {
            self.push_whitespace(Format::text("\n"));
        } else {
            self.push_line();
        }
    }

    fn push_comments_after(&mut self, ss: &str) -> R<()> {
        let t = ss.trim().to_string();
        if t.is_empty() {
            return Ok(());
        }
        let start = ss.find(t.as_str()).unwrap_or(0);
        let pre_nl = ss[..start].contains('\n');
        let post_nl = ss[start + t.len()..].contains('\n');
        let n = -self.opts.indent;
        self.indent(
            |f| {
                if post_nl {
                    f.push_whitespace(Format::text("\n"));
                } else {
                    f.push_line();
                }
                f.push_whitespace(Format::text(&t));
                if pre_nl {
                    f.push_whitespace(Format::text("\n"));
                } else {
                    f.st.lead_word = t.chars().take_while(|c| !c.is_whitespace()).collect();
                }
                Ok(())
            },
            Some(n),
        )
    }

    /// `categoryParser.formatter cat`.
    fn category(&mut self, cat: Name) -> R<()> {
        self.concat(|f| f.category_core(cat))?;
        if !self.st.is_ungrouped {
            let n = self.opts.indent;
            self.modify_top(|f| Format::fill(Format::nest(n, f)));
        }
        Ok(())
    }

    /// `categoryFormatterCore cat`.
    fn category_core(&mut self, cat: Name) -> R<()> {
        let saved_cat = self.cat;
        self.cat = cat;
        self.st.must_be_grouped = true;
        self.st.is_ungrouped = false;
        let r = (|| {
            let k = self.cur_kind_name();
            if k == self.k.choice {
                self.visit_args(|f| {
                    let k = f.cur().node_kind().unwrap_or(Name::ANON);
                    f.for_kind(k)
                })
            } else if cat == self.k.raw_stx {
                err("rawStx formatted by Lean")
            } else if self.cur_ends_with_antiquot() {
                err("an antiquotation in pretty-printed syntax")
            } else if k == self.k.atom {
                err(format!("an atom where category {} is", self.names().display(cat)))
            } else {
                self.for_kind(k)
            }
        })();
        self.cat = saved_cat;
        r?;
        let was = self.st.must_be_grouped;
        self.st.must_be_grouped = true;
        self.st.is_ungrouped = !was;
        Ok(())
    }

    /// `formatterForKind k`: the formatter of the parser declaration of kind `k`, the literals' that of their term
    /// parsers.
    fn for_kind(&mut self, k: Name) -> R<()> {
        if k == self.k.missing {
            self.push(Format::text("<missing>"));
            self.st.trav.left();
            return Ok(());
        }
        if !(self.allow_kind)(k) {
            return err(format!("custom formatter for kind {}", self.names().display(k)));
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
        let (_, p) = match self.ps.cached_decl(self.src, decl) {
            Some(r) => r,
            None => {
                if self.cats.is_empty() {
                    self.cats = self.ps.builtin.cats.keys().copied().collect();
                }
                let cats = self.cats.clone();
                self.ps.parser_of_decl(self.src, &cats, decl).map_err(|e| Fail::Error(format!("no formatter for kind {}: {e}", self.names().display(k))))?
            }
        };
        let pos = Self::expr_pos(self.cur());
        self.with_maybe_tag(pos, |f| f.run(p))
    }
}
