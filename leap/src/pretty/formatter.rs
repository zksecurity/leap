//! Lean's formatter (`Lean.PrettyPrinter.Formatter`): syntax back to a `Format`, along the parsers that produce
//! it. A right-to-left traversal of the syntax tree runs each parser's formatter (the parser graph walked as the
//! combinator formatters Lean registers walk it), pushing formats on a stack; going right to left, a token knows
//! the text after it, and whether whitespace must separate them.
use super::format::Format;
use crate::name::{Name, Names};
use crate::parse::engine::{Graph, Pid, PpOp};
use crate::parse::flat_parsers::PView;
use crate::parse::lex::Lexer;
use crate::parse::parsers::{Parsers, Src};
use crate::parse::stx::{Info, Stx};
use crate::parse::tokens::TokenTable;
use rustc_hash::FxHashSet;

const MISSING: Stx = Stx::Missing;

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

/// Read-only `Syntax.Traverser`: borrows every node directly from the input tree without cloning `Stx`.
struct Trav<'s> {
    cur: &'s Stx,
    parents: Vec<(&'s Stx, usize)>,
}

impl<'s> Trav<'s> {
    fn new(cur: &'s Stx) -> Self {
        Self { cur, parents: Vec::new() }
    }
    fn down(&mut self, i: usize) {
        let c = self.cur.args().get(i).unwrap_or(&MISSING);
        let p = std::mem::replace(&mut self.cur, c);
        self.parents.push((p, i));
    }
    fn up(&mut self) {
        if let Some((p, _)) = self.parents.pop() {
            self.cur = p;
        }
    }
    fn left(&mut self) {
        if let Some((p, i)) = self.parents.last_mut() {
            *i = i.saturating_sub(1);
            self.cur = p.args().get(*i).unwrap_or(&MISSING);
        }
    }
}

/// The formatter's state (`Formatter.State`).
struct State<'s> {
    trav: Trav<'s>,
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
    pub opts: Opts,
    /// The text source information of the syntax refers to (empty for syntax that has none).
    pub text: &'a str,
    allow_kind: &'c mut dyn FnMut(Name) -> bool,
}

struct FormatterRun<'f, 'a, 'b, 'c, 's> {
    fmt: &'f mut Formatter<'a, 'b, 'c>,
    cat: Name,
    st: State<'s>,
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
        Formatter { ps, src, tokens, cats, k, opts, text, allow_kind }
    }

    /// `formatCategory cat stx`.
    pub fn format_category(&mut self, cat: Name, stx: &Stx) -> Result<Format, String> {
        let mut run = FormatterRun {
            fmt: self,
            cat: Name::ANON,
            st: State {
                trav: Trav::new(stx),
                lead_word: String::new(),
                lead_word_ident: false,
                is_ungrouped: false,
                must_be_grouped: true,
                stack: Vec::new(),
            },
        };
        let r = run.concat(|f| f.fill(|f| f.indent(|f| f.category_core(cat), None)));
        match r {
            Ok(()) => Ok(Format::fill(run.st.stack.into_iter().next().unwrap_or(Format::Nil))),
            Err(Fail::Backtrack) => Err("format: uncaught backtrack exception".into()),
            Err(Fail::Error(m)) => Err(m),
        }
    }
}

impl<'f, 'a, 'b, 'c, 's> FormatterRun<'f, 'a, 'b, 'c, 's> {
    fn names(&self) -> &Names {
        self.fmt.src.names()
    }
    fn g(&self) -> &Graph {
        &self.fmt.ps.g
    }
    fn cur(&self) -> &'s Stx {
        self.st.trav.cur
    }
    fn cur_kind_name(&self) -> Name {
        match self.cur() {
            Stx::Missing => self.fmt.k.missing,
            Stx::Atom(..) => self.fmt.k.atom,
            Stx::Ident(..) => self.fmt.k.ident,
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
        let sp = sp.min(self.st.stack.len());
        let mut acc = Format::Nil;
        for f in self.st.stack.drain(sp..) {
            acc = if acc.is_nil() { f } else { f.append(acc) };
        }
        self.st.stack.push(acc);
        Ok(())
    }
    fn indent(&mut self, x: impl FnOnce(&mut Self) -> R<()>, by: Option<i64>) -> R<()> {
        self.concat(x)?;
        let n = by.unwrap_or(self.fmt.opts.indent);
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
        // `p1` only pushes onto `stack` (each `concat` drains back to its own `sp >= saved_stack_len`)
        // and only descends/ascends within its own subtrees, so saving lengths + top index avoids
        // cloning `parents` and `stack`.
        let saved_cur = self.st.trav.cur;
        let saved_parents_len = self.st.trav.parents.len();
        let saved_top_idx = self.st.trav.parents.last().map(|&(_, idx)| idx);
        let saved_lead_word = self.st.lead_word.clone();
        let saved_lead_word_ident = self.st.lead_word_ident;
        let saved_is_ungrouped = self.st.is_ungrouped;
        let saved_must_be_grouped = self.st.must_be_grouped;
        let saved_stack_len = self.st.stack.len();
        match p1(self) {
            Err(Fail::Backtrack) => {
                self.st.trav.parents.truncate(saved_parents_len);
                if let (Some(top), Some(idx)) = (self.st.trav.parents.last_mut(), saved_top_idx) {
                    top.1 = idx;
                }
                self.st.trav.cur = saved_cur;
                self.st.lead_word = saved_lead_word;
                self.st.lead_word_ident = saved_lead_word_ident;
                self.st.is_ungrouped = saved_is_ungrouped;
                self.st.must_be_grouped = saved_must_be_grouped;
                self.st.stack.truncate(saved_stack_len);
                p2(self)
            }
            r => r,
        }
    }
    fn check_kind(&mut self, k: Name) -> R<()> {
        let ok = match self.cur() {
            Stx::Node(_, j, _) => *j == k,
            Stx::Ident(..) => k == self.fmt.k.ident,
            Stx::Atom(..) => false,
            Stx::Missing => k == self.fmt.k.missing,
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
        match self.g().node_view(p) {
            PView::Hole(n) => err(format!("formatter of {} while it is being defined", self.names().display(n))),
            PView::Alias(q) => self.run(q),
            PView::AndThen(a, b) => {
                self.run(b)?;
                self.run(a)
            }
            PView::OrElse(a, b) => self.orelse_fmt(a, b),
            PView::Node(k, q) => {
                self.check_kind(k)?;
                self.visit_args(|f| f.run(q))
            }
            PView::TrailingNodeAux(k, q) => {
                self.check_kind(k)?;
                self.visit_args(|f| {
                    f.run(q)?;
                    // The leading term, which `q` does not produce.
                    let cat = f.cat;
                    f.category(cat)
                })
            }
            PView::Error(_) | PView::ErrorAtSavedPos(..) | PView::CheckPrec(_) | PView::CheckLhsPrec(_) | PView::SetLhsPrec(_) | PView::Lookahead(_) | PView::NotFollowedBy(..) => Ok(()),
            PView::CheckLinebreakBefore(_) | PView::CheckColEq(_) | PView::CheckColGe(_) | PView::CheckColGt(_) | PView::CheckLineEq(_) | PView::CheckNoImmediateColon | PView::Eoi | PView::Skip | PView::CheckStackTop(..) => Ok(()),
            PView::CheckWsBefore(_) => {
                if !self.st.lead_word.is_empty() {
                    self.push_line();
                }
                Ok(())
            }
            PView::CheckNoWsBefore(_) => {
                self.reset_lead_word();
                Ok(())
            }
            PView::AddQuotDepth(_, q) | PView::SuppressInsideQuot(q) | PView::Atomic(q) | PView::WithPosition(q) | PView::WithPositionAfterLinebreak(q) | PView::WithoutPosition(q) | PView::WithForbidden(_, q) | PView::WithoutForbidden(q) | PView::WithCache(_, q) | PView::WithResetCache(q) | PView::SetExpected(_, q) | PView::WithoutInfo(q) | PView::WithForbiddens(_, q) | PView::WithoutVerso(q) | PView::WithOpen(q, _) | PView::Recover(q, _) => self.run(q),
            PView::Mk(q, _) => self.run(q),
            PView::OptionalNoAntiquot(q) => {
                let empty = self.cur().args().is_empty();
                self.visit_args(|f| if empty { Ok(()) } else { f.run(q) })
            }
            PView::ManyNoAntiquot(q) | PView::Many1NoAntiquot(q) => self.many(q),
            PView::Many1Unbox(q) => {
                if self.cur_kind_name() == self.fmt.k.null { self.many(q) } else { self.run(q) }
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
            PView::SepByIndent { p: q, psep, .. } => self.sep_by_indent(q, psep),
            // `leadingNode` has no formatter of its own; `trailingNode`'s is its unfolding's (`trailingNodeAux`).
            PView::LeadingNode { inner, .. } | PView::TrailingNode { inner, .. } => self.run(inner),
            PView::SymbolNoAntiquot(sym) | PView::NonReservedSymbolNoAntiquot(sym, _) | PView::DocCommentOpen(sym) => {
                let (info, pos) = match self.cur() {
                    Stx::Atom(info, v) if v.trim() == sym.trim() => (*info, Self::expr_pos(self.cur())),
                    _ => return Err(Fail::Backtrack),
                };
                let written = self.g().symbol_get(p).map_or_else(|| sym.to_owned(), |w| w.sym.as_ref().to_owned());
                self.with_maybe_tag(pos, |f| f.push_token(info, &written, false))?;
                self.st.trav.left();
                Ok(())
            }
            PView::UnicodeSymbolNoAntiquot(sym, ascii) => {
                let (info, pos, uses_unicode) = match self.cur() {
                    Stx::Atom(info, v) => {
                        let (u, a) = (v.trim() == sym.trim(), v.trim() == ascii.trim());
                        if !(u || a) { return Err(Fail::Backtrack); }
                        (*info, Self::expr_pos(self.cur()), u)
                    }
                    _ => return Err(Fail::Backtrack),
                };
                let w = self.g().symbol_get(p).map(std::borrow::Cow::into_owned);
                let tk: String = match &w {
                    Some(w) if self.fmt.opts.unicode && (!w.preserve || uses_unicode) => w.sym.to_string(),
                    Some(w) => w.ascii.as_deref().unwrap_or(ascii).to_owned(),
                    None if self.fmt.opts.unicode => sym.to_owned(),
                    None => ascii.to_owned(),
                };
                self.with_maybe_tag(pos, |f| f.push_token(info, &tk, false))?;
                self.st.trav.left();
                Ok(())
            }
            PView::TokenWithAntiquot(q) => {
                if self.cur_kind_name() == self.fmt.k.token_antiquot { self.visit_args(|f| f.run(q)) } else { self.run(q) }
            }
            PView::Lit { kind, .. } => self.visit_atom(Some(kind)),
            PView::HexnumNoAntiquot => self.visit_atom(Some(self.fmt.k.hexnum)),
            PView::FieldIdxFn => self.visit_atom(Some(self.fmt.k.field_idx)),
            PView::CommentBody => self.comment_body(),
            PView::IdentNoAntiquot => self.ident(false),
            PView::RawIdentNoAntiquot | PView::IdentEq(_) => self.ident(true),
            PView::HygieneInfoNoAntiquot(_) | PView::PushNone => {
                self.st.trav.left();
                Ok(())
            }
            PView::Category(cat, _) => self.category(cat),
            PView::WithAntiquot(anti, q, _) => {
                if self.cur_kind_name() == self.fmt.k.choice || self.cur_ends_with_antiquot() {
                    self.orelse_fmt(anti, q)
                } else {
                    self.run(q)
                }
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
            PView::Pp(op) => {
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
            PView::PpWrap(op, q) => match op {
                PpOp::RealFill => self.fill(|f| f.run(q)),
                PpOp::RealGroup => self.group(|f| f.run(q)),
                PpOp::Indent => self.indent(|f| f.run(q), None),
                PpOp::Dedent => {
                    let n = -self.fmt.opts.indent;
                    self.indent(|f| f.run(q), Some(n))
                }
                PpOp::DedentIfGrouped => {
                    self.concat(|f| f.run(q))?;
                    if !self.st.is_ungrouped {
                        let n = -self.fmt.opts.indent;
                        self.modify_top(|f| Format::nest(n, f));
                    }
                    Ok(())
                }
                _ => err("a pretty-printing combinator around a parser"),
            },
            PView::InterpolatedStr(q) => self.interpolated_str(q),
            PView::ParserOfStack(offset, _) => {
                let Some(&(parent, idx)) = self.st.trav.parents.last() else { return err("parserOfStack at the root") };
                let k = parent.args().get(idx.wrapping_sub(offset as usize)).and_then(Stx::node_kind).unwrap_or(Name::ANON);
                self.for_kind(k)
            }
            PView::IfVerso(_, q, _) => self.run(q),
            PView::Ch(c, trailing) => {
                if !trailing {
                    self.reset_lead_word();
                }
                let mut buf = [0u8; 4];
                let s = c.encode_utf8(&mut buf);
                self.symbol(s, s)
            }
            PView::Unsupported(n) => err(format!("no formatter for the unsupported parser {}", self.names().display(n))),
            PView::Lean(_, n, _) => err(format!("the formatter of the Lean parser {}", self.names().display(n))),
            other => err(format!("no formatter for parser node {:?}", std::mem::discriminant(&other))),
        }
    }

    fn orelse_fmt(&mut self, a: Pid, b: Pid) -> R<()> {
        if self.cur_kind_name() == self.fmt.k.choice {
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
        let null = self.fmt.k.null;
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
        let k = self.fmt.k.interpolated_str_lit;
        let args = self.cur().args();
        self.visit_args(|f| {
            for c in args.iter().rev() {
                match c {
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

    /// `visitAtom k`.
    fn visit_atom(&mut self, k: Option<Name>) -> R<()> {
        if let Some(k) = k {
            self.check_kind(k)?;
        }
        let (info, v): (Info, &'s str) = match self.cur() {
            Stx::Node(_, _, a) => match a.first() {
                Some(Stx::Atom(info, v)) => (*info, v),
                _ => return err("not an atom"),
            },
            Stx::Atom(info, v) => (*info, v),
            _ => return err("not an atom"),
        };
        self.push_token(info, v, false)?;
        self.st.trav.left();
        Ok(())
    }

    /// `commentBody.formatter` within its node: the closing `-/`, then the text with the whitespace between them, its trailing whitespace in the
    /// source.
    fn comment_body(&mut self) -> R<()> {
        self.visit_atom(None)?;
        let (info, text): (Info, &'s str) = match self.cur() {
            Stx::Atom(info, v) => (*info, v),
            _ => return err("not an atom"),
        };
        let space = match info {
            Info::Orig { end, trail, .. } => self.fmt.text.get(end as usize..trail as usize).unwrap_or(""),
            _ => " ",
        };
        let token = format!("{text}{space}");
        self.push_token(info, &token, false)?;
        self.st.trav.left();
        self.push_line();
        Ok(())
    }

    /// `identNoAntiquot.formatter` (`raw`: `rawIdentNoAntiquot.formatter`).
    fn ident(&mut self, raw: bool) -> R<()> {
        let (info, pos, id) = match self.cur() {
            Stx::Ident(info, _, id, _) => (*info, Self::expr_pos(self.cur()), *id),
            _ => return Err(Fail::Backtrack),
        };
        let s = if raw {
            super::names::to_string_with_token(self.fmt.src.names(), id, &|_| false)
        } else {
            let id = super::names::simp_macro_scopes(self.fmt.src.names_mut(), id);
            let tokens = self.fmt.tokens;
            super::names::to_string_with_token(self.fmt.src.names(), id, &|s| tokens.contains(s))
        };
        self.with_maybe_tag(pos, |f| f.push_token(info, &s, true))?;
        self.st.trav.left();
        Ok(())
    }

    /// `parseToken`: where the token read from `s` (after whitespace) stops, its trailing whitespace included.
    fn parse_token(&self, s: &str) -> usize {
        let lx = Lexer::new(s, self.fmt.tokens);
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
            let ss = self.fmt.text.get(end as usize..trail as usize).unwrap_or("");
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
            let ss = self.fmt.text.get(lead as usize..pos as usize).unwrap_or("");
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
        let n = -self.fmt.opts.indent;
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
            let n = self.fmt.opts.indent;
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
            if k == self.fmt.k.choice {
                self.visit_args(|f| {
                    let k = f.cur().node_kind().unwrap_or(Name::ANON);
                    f.for_kind(k)
                })
            } else if cat == self.fmt.k.raw_stx {
                err("rawStx formatted by Lean")
            } else if self.cur_ends_with_antiquot() {
                err("an antiquotation in pretty-printed syntax")
            } else if k == self.fmt.k.atom {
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
        if k == self.fmt.k.missing {
            self.push(Format::text("<missing>"));
            self.st.trav.left();
            return Ok(());
        }
        if !(self.fmt.allow_kind)(k) {
            return err(format!("custom formatter for kind {}", self.names().display(k)));
        }
        let decl = if k == self.fmt.k.ident {
            self.fmt.k.term_ident
        } else if k == self.fmt.k.num {
            self.fmt.k.term_num
        } else if k == self.fmt.k.scientific {
            self.fmt.k.term_scientific
        } else if k == self.fmt.k.ch {
            self.fmt.k.term_char
        } else if k == self.fmt.k.str_lit {
            self.fmt.k.term_str
        } else {
            k
        };
        let p = match self.fmt.ps.cached_decl(self.fmt.src, decl) {
            Some(p) => p,
            None => {
                if self.fmt.cats.is_empty() {
                    self.fmt.cats = self.fmt.ps.builtin.cats.keys().copied().collect();
                }
                let cats = self.fmt.cats.clone();
                self.fmt.ps.parser_of_decl(self.fmt.src, &cats, decl).map_err(|e| Fail::Error(format!("no formatter for kind {}: {e}", self.names().display(k))))?.1
            }
        };
        let pos = Self::expr_pos(self.cur());
        self.with_maybe_tag(pos, |f| f.run(p))
    }
}
