//! Lean's parser combinators (`Lean/Parser/Types.lean`, `Basic.lean`, `Extension.lean`), natively: a parser is a
//! node of a [`Graph`] built from the parser definitions of the environment (`eval.rs`), and [`Engine::run`]
//! applies it to the parser state as the corresponding `ParserFn` does, with the same syntax stack, positions,
//! precedences, errors and caches.
use super::eval::V;
use super::lex::{Kind, LexError, Lexer, Tok};
use super::stx::{Info, Stx};
use super::tokens::TokenTable;
use crate::name::{Name, Names, Part};
use crate::shared::Shared;
use rustc_hash::{FxHashMap, FxHashSet};
use std::rc::Rc;

pub type Pid = u32;

/// A Lean parser function named by its declaration or by its entry in the alias registry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum LeanParser {
    Declaration(Name),
    Alias(Name),
}

impl LeanParser {
    pub fn name(self) -> Name {
        match self {
            Self::Declaration(name) | Self::Alias(name) => name,
        }
    }
}

pub const MAX_PREC: u32 = 1024;

/// Lean's `OrElseOnAntiquotBehavior`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum Antiquot {
    AcceptLhs,
    TakeLongest,
    Merge,
}

/// The primitive parsers and combinators, each the `Parser` of the Lean declaration it is named after.
#[derive(Clone, Debug)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum P {
    /// A parser declaration whose definition is being evaluated (`eval.rs`); afterwards an [`P::Alias`].
    Hole(Name),
    Alias(Pid),
    AndThen(Pid, Pid),
    OrElse(Pid, Pid),
    Node(Name, Pid),
    TrailingNodeAux(Name, Pid),
    Error(Rc<str>),
    ErrorAtSavedPos(Rc<str>, bool),
    CheckPrec(u32),
    CheckLhsPrec(u32),
    SetLhsPrec(u32),
    AddQuotDepth(i32, Pid),
    SuppressInsideQuot(Pid),
    Atomic(Pid),
    Recover(Pid, Pid),
    OptionalNoAntiquot(Pid),
    Lookahead(Pid),
    NotFollowedBy(Pid, Rc<str>),
    ManyNoAntiquot(Pid),
    Many1NoAntiquot(Pid),
    Many1Unbox(Pid),
    SepByNoAntiquot { p: Pid, sep: Pid, trailing: bool, one: bool },
    SymbolNoAntiquot(Rc<str>),
    NonReservedSymbolNoAntiquot(Rc<str>, bool),
    UnicodeSymbolNoAntiquot(Rc<str>, Rc<str>),
    TokenWithAntiquot(Pid),
    /// A literal token of the kind (`numLitNoAntiquot`, `strLitNoAntiquot`, ...), with its first-token key and
    /// the description its errors expect.
    Lit { kind: Name, key: Rc<str>, desc: Rc<str> },
    HexnumNoAntiquot,
    IdentNoAntiquot,
    RawIdentNoAntiquot,
    IdentEq(Name),
    /// `hygieneInfoNoAntiquot`, its node kind (`hygieneInfo`) given for its info.
    HygieneInfoNoAntiquot(Name),
    FieldIdxFn,
    CommentBody,
    CheckWsBefore(Rc<str>),
    CheckNoWsBefore(Rc<str>),
    CheckLinebreakBefore(Rc<str>),
    CheckColEq(Rc<str>),
    CheckColGe(Rc<str>),
    CheckColGt(Rc<str>),
    CheckLineEq(Rc<str>),
    CheckNoImmediateColon,
    WithPosition(Pid),
    WithPositionAfterLinebreak(Pid),
    WithoutPosition(Pid),
    WithForbidden(Rc<str>, Pid),
    WithoutForbidden(Pid),
    Eoi,
    Category(Name, u32),
    WithCache(Name, Pid),
    WithResetCache(Pid),
    SetExpected(Rc<[Rc<str>]>, Pid),
    PushNone,
    WithAntiquot(Pid, Pid, Antiquot),
    WithoutInfo(Pid),
    WithAntiquotSuffixSplice(Name, Pid, Pid),
    Skip,
    /// A parser whose implementation leap does not have: running it is an error naming the declaration.
    Unsupported(Name),
    /// A pretty-printing combinator (`ppSpace`, `ppLine`, ...): nothing to the parser, layout to the formatter.
    Pp(PpOp),
    /// A pretty-printing combinator around a parser (`ppIndent p`, `ppRealGroup p`, ...): the parser, laid out.
    PpWrap(PpOp, Pid),
    /// `sepByIndent p sep psep` (or `sepBy1Indent`): the parser `inner` it unfolds to, and its parsers `p` and
    /// `psep`, which its formatter takes apart.
    SepByIndent { inner: Pid, p: Pid, psep: Pid },
    /// `leadingNode kind prec p`: the parser `inner` it unfolds to, with what its parenthesizer reads.
    LeadingNode { kind: Name, prec: u32, p: Pid, inner: Pid },
    /// `trailingNode kind prec lhsPrec p`: the parser `inner` it unfolds to, with what its parenthesizer reads.
    TrailingNode { kind: Name, prec: u32, lhs_prec: u32, p: Pid, inner: Pid },
    /// A parser written in Lean (a `Parser` structure around a function of its own, like Mathlib's superscripts),
    /// which the host's meta layer runs ([`Interp::lean_run`]): its handle, its declaration, and its info.
    Lean(u32, Name, Rc<PInfo>),
    /// A parser structure: its function and its info.
    Mk(Pid, Rc<PInfo>),
    WithForbiddens(Rc<[Rc<str>]>, Pid),
    /// `withoutVersoSyntax`, `ifVersoFn` and `ifVersoModuleDocsFn` (with `true`).
    WithoutVerso(Pid),
    IfVerso(Pid, Pid, bool),
    /// `withSetOption` (`false`: the `set_option` command on top of the stack) and `withSetOptionValue` (`true`: the
    /// option's name two entries below its value on top): the option set for the parser, which reads only
    /// `doc.verso` and `doc.verso.module`.
    WithSetOption(Pid, bool),
    // The `ParserFn`s parsers are made of; predicates are closures of the graph, run by the [`Interp`].
    TakeUntil(u32),
    TakeWhile(u32),
    Ch(char, bool),
    Raw(Pid, bool),
    FinishCommentBlock(bool, u32),
    CheckStackTop(u32, Rc<str>),
    InterpolatedStr(Pid),
    /// `withOpen` (the command on the stack is an `open`, with `true`) and `withOpenDecl`.
    WithOpen(Pid, bool),
    /// `parserOfStack offset prec`: the parser the identifier `offset` below the top of the stack names.
    ParserOfStack(u32, u32),
}

/// What runs the Lean functions parsers take as arguments: predicates on characters and on syntax.
/// A symbol parser's arguments as written: the symbol, the ASCII one of a unicode symbol, and whether the
/// pretty printer keeps the one the syntax has (`preserveForPP`).
#[derive(Clone, Debug)]
#[derive(serde::Serialize, serde::Deserialize)]
pub struct Written {
    pub sym: Rc<str>,
    pub ascii: Option<Rc<str>>,
    pub preserve: bool,
}

/// The pretty-printing combinators of `Lean.Parser.Extra`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum PpOp {
    HardSpace,
    Space,
    Line,
    AllowUngrouped,
    HardLineUnlessUngrouped,
    RealFill,
    RealGroup,
    Indent,
    Dedent,
    DedentIfGrouped,
}

pub trait Interp {
    fn names(&self) -> &Names;
    fn names_mut(&mut self) -> &mut Names;
    fn pred(&mut self, f: &V, arg: Arg) -> Result<bool, String>;
    /// Whether `n` is a parser declaration (of type `Parser`, `TrailingParser`, `ParserDescr` or
    /// `TrailingParserDescr`).
    fn is_parser_decl(&mut self, n: Name) -> bool;
    /// The parser declarations a name resolves to without fields in the elaborator's scope, with `opened` opened
    /// last (`resolveGlobalName`).
    fn resolve_parser(&mut self, id: Name, opened: &[Name]) -> Vec<Name>;
    /// `ResolveName.resolveNamespace` in the elaborator's scope, with `opened` opened before it.
    fn resolve_namespace(&mut self, id: Name, opened: &[Name]) -> Vec<Name>;
    /// Run the parser written in Lean `h` on `input` in context `c` from state `s`; `native` runs a parser of ours
    /// the Lean code calls, possibly on another input, with the interpreter of the host the Lean code lends it.
    fn lean_run(&mut self, h: u32, input: &str, c: &Ctx, s: &mut St, native: &mut dyn FnMut(&mut dyn Interp, Pid, &str, &Ctx, &mut St)) -> Result<(), String>;
    /// Whether parsers written in Lean run here.
    fn runs_lean(&self) -> bool;
}

pub enum Arg<'s> {
    Char(char),
    Stx(&'s Stx),
}

/// Lean's `FirstTokens`.
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum First {
    Epsilon,
    Unknown,
    Tokens(Vec<Rc<str>>),
    Opt(Vec<Rc<str>>),
}

impl First {
    fn seq(self, q: First) -> First {
        match (self, q) {
            (First::Epsilon, q) => q,
            (First::Opt(a), First::Opt(b)) => First::Opt(cat(a, b)),
            (First::Opt(a), First::Tokens(b)) => First::Tokens(cat(a, b)),
            (First::Opt(_), First::Unknown) => First::Unknown,
            (p, _) => p,
        }
    }
    fn to_optional(self) -> First {
        match self {
            First::Tokens(t) => First::Opt(t),
            t => t,
        }
    }
    fn merge(self, q: First) -> First {
        match (self, q) {
            (First::Epsilon, q) => q.to_optional(),
            (p, First::Epsilon) => p.to_optional(),
            (First::Tokens(a), First::Tokens(b)) => First::Tokens(cat(a, b)),
            (First::Opt(a) | First::Tokens(a), First::Opt(b)) | (First::Opt(a), First::Tokens(b)) => First::Opt(cat(a, b)),
            _ => First::Unknown,
        }
    }
}

fn cat<T>(mut a: Vec<T>, b: Vec<T>) -> Vec<T> {
    a.extend(b);
    a
}

/// Lean's `ParserInfo`: the first tokens, the tokens the parser uses (`collectTokens []`), and the node kinds in the
/// order `collectKinds` inserts them into a set (`p.collectKinds ∘ q.collectKinds` inserts `q`'s first). An interpreted parser supplies the kinds of its evaluated set.
#[derive(Clone, Debug)]
#[derive(serde::Serialize, serde::Deserialize)]
pub struct PInfo {
    pub first: First,
    pub tokens: Vec<Rc<str>>,
    pub kinds: Vec<Name>,
}

impl PInfo {
    pub fn new(first: First, tokens: Vec<Rc<str>>) -> PInfo {
        PInfo { first, tokens, kinds: Vec::new() }
    }
    fn eps() -> PInfo {
        PInfo::new(First::Epsilon, Vec::new())
    }
    fn unknown() -> PInfo {
        PInfo::new(First::Unknown, Vec::new())
    }
    fn atomic(k: &str) -> PInfo {
        PInfo::new(First::Tokens(vec![k.into()]), Vec::new())
    }
    /// `nodeInfo n`: the inner parser's kinds, then `n`.
    fn node(mut self, n: Name) -> PInfo {
        self.kinds.push(n);
        self
    }
}

/// Node kinds the engine itself builds.
#[derive(serde::Serialize, serde::Deserialize)]
pub struct Kinds {
    pub null: Name,
    pub choice: Name,
    pub ident: Name,
    pub hygiene_info: Name,
    pub num: Name,
    pub scientific: Name,
    pub str: Name,
    pub char: Name,
    pub name: Name,
    pub field_idx: Name,
    pub hexnum: Name,
    pub token_antiquot: Name,
    pub antiquot: u32,
    pub antiquot_suffix_splice: Name,
    pub interpolated_str: Name,
    pub open: Name,
    pub open_simple: Name,
    pub open_scoped: Name,
    pub interpolated_str_lit: Name,
    pub syntax: Name,
    pub stx: Name,
    pub eoi: Name,
    pub exit: Name,
    pub import: Name,
}

impl Kinds {
    pub fn new(n: &mut Names) -> Kinds {
        let a = Name::ANON;
        Kinds {
            null: n.str(a, "null"),
            choice: n.str(a, "choice"),
            ident: n.str(a, "ident"),
            hygiene_info: n.str(a, "hygieneInfo"),
            num: n.str(a, "num"),
            scientific: n.str(a, "scientific"),
            str: n.str(a, "str"),
            char: n.str(a, "char"),
            name: n.str(a, "name"),
            field_idx: n.str(a, "fieldIdx"),
            hexnum: n.str(a, "hexnum"),
            token_antiquot: n.str(a, "token_antiquot"),
            antiquot: n.sym("antiquot"),
            antiquot_suffix_splice: n.str(a, "antiquot_suffix_splice"),
            interpolated_str: n.str(a, "interpolatedStrKind"),
            open: n.of("Lean.Parser.Command.open"),
            open_simple: n.of("Lean.Parser.Command.openSimple"),
            open_scoped: n.of("Lean.Parser.Command.openScoped"),
            interpolated_str_lit: n.str(a, "interpolatedStrLitKind"),
            syntax: n.str(a, "syntax"),
            stx: n.str(a, "stx"),
            eoi: n.of("Lean.Parser.Command.eoi"),
            exit: n.of("Lean.Parser.Command.exit"),
            import: n.of("Lean.Parser.Command.import"),
        }
    }
}

/// The parsers: nodes, and their infos once computed.
#[derive(Default)]
#[derive(serde::Serialize, serde::Deserialize)]
pub struct Graph {
    pub(super) nodes: Vec<P>,
    #[serde(with = "info_cache")]
    infos: Vec<Option<Rc<PInfo>>>,
    /// The Lean functions parsers take as arguments.
    #[serde(skip)]
    pub(super) closures: Vec<V>,
    /// The parser of each declaration read.
    pub(super) decls: FxHashMap<Name, Pid>,
    /// Registered aliases and their parser if they take no arguments.
    pub(super) aliases: FxHashMap<Name, Option<Pid>>,
    /// The parsers written in Lean, by declaration and arguments.
    pub(super) lean_apps: FxHashMap<(LeanParser, Vec<Pid>), Pid>,
    /// The symbols of the symbol parsers as written (the parser matches them trimmed), which the formatter emits.
    pub(super) symbols: FxHashMap<Pid, Written>,
    /// The parser declaration each declaration node stands for.
    pub(super) decl_nodes: FxHashMap<Pid, Name>,
    /// The declarations read where Lean does not run (the builtin tables) that failed to run in Lean too.
    #[serde(skip)]
    pub(super) lean_unreadable: rustc_hash::FxHashSet<Name>,
    /// In a forked lane, avoid writing to inherited zygote graph pages.
    #[serde(skip)]
    lane_mode: bool,
    #[serde(skip)]
    lane_nodes: Vec<P>,
    #[serde(skip)]
    lane_overrides: FxHashMap<Pid, P>,
    #[serde(skip)]
    lane_infos: FxHashMap<Pid, Option<Rc<PInfo>>>,
    #[serde(skip)]
    lane_closures: Vec<V>,
    #[serde(skip)]
    lane_decls: FxHashMap<Name, Option<Pid>>,
    #[serde(skip)]
    lane_aliases: FxHashMap<Name, Option<Pid>>,
    #[serde(skip)]
    lane_lean_apps: FxHashMap<(LeanParser, Vec<Pid>), Pid>,
    #[serde(skip)]
    lane_symbols: FxHashMap<Pid, Written>,
    #[serde(skip)]
    lane_decl_nodes: FxHashMap<Pid, Name>,
    #[serde(skip)]
    lane_lean_unreadable: rustc_hash::FxHashSet<Name>,
}

impl Graph {
    pub fn layer_for_lane(&mut self) {
        self.lane_mode = true;
    }
    #[inline]
    pub fn node(&self, id: Pid) -> &P {
        let idx = id as usize;
        if self.lane_mode {
            if idx < self.nodes.len() {
                if let Some(p) = self.lane_overrides.get(&id) {
                    return p;
                }
                &self.nodes[idx]
            } else {
                &self.lane_nodes[idx - self.nodes.len()]
            }
        } else {
            &self.nodes[idx]
        }
    }
    #[inline]
    pub fn closure(&self, id: u32) -> &V {
        let idx = id as usize;
        if idx < self.closures.len() {
            &self.closures[idx]
        } else {
            &self.lane_closures[idx - self.closures.len()]
        }
    }
    pub fn decl_get(&self, d: &Name) -> Option<Pid> {
        if self.lane_mode
            && let Some(&entry) = self.lane_decls.get(d)
        {
            return entry;
        }
        self.decls.get(d).copied()
    }
    pub fn decl_insert(&mut self, d: Name, p: Pid) {
        if self.lane_mode {
            self.lane_decls.insert(d, Some(p));
        } else {
            self.decls.insert(d, p);
        }
    }
    pub fn decl_remove(&mut self, d: &Name) {
        if self.lane_mode {
            if self.decls.contains_key(d) {
                self.lane_decls.insert(*d, None);
            } else {
                self.lane_decls.remove(d);
            }
        } else {
            self.decls.remove(d);
        }
    }
    pub fn alias_get(&self, n: &Name) -> Option<Option<Pid>> {
        if self.lane_mode
            && let Some(&entry) = self.lane_aliases.get(n)
        {
            return Some(entry);
        }
        self.aliases.get(n).copied()
    }
    pub fn alias_insert(&mut self, n: Name, p: Option<Pid>) {
        if self.lane_mode {
            self.lane_aliases.insert(n, p);
        } else {
            self.aliases.insert(n, p);
        }
    }
    pub fn lean_app_get(&self, key: &(LeanParser, Vec<Pid>)) -> Option<Pid> {
        if self.lane_mode
            && let Some(&p) = self.lane_lean_apps.get(key)
        {
            return Some(p);
        }
        self.lean_apps.get(key).copied()
    }
    pub fn lean_app_insert(&mut self, key: (LeanParser, Vec<Pid>), p: Pid) {
        if self.lane_mode {
            self.lane_lean_apps.insert(key, p);
        } else {
            self.lean_apps.insert(key, p);
        }
    }
    pub fn symbol_get(&self, id: Pid) -> Option<&Written> {
        if self.lane_mode
            && let Some(w) = self.lane_symbols.get(&id)
        {
            return Some(w);
        }
        self.symbols.get(&id)
    }
    pub fn symbol_insert(&mut self, id: Pid, w: Written) {
        if self.lane_mode {
            self.lane_symbols.insert(id, w);
        } else {
            self.symbols.insert(id, w);
        }
    }
    pub fn decl_node_get(&self, id: Pid) -> Option<Name> {
        if self.lane_mode
            && let Some(&n) = self.lane_decl_nodes.get(&id)
        {
            return Some(n);
        }
        self.decl_nodes.get(&id).copied()
    }
    pub fn decl_node_insert(&mut self, id: Pid, n: Name) {
        if self.lane_mode {
            self.lane_decl_nodes.insert(id, n);
        } else {
            self.decl_nodes.insert(id, n);
        }
    }
    pub fn unsupported_decl_holes(&self, d: Name) -> Vec<Pid> {
        self.decl_nodes.iter().chain(self.lane_decl_nodes.iter())
            .filter(|&(&p, &n)| n == d && matches!(self.node(p), P::Unsupported(_)))
            .map(|(&p, _)| p)
            .collect()
    }
    pub fn has_unsupported_decl_hole(&self, d: Name) -> bool {
        self.decl_nodes.iter().chain(self.lane_decl_nodes.iter())
            .any(|(&p, &n)| n == d && matches!(self.node(p), P::Unsupported(_)))
    }
    pub fn is_lean_unreadable(&self, d: &Name) -> bool {
        self.lean_unreadable.contains(d) || (self.lane_mode && self.lane_lean_unreadable.contains(d))
    }
    pub fn mark_lean_unreadable(&mut self, d: Name) {
        if self.lane_mode {
            self.lane_lean_unreadable.insert(d);
        } else {
            self.lean_unreadable.insert(d);
        }
    }
    pub fn add(&mut self, p: P) -> Pid {
        if self.lane_mode {
            let id = (self.nodes.len() + self.lane_nodes.len()) as Pid;
            self.lane_nodes.push(p);
            id
        } else {
            self.nodes.push(p);
            self.infos.push(None);
            (self.nodes.len() - 1) as Pid
        }
    }
    pub fn add_closure(&mut self, v: V) -> u32 {
        if self.lane_mode {
            let id = (self.closures.len() + self.lane_closures.len()) as u32;
            self.lane_closures.push(v);
            id
        } else {
            self.closures.push(v);
            (self.closures.len() - 1) as u32
        }
    }
    pub fn set(&mut self, id: Pid, p: P) {
        let idx = id as usize;
        if self.lane_mode {
            if idx < self.nodes.len() {
                self.lane_overrides.insert(id, p);
                self.lane_infos.insert(id, None);
            } else {
                self.lane_nodes[idx - self.nodes.len()] = p;
                self.lane_infos.remove(&id);
            }
        } else {
            self.nodes[idx] = p;
            self.infos[idx] = None;
        }
    }
    /// A parser named by `parserOfStack` reads its declaration's cached info. Intermediate
    /// combinators can compute theirs again from the graph if a later parser uses them.
    pub(super) fn retain_decl_infos(&mut self) {
        let mut keep = vec![false; self.infos.len()];
        for &id in self.decls.values() {
            keep[id as usize] = true;
        }
        for (slot, keep) in self.infos.iter_mut().zip(keep) {
            if !keep { *slot = None; }
        }
    }
    /// The info of a parser whose info was computed.
    pub fn info_cached(&self, id: Pid) -> Rc<PInfo> {
        if self.lane_mode {
            if let Some(slot) = self.lane_infos.get(&id) {
                return slot.clone().expect("parser info computed");
            }
            return self.infos.get(id as usize).and_then(|s| s.clone()).expect("parser info computed");
        }
        self.infos[id as usize].clone().expect("parser info computed")
    }
    /// The parser's info, as Lean's combinators compute it.
    pub fn info(&mut self, id: Pid) -> Rc<PInfo> {
        if self.lane_mode {
            match self.lane_infos.get(&id) {
                Some(Some(i)) => return i.clone(),
                Some(None) => {}
                None => {
                    if let Some(Some(i)) = self.infos.get(id as usize) {
                        return i.clone();
                    }
                }
            }
            let i = self.compute_info(id);
            self.lane_infos.insert(id, Some(i.clone()));
            return i;
        }
        if let Some(i) = &self.infos[id as usize] {
            return i.clone();
        }
        let i = self.compute_info(id);
        self.infos[id as usize] = Some(i.clone());
        i
    }
    fn compute_info(&mut self, id: Pid) -> Rc<PInfo> {
        let p = self.node(id).clone();
        let same = |g: &mut Graph, q: Pid| (*g.info(q)).clone();
        let info = match p {
            P::Hole(n) => panic!("parser info of {n:?} while it is being defined"),
            P::Lean(_, _, i) | P::Mk(_, i) => return i,
            P::Pp(_) => PInfo::eps(),
            P::PpWrap(_, q) | P::SepByIndent { inner: q, .. } | P::LeadingNode { inner: q, .. } | P::TrailingNode { inner: q, .. } => return self.info(q),
            P::Node(n, q) | P::TrailingNodeAux(n, q) => same(self, q).node(n),
            P::Alias(q) | P::Atomic(q) | P::Lookahead(q) | P::Many1NoAntiquot(q) | P::TokenWithAntiquot(q) | P::WithPosition(q) | P::WithPositionAfterLinebreak(q) | P::AddQuotDepth(_, q) | P::SuppressInsideQuot(q) | P::WithoutPosition(q) | P::WithForbidden(_, q) | P::WithoutForbidden(q) | P::WithCache(_, q) | P::WithResetCache(q) | P::SetExpected(_, q) | P::Recover(q, _) | P::WithForbiddens(_, q) | P::WithoutVerso(q) | P::WithSetOption(q, _) | P::WithOpen(q, _) => return self.info(q),
            P::AndThen(a, b) | P::WithAntiquotSuffixSplice(_, a, b) => {
                let (a, b) = (same(self, a), same(self, b));
                PInfo { first: a.first.seq(b.first), tokens: cat(a.tokens, b.tokens), kinds: cat(b.kinds, a.kinds) }
            }
            P::OrElse(a, b) | P::WithAntiquot(a, b, _) => {
                let (a, b) = (same(self, a), same(self, b));
                PInfo { first: a.first.merge(b.first), tokens: cat(a.tokens, b.tokens), kinds: cat(b.kinds, a.kinds) }
            }
            P::OptionalNoAntiquot(q) => {
                let i = same(self, q);
                PInfo { first: i.first.to_optional(), ..i }
            }
            P::ManyNoAntiquot(q) | P::Many1Unbox(q) => PInfo { first: First::Unknown, ..same(self, q) },
            P::SepByNoAntiquot { p, sep, one, .. } => {
                let (a, b) = (same(self, p), same(self, sep));
                PInfo { first: if one { a.first } else { First::Unknown }, tokens: cat(a.tokens, b.tokens), kinds: cat(b.kinds, a.kinds) }
            }
            P::Error(_) | P::CheckPrec(_) | P::CheckLhsPrec(_) | P::SetLhsPrec(_) | P::CheckWsBefore(_) | P::CheckNoWsBefore(_) | P::CheckLinebreakBefore(_) | P::CheckColGe(_) | P::Skip => PInfo::eps(),
            // `nodeInfo hygieneInfoKind epsilonInfo`.
            P::HygieneInfoNoAntiquot(k) => PInfo::eps().node(k),
            P::SymbolNoAntiquot(s) => PInfo::new(First::Tokens(vec![s.clone()]), vec![s]),
            P::NonReservedSymbolNoAntiquot(s, include_ident) => {
                PInfo::new(First::Tokens(if include_ident { vec![s, "ident".into()] } else { vec![s] }), Vec::new())
            }
            P::UnicodeSymbolNoAntiquot(s, a) => PInfo::new(First::Tokens(vec![s.clone(), a.clone()]), vec![s, a]),
            P::Lit { key, .. } => PInfo::atomic(&key),
            P::HexnumNoAntiquot => PInfo::atomic("hexnum"),
            P::IdentNoAntiquot | P::IdentEq(_) => PInfo::atomic("ident"),
            P::FieldIdxFn => PInfo::atomic("fieldIdx"),
            P::WithoutInfo(_) | P::RawIdentNoAntiquot | P::ErrorAtSavedPos(..) | P::NotFollowedBy(..) | P::CheckColEq(_) | P::CheckColGt(_) | P::CheckLineEq(_) | P::CheckNoImmediateColon | P::Eoi | P::Category(..) | P::PushNone | P::CommentBody | P::Unsupported(_) | P::IfVerso(..) | P::TakeUntil(_) | P::TakeWhile(_) | P::Ch(..) | P::Raw(..) | P::FinishCommentBlock(..) | P::CheckStackTop(..) | P::InterpolatedStr(_) | P::ParserOfStack(..) => PInfo::unknown(),
        };
        Rc::new(info)
    }
}

/// Preserve immutable parser-info sharing in the dependency cache.
mod info_cache {
    use super::*;
    use serde::{Deserialize, Serialize};

    pub fn serialize<S: serde::Serializer>(infos: &[Option<Rc<PInfo>>], serializer: S) -> Result<S::Ok, S::Error> {
        let mut ids = FxHashMap::default();
        let mut values = Vec::new();
        let slots: Vec<_> = infos.iter().map(|info| info.as_ref().map(|info| {
            *ids.entry(Rc::as_ptr(info)).or_insert_with(|| {
                let id = u32::try_from(values.len()).expect("parser info index");
                values.push(&**info);
                id
            })
        })).collect();
        (values, slots).serialize(serializer)
    }

    pub fn deserialize<'de, D: serde::Deserializer<'de>>(deserializer: D) -> Result<Vec<Option<Rc<PInfo>>>, D::Error> {
        let (values, slots): (Vec<Rc<PInfo>>, Vec<Option<u32>>) = Deserialize::deserialize(deserializer)?;
        slots.into_iter().map(|slot| slot.map(|id| values.get(id as usize).cloned()
            .ok_or_else(|| serde::de::Error::custom("parser info index out of bounds"))).transpose()).collect()
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn dependency_cache_retains_named_parser_info_and_recomputes_its_children() {
            let mut graph = Graph::default();
            let token = graph.add(P::SymbolNoAntiquot("jsx".into()));
            let node = graph.add(P::Node(Name(7), token));
            let parser = graph.add(P::Alias(node));
            graph.decls.insert(Name(8), parser);
            let expected = graph.info(parser);
            graph.retain_decl_infos();
            let bytes = bincode::serialize(&graph).unwrap();
            let mut restored: Graph = bincode::deserialize(&bytes).unwrap();
            assert!(restored.infos[node as usize].is_none());
            for info in [restored.info_cached(parser), restored.info(node)] {
                assert_eq!(info.first, expected.first);
                assert_eq!(info.tokens, expected.tokens);
                assert_eq!(info.kinds, expected.kinds);
            }
        }

        #[test]
        fn wrappers_share_info_after_cache_roundtrip() {
            let mut graph = Graph::default();
            let token = graph.add(P::SymbolNoAntiquot("token".into()));
            let node = graph.add(P::Node(Name(7), token));
            let mut wrapped = node;
            for _ in 0..64 {
                wrapped = graph.add(P::WithPosition(wrapped));
                graph.info(wrapped);
            }
            let unread = graph.add(P::Alias(wrapped));
            let info = graph.info(node);
            assert!(Rc::ptr_eq(&info, &graph.info(wrapped)));
            assert_eq!(info.tokens.as_slice(), &[Rc::<str>::from("token")]);
            assert_eq!(info.kinds, vec![Name(7)]);
            let inner = graph.info(token);
            assert!(!Rc::ptr_eq(&inner, &info));
            assert!(inner.kinds.is_empty());

            let bytes = bincode::serialize(&graph).unwrap();
            let mut restored: Graph = bincode::deserialize(&bytes).unwrap();
            let info = restored.info_cached(node);
            assert!(Rc::ptr_eq(&info, &restored.info_cached(wrapped)));
            assert!(Rc::ptr_eq(&info, &restored.info(unread)));
            assert_eq!(info.kinds, vec![Name(7)]);
            assert_eq!(bincode::serialize(&restored.info_cached(token)).unwrap(), bincode::serialize(&inner).unwrap());
        }

        #[test]
        fn lane_layering_preserves_zygote_graph_and_invalidates_overridden_info() {
            let mut graph = Graph::default();
            let base_tok = graph.add(P::SymbolNoAntiquot("base".into()));
            let base_hole = graph.add(P::Unsupported(Name(42)));
            graph.decl_node_insert(base_hole, Name(42));
            graph.symbol_insert(base_tok, Written { sym: "base".into(), ascii: None, preserve: false });
            let _ = graph.info(base_tok);
            let _ = graph.info(base_hole);
            let base_nodes_len = graph.nodes.len();
            let base_infos_len = graph.infos.len();

            graph.layer_for_lane();
            let lane_tok = graph.add(P::SymbolNoAntiquot("lane".into()));
            graph.symbol_insert(lane_tok, Written { sym: "lane".into(), ascii: None, preserve: false });
            assert_eq!(graph.nodes.len(), base_nodes_len);
            assert_eq!(graph.infos.len(), base_infos_len);
            assert_eq!(graph.info(lane_tok).tokens.as_slice(), &[Rc::<str>::from("lane")]);
            assert_eq!(graph.symbol_get(base_tok).unwrap().sym.as_ref(), "base");
            assert_eq!(graph.symbol_get(lane_tok).unwrap().sym.as_ref(), "lane");

            // Override a zygote hole in lane mode: updates node and invalidates zygote cached info without touching zygote.
            assert_eq!(graph.unsupported_decl_holes(Name(42)), vec![base_hole]);
            graph.set(base_hole, P::Alias(lane_tok));
            assert!(graph.unsupported_decl_holes(Name(42)).is_empty());
            assert_eq!(graph.info(base_hole).tokens.as_slice(), &[Rc::<str>::from("lane")]);
            assert!(matches!(graph.nodes[base_hole as usize], P::Unsupported(Name(42))));
            assert_eq!(graph.symbols.len(), 1);
            assert_eq!(graph.decl_nodes.len(), 1);
        }
    }
}

/// Lean's `LeadingIdentBehavior`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum Behavior {
    Default,
    Symbol,
    Both,
}

/// Lean's `PrattParsingTables`, keyed by token: identifiers are `ident`, literals their kind's name.
#[derive(Clone, Default)]
#[derive(serde::Serialize, serde::Deserialize)]
pub struct Tables {
    pub leading_table: im::HashMap<Rc<str>, Rc<[(Pid, u32)]>>,
    pub leading_parsers: Vec<(Pid, u32)>,
    pub trailing_table: im::HashMap<Rc<str>, Rc<[(Pid, u32)]>>,
    pub trailing_parsers: Vec<(Pid, u32)>,
}

#[derive(Clone)]
#[derive(serde::Serialize, serde::Deserialize)]
pub struct Category {
    pub decl: Name,
    pub behavior: Behavior,
    pub tables: Tables,
    /// The category's antiquotation parser (`mkCategoryAntiquotParser`).
    pub antiquot: Pid,
    /// The parser of each declaration added to the category.
    pub decls: im::HashMap<Name, Pid>,
}

/// What parsing a command sees of the environment: the token table and the categories.
#[derive(Clone)]
#[derive(serde::Serialize, serde::Deserialize)]
pub struct Scope {
    pub tokens: TokenTable,
    pub cats: im::HashMap<Name, Shared<Category>>,
    /// The scoped entries of the visible modules by namespace, and the namespaces whose entries are active.
    pub scoped: im::HashMap<Name, im::Vector<Scoped>>,
    pub active: FxHashSet<Name>,
    /// The syntax node kinds (`isValidSyntaxNodeKind`).
    pub kinds: crate::name::NameSet,
}

/// A parser-extension entry, its parser already read.
#[derive(Clone)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum Scoped {
    Token(Rc<str>),
    Kind(Name),
    Category(Name, Shared<Category>),
    Parser { cat: Name, decl: Name, leading: bool, p: Pid, prio: u32, first: First },
}

impl Scope {
    /// `activateScoped`: add the entries scoped to `ns`.
    pub fn activate(&mut self, ns: Name) {
        if !self.active.insert(ns) {
            return;
        }
        let scoped = self.scoped.clone();
        for e in scoped.get(&ns).into_iter().flatten() {
            self.apply(e);
        }
    }
    /// `ParserExtension.addEntryImpl`.
    pub fn apply(&mut self, e: &Scoped) {
        match e {
            Scoped::Token(t) => self.tokens.insert(t),
            Scoped::Kind(k) => {
                if !self.kinds.contains(k) {
                    self.kinds.insert(*k);
                }
            }
            Scoped::Category(c, ct) => {
                self.cats.entry(*c).or_insert_with(|| ct.clone());
            }
            Scoped::Parser { cat, decl, leading, p, prio, first } => {
                if let Some(ct) = self.cats.get_mut(cat) {
                    ct.add(*decl, *leading, *p, *prio, first);
                }
            }
        }
    }
}

impl Category {
    /// `addLeadingParser` and `addTrailingParser`: index the parser by its first tokens, or among those
    /// without.
    pub fn add(&mut self, decl: Name, leading: bool, p: Pid, prio: u32, first: &First) {
        self.decls.insert(decl, p);
        let t = &mut self.tables;
        let (table, list) = if leading { (&mut t.leading_table, &mut t.leading_parsers) } else { (&mut t.trailing_table, &mut t.trailing_parsers) };
        match first {
            First::Tokens(tks) | First::Opt(tks) => {
                let mut seen: Vec<&Rc<str>> = Vec::new();
                for tk in tks {
                    if !seen.contains(&tk) {
                        seen.push(tk);
                        let previous = table.get(tk).map_or(&[][..], Rc::as_ref);
                        let candidates = std::iter::once((p, prio)).chain(previous.iter().copied()).collect();
                        table.insert(tk.clone(), candidates);
                    }
                }
            }
            _ => list.insert(0, (p, prio)),
        }
    }
}

/// Lean's `Error`: the token it is at (missing when unset), what was unexpected, and what was expected.
#[derive(Clone, Debug)]
pub struct Error {
    pub unexpected_tk: Stx,
    pub unexpected: Rc<str>,
    pub expected: Vec<Rc<str>>,
}

impl PartialEq for Error {
    fn eq(&self, o: &Error) -> bool {
        self.unexpected == o.unexpected && self.expected == o.expected && self.unexpected_tk.struct_eq(&o.unexpected_tk)
    }
}

impl Error {
    fn new(unexpected: Rc<str>, expected: Vec<Rc<str>>) -> Error {
        Error { unexpected_tk: Stx::Missing, unexpected, expected }
    }
    fn merge(&self, e2: &Error) -> Error {
        Error {
            unexpected_tk: e2.unexpected_tk.clone(),
            unexpected: if e2.unexpected.is_empty() { self.unexpected.clone() } else { e2.unexpected.clone() },
            expected: cat(self.expected.clone(), e2.expected.clone()),
        }
    }
    fn expected(m: &Rc<str>) -> Error {
        Error::new("".into(), vec![m.clone()])
    }

    /// `mkErrorMessage` (`Lean/Parser/Module.lean`) of the error at `pos`, with `trailing` the trailing whitespace of
    /// the syntax stack's last original syntax (`lastTrailing`): where it is reported, where its range ends, and its
    /// text (`Error.toString`).
    pub fn report(&self, pos: u32, trailing: Option<(u32, u32)>) -> (u32, Option<u32>, String) {
        let (mut pos, mut end) = (pos, None);
        let mut unexpected = self.unexpected.to_string();
        if !matches!(self.unexpected_tk, Stx::Missing) {
            if let Some(start) = self.unexpected_tk.head_info().and_then(Info::pos)
                && let Some(stop) = self.unexpected_tk.tail_info().and_then(Info::end)
            {
                (pos, end) = (start, Some(stop));
            }
            unexpected = match &self.unexpected_tk {
                Stx::Ident(..) => "unexpected identifier".into(),
                Stx::Atom(_, v) => format!("unexpected token '{v}'"),
                _ => "unexpected token".into(),
            };
            if let Some((start, stop)) = trailing
                && stop == pos
            {
                pos = start;
            }
        }
        let mut parts = Vec::new();
        if !unexpected.is_empty() {
            parts.push(unexpected);
        }
        if !self.expected.is_empty() {
            let mut expected: Vec<&str> = self.expected.iter().map(|e| &**e).collect();
            expected.sort();
            expected.dedup();
            let n = expected.len();
            let mut text = String::from("expected ");
            for (i, e) in expected.iter().enumerate() {
                text.push_str(e);
                if i + 2 == n {
                    text.push_str(" or ");
                } else if i + 1 < n {
                    text.push_str(", ");
                }
            }
            parts.push(text);
        }
        (pos, end, parts.join("; "))
    }
}

/// Lean's `CacheableParserContext` and the token table and categories in force.
#[derive(Clone)]
pub struct Ctx {
    pub prec: u32,
    pub quot_depth: u32,
    pub suppress_inside_quot: bool,
    pub saved_pos: Option<u32>,
    pub forbidden: Rc<Vec<Rc<str>>>,
    pub scope: Rc<Scope>,
    /// Namespaces opened by an enclosing `open … in` in the command being parsed.
    pub opened: Rc<Vec<Name>>,
    /// The options `doc.verso` and `doc.verso.module`.
    pub verso: bool,
    pub verso_module: Option<bool>,
}

impl Ctx {
    fn same_cacheable(&self, o: &Ctx) -> bool {
        self.prec == o.prec && self.quot_depth == o.quot_depth && self.suppress_inside_quot == o.suppress_inside_quot && self.saved_pos == o.saved_pos && (Rc::ptr_eq(&self.forbidden, &o.forbidden) || self.forbidden == o.forbidden)
    }
}

#[derive(Clone)]
struct TokenCache {
    start: u32,
    stop: u32,
    token: Stx,
}

struct CacheEntry {
    ctx: Ctx,
    stx: Stx,
    lhs_prec: u32,
    pos: u32,
    err: Option<Error>,
}

/// Lean's `ParserState`.
pub struct St {
    pub stack: Vec<Stx>,
    /// `SyntaxStack.drop`: the stack entries below it are hidden from the parser running (`withCacheFn`).
    pub drop: usize,
    pub lhs_prec: u32,
    pub pos: u32,
    pub err: Option<Error>,
    tk_cache: TokenCache,
    cache: FxHashMap<(u32, Name), Vec<CacheEntry>>,
    /// The errors recovered from (`recoveredErrors`): where each is, with the stack's [`St::last_trailing`] after the
    /// recovery.
    pub recovered: Vec<(u32, Option<(u32, u32)>, Error)>,
}

impl St {
    pub fn new(src_len: usize, pos: u32) -> St {
        St { stack: Vec::new(), drop: 0, lhs_prec: 0, pos, err: None, tk_cache: TokenCache { start: src_len as u32 + 1, stop: 0, token: Stx::Missing }, cache: FxHashMap::default(), recovered: Vec::new() }
    }
    pub fn size(&self) -> usize {
        self.stack.len() - self.drop
    }
    pub fn has_error(&self) -> bool {
        self.err.is_some()
    }
    /// `lastTrailing`: the trailing whitespace (start and stop) of the last syntax on the stack whose tail has
    /// original source information.
    pub fn last_trailing(&self) -> Option<(u32, u32)> {
        self.stack[self.drop..].iter().rev().find_map(|x| match x.tail_info() {
            Some(Info::Orig { end, trail, .. }) => Some((end, trail)),
            _ => None,
        })
    }
    fn shrink(&mut self, n: usize) {
        self.stack.truncate(self.drop + n);
    }
    /// The top of the stack; missing when the stack is empty (where Lean's `back` panics and goes on with the
    /// default).
    pub fn back(&self) -> Stx {
        if self.size() > 0 { self.stack.last().unwrap().clone() } else { Stx::Missing }
    }
    fn pop(&mut self) {
        if self.size() > 0 {
            self.stack.pop();
        }
    }
    fn restore(&mut self, sz: usize, pos: u32) {
        self.shrink(sz);
        self.err = None;
        self.pos = pos;
    }
    fn mk_node(&mut self, k: Name, ini: usize) {
        if self.err.is_some() && self.size() == ini {
            self.stack.push(Stx::Missing);
        } else {
            let args: Vec<Stx> = self.stack.drain(self.drop + ini..).collect();
            self.stack.push(Stx::node(k, args));
        }
    }
    fn mk_trailing_node(&mut self, k: Name, ini: usize) {
        let args: Vec<Stx> = self.stack.drain(self.drop + ini - 1..).collect();
        self.stack.push(Stx::node(k, args));
    }
    fn set_error(&mut self, e: Error) {
        self.err = Some(e);
    }
    fn mk_error(&mut self, msg: &Rc<str>) {
        self.set_error(Error::expected(msg));
        self.stack.push(Stx::Missing);
    }
    fn mk_unexpected(&mut self, msg: &str, push_missing: bool) {
        self.set_error(Error::new(msg.into(), Vec::new()));
        if push_missing {
            self.stack.push(Stx::Missing);
        }
    }
    fn mk_error_at(&mut self, msg: &str, pos: u32, ini: Option<usize>) {
        self.pos = pos;
        if let Some(n) = ini {
            self.shrink(n);
        }
        self.set_error(Error::new("".into(), vec![msg.into()]));
        self.stack.push(Stx::Missing);
    }
    /// `mkUnexpectedTokenErrors`: the error is at the token on top of the stack, which becomes missing.
    fn mk_unexpected_token(&mut self, ex: Vec<Rc<str>>, ini_pos: u32) {
        let tk = self.back();
        self.pos = if ini_pos > 0 { ini_pos } else { tk.head_info().and_then(Info::pos).expect("token position") };
        self.set_error(Error { unexpected_tk: tk.clone(), unexpected: "".into(), expected: ex });
        self.pop();
        self.stack.push(Stx::Missing);
    }
}

pub struct Engine<'a> {
    pub g: &'a Graph,
    pub rt: &'a mut dyn Interp,
    pub k: &'a Kinds,
    pub src: &'a str,
    /// The byte offsets of the line starts, for columns ([`line_starts`]).
    pub lines: &'a [u32],
    /// The parsers for antiquotations in token position, `antiquotExpr`.
    pub antiquot_expr: Pid,
    /// Unsupported parsers run, by declaration.
    pub unsupported: FxHashMap<Name, u32>,
    /// The first error running a Lean parser, including errors inside a native callback.
    pub lean_error: Option<(Name, String)>,
    /// Parser declarations the parse named (`parserOfStack`) that are not read yet.
    pub needed: Vec<Name>,
}

impl<'a> Engine<'a> {
    pub fn new(g: &'a Graph, rt: &'a mut dyn Interp, k: &'a Kinds, src: &'a str, lines: &'a [u32], antiquot_expr: Pid) -> Engine<'a> {
        Engine { g, rt, k, src, lines, antiquot_expr, unsupported: FxHashMap::default(), lean_error: None, needed: Vec::new() }
    }

    /// Run a predicate closure; one that fails to evaluate counts as unsupported and is false.
    fn pred(&mut self, f: u32, arg: Arg) -> bool {
        match self.rt.pred(self.g.closure(f), arg) {
            Ok(b) => b,
            Err(e) => {
                let n = self.unsupported.entry(Name::ANON).or_default();
                if *n < 3 {
                    eprintln!("predicate: {e}");
                }
                *n += 1;
                false
            }
        }
    }

    /// `whitespace`, whose errors push nothing.
    pub fn whitespace(&mut self, c: &Ctx, s: &mut St) {
        match Lexer::new(self.src, &c.scope.tokens).whitespace(s.pos as usize) {
            Ok(p) => s.pos = p as u32,
            Err(e) => {
                s.pos = e.pos as u32;
                s.mk_unexpected(e.msg, false);
            }
        }
    }
    /// `tokenFn` from a fresh state: where the token at `pos` ends.
    pub fn token_end(&mut self, c: &Ctx, pos: u32) -> Option<u32> {
        let mut s = St::new(self.src.len(), pos);
        self.token(Vec::new(), c, &mut s);
        (!s.has_error()).then_some(s.pos)
    }

    /// `InputContext.get`: the character at `i`, `'A'` past the end or inside a character.
    fn get(&self, i: u32) -> char {
        self.src.get(i as usize..).and_then(|s| s.chars().next()).unwrap_or('A')
    }
    fn at_end(&self, i: u32) -> bool {
        i as usize >= self.src.len()
    }
    /// The line and the column in characters of `i` (`FileMap.toPosition`).
    fn position(&self, i: u32) -> (usize, usize) {
        let i = i.min(self.src.len() as u32);
        let line = self.lines.partition_point(|&s| s <= i) - 1;
        let start = self.lines[line] as usize;
        let col = self.src.get(start..i as usize).map_or(0, |s| s.chars().count());
        (line, col)
    }

    pub fn run(&mut self, id: Pid, c: &Ctx, s: &mut St) {
        let g = self.g;
        match g.node(id) {
            P::Hole(n) => panic!("parser {n:?} run while it is being defined"),
            P::Alias(q) => self.run(*q, c, s),
            P::AndThen(p, q) => {
                self.run(*p, c, s);
                if !s.has_error() {
                    self.run(*q, c, s);
                }
            }
            P::OrElse(p, q) => self.orelse(*p, *q, Antiquot::Merge, c, s),
            P::Node(k, p) => {
                let ini = s.size();
                self.run(*p, c, s);
                s.mk_node(*k, ini);
            }
            P::TrailingNodeAux(k, p) => {
                let ini = s.size();
                self.run(*p, c, s);
                s.mk_trailing_node(*k, ini);
            }
            P::Error(m) => s.mk_unexpected(m, true),
            P::ErrorAtSavedPos(m, delta) => {
                if let Some(p) = c.saved_pos {
                    let p = if *delta { self.next(p) } else { p };
                    s.pos = p;
                    s.mk_unexpected(m, true);
                }
            }
            P::CheckPrec(p) => {
                if c.prec > *p {
                    s.mk_unexpected("unexpected token at this precedence level; consider parenthesizing the term", true);
                }
            }
            P::CheckLhsPrec(p) => {
                if s.lhs_prec < *p {
                    s.mk_unexpected("unexpected token at this precedence level; consider parenthesizing the term", true);
                }
            }
            P::SetLhsPrec(p) => {
                if !s.has_error() {
                    s.lhs_prec = *p;
                }
            }
            P::AddQuotDepth(d, p) => {
                let c2 = Ctx { quot_depth: (c.quot_depth as i64 + *d as i64).max(0) as u32, ..c.clone() };
                self.run(*p, &c2, s);
            }
            P::SuppressInsideQuot(p) => {
                if c.quot_depth == 0 {
                    let c2 = Ctx { suppress_inside_quot: true, ..c.clone() };
                    self.run(*p, &c2, s);
                } else {
                    self.run(*p, c, s);
                }
            }
            P::Atomic(p) => {
                let ini = s.pos;
                self.run(*p, c, s);
                if s.has_error() {
                    s.pos = ini;
                }
            }
            P::Recover(p, h) => {
                self.run(*p, c, s);
                if let Some(msg) = s.err.take() {
                    let (pos, stack, lhs) = (s.pos, s.stack.clone(), s.lhs_prec);
                    self.run(*h, c, s);
                    s.lhs_prec = lhs;
                    if s.has_error() {
                        s.pos = pos;
                        s.stack = stack;
                        s.err = Some(msg);
                    } else {
                        let trailing = s.last_trailing();
                        s.recovered.push((s.pos, trailing, msg));
                    }
                }
            }
            P::OptionalNoAntiquot(p) => {
                let (ini, pos) = (s.size(), s.pos);
                self.run(*p, c, s);
                if s.has_error() && s.pos == pos {
                    s.restore(ini, pos);
                }
                s.mk_node(self.k.null, ini);
            }
            P::Lookahead(p) => {
                let (ini, pos) = (s.size(), s.pos);
                self.run(*p, c, s);
                if !s.has_error() {
                    s.restore(ini, pos);
                }
            }
            P::NotFollowedBy(p, m) => {
                let (ini, pos) = (s.size(), s.pos);
                self.run(*p, c, s);
                let failed = s.has_error();
                s.restore(ini, pos);
                if !failed {
                    s.mk_unexpected(&format!("unexpected {m}"), true);
                }
            }
            P::ManyNoAntiquot(p) => {
                let ini = s.size();
                self.many_aux(*p, c, s);
                s.mk_node(self.k.null, ini);
            }
            P::Many1NoAntiquot(p) => self.many1(*p, c, s),
            P::Many1Unbox(p) => {
                self.many1(*p, c, s);
                if !s.has_error() {
                    let stx = s.back();
                    if stx.args().len() == 1 {
                        s.pop();
                        s.stack.push(stx.args()[0].clone());
                    }
                }
            }
            P::SepByNoAntiquot { p, sep, trailing, one } => {
                let ini = s.size();
                self.sep_by(*p, *sep, *trailing, ini, !*one, c, s);
            }
            P::SymbolNoAntiquot(sym) => {
                let sym = sym.clone();
                let ex: Rc<str> = format!("'{sym}'").into();
                self.satisfy_symbol(|v| **v == *sym, vec![ex], c, s);
            }
            P::UnicodeSymbolNoAntiquot(sym, ascii) => {
                let (sym, ascii) = (sym.clone(), ascii.clone());
                let ex: Rc<str> = format!("'{sym}', '{ascii}'").into();
                self.satisfy_symbol(|v| **v == *sym || **v == *ascii, vec![ex], c, s);
            }
            P::NonReservedSymbolNoAntiquot(sym, _) => {
                let ex: Rc<str> = format!("'{sym}'").into();
                self.token(vec![ex.clone()], c, s);
                if s.has_error() {
                    return;
                }
                match s.back() {
                    Stx::Atom(_, v) if *v == **sym => {}
                    Stx::Ident(info, (a, b), _, _) if self.src[a as usize..b as usize] == **sym => {
                        s.pop();
                        s.stack.push(Stx::Atom(info, sym.clone()));
                    }
                    _ => s.mk_unexpected_token(vec![ex], 0),
                }
            }
            P::TokenWithAntiquot(p) => {
                self.run(*p, c, s);
                if self.get(s.pos) == '%' {
                    self.token_antiquot(c, s);
                }
            }
            P::Lit { kind, desc, .. } => self.expect_token(*kind, desc, c, s),
            P::HexnumNoAntiquot => {
                let start = s.pos;
                let lx = Lexer::new(self.src, &c.scope.tokens);
                match lx.hex_digits(start as usize) {
                    Ok(stop) => self.push_lit_token(self.k.hexnum, start, stop as u32, &lx, s),
                    Err(e) => self.lex_error(e, s),
                }
            }
            P::IdentNoAntiquot => {
                let (ini, pos) = (s.size(), s.pos);
                self.expect_token(self.k.ident, &"identifier".into(), c, s);
                if !c.forbidden.is_empty()
                    && !s.has_error()
                    && let Stx::Ident(_, (a, b), _, _) = s.back()
                    && c.forbidden.iter().any(|f| **f == self.src[a as usize..b as usize])
                {
                    s.mk_error_at("forbidden token", pos, Some(ini));
                }
            }
            P::RawIdentNoAntiquot => {
                let i = s.pos;
                if self.at_end(i) {
                    s.mk_unexpected("unexpected end of input", true);
                } else {
                    let empty = TokenTable::default();
                    let lx = Lexer::new(self.src, &empty);
                    match lx.ident_parts(i as usize) {
                        Ok((stop, parts)) => {
                            let tok = Tok { kind: Kind::Ident, start: i as usize, stop, trail: 0 };
                            // `mkIdResult`: the identifier pushed, then the whitespace's error if any.
                            let (trail, failed) = match lx.whitespace(stop) {
                                Ok(trail) => (trail, None),
                                Err(e) => (e.pos, Some(e)),
                            };
                            let stx = self.ident_stx(Tok { trail, ..tok }, &parts);
                            s.pos = trail as u32;
                            s.stack.push(stx);
                            if let Some(e) = failed {
                                self.lex_error(e, s);
                            }
                        }
                        Err(e) => self.lex_error(e, s),
                    }
                }
            }
            P::IdentEq(id) => {
                self.token(vec!["identifier".into()], c, s);
                if s.has_error() {
                    return;
                }
                match s.back() {
                    Stx::Ident(_, _, v, _) => {
                        if v != *id {
                            let m = format!("identifier '{}'", self.rt.names().display(*id));
                            s.mk_unexpected_token(vec![m.into()], 0);
                        }
                    }
                    _ => s.mk_unexpected_token(vec!["identifier".into()], 0),
                }
            }
            P::HygieneInfoNoAntiquot(_) => {
                let (pos, trailing_stop) = if s.size() > 0
                    && let prev = s.back()
                    && let Some(Info::Orig { lead, pos, trail, end }) = prev.tail_info()
                {
                    s.pop();
                    s.stack.push(prev.set_tail_info(Info::Orig { lead, pos, trail: end, end }));
                    (end, trail)
                } else {
                    (s.pos, s.pos)
                };
                let id = Stx::Ident(Info::Orig { lead: pos, pos, trail: trailing_stop, end: pos }, (pos, pos), Name::ANON, Vec::new());
                s.stack.push(Stx::node(self.k.hygiene_info, vec![id]));
            }
            P::FieldIdxFn => {
                let (ini, pos) = (s.size(), s.pos);
                let cur = self.get(pos);
                if cur.is_ascii_digit() && cur != '0' {
                    let lx = Lexer::new(self.src, &c.scope.tokens);
                    match lx.field_idx(pos as usize) {
                        Ok(t) => self.push_lit(self.k.field_idx, t, s),
                        Err(e) => self.lex_error(e, s),
                    }
                } else {
                    s.mk_error_at("field index", pos, Some(ini));
                }
            }
            P::CommentBody => {
                let lx = Lexer::new(self.src, &c.scope.tokens);
                // `rawAux`: the atom pushed after its whitespace, also when the whitespace fails.
                let (t, failed) = match lx.comment_body(s.pos as usize) {
                    Ok(t) => (t, None),
                    Err(LexError { token: Some(t), msg, .. }) => (t, Some(msg)),
                    Err(e) => return self.lex_error(e, s),
                };
                let info = Info::Orig { lead: t.start as u32, pos: t.start as u32, trail: t.trail as u32, end: t.stop as u32 };
                s.pos = t.trail as u32;
                s.stack.push(Stx::Atom(info, self.src[t.start..t.stop].into()));
                if let Some(msg) = failed {
                    s.mk_unexpected(msg, false);
                }
            }
            P::CheckWsBefore(m) => {
                if !self.check_tail(&pick_non_none(s, self.k.null), |t, _| t.0 < t.1) {
                    s.mk_error(m);
                }
            }
            P::CheckNoWsBefore(m) => {
                if !self.check_tail(&pick_non_none(s, self.k.null), |t, _| t.0 == t.1) {
                    s.mk_error(m);
                }
            }
            P::CheckLinebreakBefore(m) => {
                if !self.check_tail(&s.back(), |t, src| src[t.0 as usize..t.1 as usize].contains('\n')) {
                    s.mk_error(m);
                }
            }
            P::CheckColEq(m) | P::CheckColGe(m) | P::CheckColGt(m) | P::CheckLineEq(m) => {
                if let Some(saved) = c.saved_pos {
                    let (sl, sc) = self.position(saved);
                    let (l, col) = self.position(s.pos);
                    let ok = match g.node(id) {
                        P::CheckColEq(_) => col == sc,
                        P::CheckColGe(_) => col >= sc,
                        P::CheckColGt(_) => col > sc,
                        _ => l == sl,
                    };
                    if !ok {
                        s.mk_error(m);
                    }
                }
            }
            P::CheckNoImmediateColon => {
                if self.check_tail(&s.back(), |t, _| t.0 == t.1) && !self.at_end(s.pos) && self.get(s.pos) == ':' {
                    s.mk_unexpected("unexpected ':'", true);
                }
            }
            P::WithPosition(p) => {
                let c2 = Ctx { saved_pos: Some(s.pos), ..c.clone() };
                self.run(*p, &c2, s);
            }
            P::WithPositionAfterLinebreak(p) => {
                let prev = s.back();
                if self.check_tail(&prev, |t, src| src[t.0 as usize..t.1 as usize].contains('\n')) {
                    let c2 = Ctx { saved_pos: Some(s.pos), ..c.clone() };
                    self.run(*p, &c2, s);
                } else {
                    self.run(*p, c, s);
                }
            }
            P::WithoutPosition(p) => {
                let c2 = Ctx { saved_pos: None, ..c.clone() };
                self.run(*p, &c2, s);
            }
            P::WithForbidden(tk, p) => {
                if c.forbidden.contains(tk) {
                    self.run(*p, c, s);
                } else {
                    let mut f = (*c.forbidden).clone();
                    f.push(tk.clone());
                    let c2 = Ctx { forbidden: Rc::new(f), ..c.clone() };
                    self.run(*p, &c2, s);
                }
            }
            P::WithoutForbidden(p) => {
                let c2 = Ctx { forbidden: Rc::new(Vec::new()), ..c.clone() };
                self.run(*p, &c2, s);
            }
            P::Eoi => {
                if !self.at_end(s.pos) {
                    s.mk_error(&"expected end of file".into());
                }
            }
            P::Category(cat, prec) => {
                let c2 = Ctx { prec: *prec, ..c.clone() };
                self.with_cache(*cat, &c2, s, |e, c, s| e.category(*cat, c, s));
            }
            P::WithCache(n, p) => {
                let p = *p;
                self.with_cache(*n, c, s, |e, c, s| e.run(p, c, s));
            }
            P::WithResetCache(p) => {
                let drop = std::mem::replace(&mut s.drop, 0);
                let cache = std::mem::take(&mut s.cache);
                self.run(*p, c, s);
                s.cache = cache;
                s.drop = drop;
            }
            P::SetExpected(ex, p) => {
                self.run(*p, c, s);
                if let Some(e) = &mut s.err {
                    e.expected = ex.to_vec();
                }
            }
            P::PushNone => s.stack.push(Stx::node(self.k.null, Vec::new())),
            P::WithAntiquot(a, p, b) => self.with_antiquot(*a, *p, *b, c, s),
            P::WithoutInfo(p) => self.run(*p, c, s),
            P::WithAntiquotSuffixSplice(k, p, suffix) => {
                self.run(*p, c, s);
                if !s.has_error() && self.is_antiquots(&s.back()) {
                    let (ini, pos) = (s.size(), s.pos);
                    self.run(*suffix, c, s);
                    if s.has_error() {
                        s.restore(ini, pos);
                    } else {
                        let kind = self.rt.names_mut().append(*k, self.k.antiquot_suffix_splice);
                        let n = s.size() - 2;
                        s.mk_node(kind, n);
                    }
                }
            }
            P::Skip | P::Pp(_) => {}
            P::PpWrap(_, q) | P::SepByIndent { inner: q, .. } | P::LeadingNode { inner: q, .. } | P::TrailingNode { inner: q, .. } => self.run(*q, c, s),
            P::Mk(f, _) => self.run(*f, c, s),
            P::WithForbiddens(tks, p) => {
                let f = if c.forbidden.is_empty() {
                    tks.to_vec()
                } else {
                    let mut f = (*c.forbidden).clone();
                    let n = f.len();
                    for t in tks.iter() {
                        if !f[..n].contains(t) {
                            f.push(t.clone());
                        }
                    }
                    f
                };
                let c2 = Ctx { forbidden: Rc::new(f), ..c.clone() };
                self.run(*p, &c2, s);
            }
            P::WithoutVerso(p) => {
                let c2 = Ctx { verso: false, ..c.clone() };
                let drop = std::mem::replace(&mut s.drop, 0);
                let cache = std::mem::take(&mut s.cache);
                self.run(*p, &c2, s);
                s.cache = cache;
                s.drop = drop;
            }
            P::WithSetOption(p, value) => {
                let (name, val) = if *value {
                    let n = s.size();
                    if n < 3 { return self.run(*p, c, s); }
                    (s.stack[s.stack.len() - 3].clone(), s.back())
                } else {
                    let top = s.back();
                    if top.node_kind().map(|k| self.rt.names().display(k).to_string()).as_deref() != Some("Lean.Parser.Command.set_option") {
                        return self.run(*p, c, s);
                    }
                    (top.args().get(1).cloned().unwrap_or(Stx::Missing), top.args().get(3).cloned().unwrap_or(Stx::Missing))
                };
                // `optionValueToDataValue?`: only `true` and `false` matter to the options the parser reads.
                let v = match &val { Stx::Atom(_, a) if &**a == "true" => Some(true), Stx::Atom(_, a) if &**a == "false" => Some(false), _ => None };
                let option = match &name { Stx::Ident(_, _, n, _) => Some(self.rt.names().display(self.rt.names().erase_macro_scopes(*n)).to_string()), _ => None };
                let c2 = match (option.as_deref(), v) {
                    (Some("doc.verso"), Some(v)) => Ctx { verso: v, ..c.clone() },
                    (Some("doc.verso.module"), Some(v)) => Ctx { verso_module: Some(v), ..c.clone() },
                    _ => return self.run(*p, c, s),
                };
                // `adaptUncacheableContextFn`: a cache of its own.
                let drop = std::mem::replace(&mut s.drop, 0);
                let cache = std::mem::take(&mut s.cache);
                self.run(*p, &c2, s);
                s.cache = cache;
                s.drop = drop;
            }
            P::IfVerso(a, b, module) => {
                let v = if *module { c.verso_module.unwrap_or(c.verso) } else { c.verso };
                self.run(if v { *a } else { *b }, c, s);
            }
            P::TakeUntil(f) | P::TakeWhile(f) => {
                let until = matches!(g.node(id), P::TakeUntil(_));
                while !self.at_end(s.pos) {
                    let ch = self.get(s.pos);
                    if self.pred(*f, Arg::Char(ch)) == until {
                        break;
                    }
                    s.pos = self.next(s.pos);
                }
            }
            P::Ch(ch, trailing) => {
                let start = s.pos;
                if self.at_end(start) {
                    s.mk_unexpected("unexpected end of input", true);
                } else if self.get(start) == *ch {
                    s.pos = self.next(start);
                    self.raw_aux(start, *trailing, c, s);
                } else {
                    s.mk_unexpected(&format!("'{ch}'"), true);
                }
            }
            P::Raw(p, trailing) => {
                let start = s.pos;
                self.run(*p, c, s);
                if !s.has_error() {
                    self.raw_aux(start, *trailing, c, s);
                }
            }
            P::FinishCommentBlock(push_missing, nesting) => match Lexer::new(self.src, &c.scope.tokens).finish_comment_block(s.pos as usize, *nesting) {
                Ok(p) => s.pos = p as u32,
                Err(e) => {
                    s.pos = e.pos as u32;
                    s.mk_unexpected(e.msg, *push_missing);
                }
            },
            P::CheckStackTop(f, m) => {
                let top = s.back();
                if !self.pred(*f, Arg::Stx(&top)) {
                    s.mk_unexpected(m, true);
                }
            }
            P::InterpolatedStr(p) => self.interpolated_str(*p, c, s),
            P::ParserOfStack(offset, prec) => {
                let c = &Ctx { prec: *prec, ..c.clone() };
                let n = s.size();
                if n < *offset as usize + 1 {
                    return s.mk_unexpected("failed to determine parser using syntax stack, stack is too small", true);
                }
                let Stx::Ident(_, _, id, pre) = s.stack[s.drop + n - *offset as usize - 1].clone() else {
                    return s.mk_unexpected("failed to determine parser using syntax stack, the specified element on the stack is not an identifier", true);
                };
                // `resolveParserNameCore`: a preresolved parser declaration, a category, the parser declarations the
                // name resolves to, and last an alias.
                let preresolved = pre.iter().find_map(|p| match p {
                    crate::syntax::Pre::Decl(d, fields) if fields.is_empty() && self.rt.is_parser_decl(*d) => Some(*d),
                    _ => None,
                });
                let cat = self.rt.names().erase_macro_scopes(id);
                if preresolved.is_none() && c.scope.cats.contains_key(&cat) {
                    self.category(cat, c, s);
                } else {
                    let resolved = match preresolved {
                        Some(d) => vec![d],
                        None => self.rt.resolve_parser(id, &c.opened),
                    };
                    match resolved.as_slice() {
                        [] => match self.g.alias_get(&cat) {
                            Some(Some(p)) => self.run(p, c, s),
                            Some(None) => {
                                let msg = format!("parser alias {}, must not take parameters", self.rt.names().display(id));
                                return s.mk_unexpected(&msg, true);
                            }
                            None => {
                                let k = self.g_name_parser_of_stack();
                                *self.unsupported.entry(k).or_default() += 1;
                                let msg = format!("unknown parser {}", self.rt.names().display(id));
                                return s.mk_unexpected(&msg, true);
                            }
                        },
                        [d] => {
                            let Some(p) = self.g.decl_get(d) else {
                                // Read between parses: the driver reads it and parses the command again.
                                self.needed.push(*d);
                                return s.mk_unexpected("parser not read yet", true);
                            };
                            // `evalParserConst`: the parser's tokens added, in a context that does not share
                            // the parser cache.
                            let mut scope = (*c.scope).clone();
                            for tk in self.g.info_cached(p).tokens.iter() {
                                scope.tokens.insert(tk);
                            }
                            let c2 = Ctx { scope: Rc::new(scope), ..c.clone() };
                            let drop = std::mem::replace(&mut s.drop, 0);
                            let cache = std::mem::take(&mut s.cache);
                            self.run(p, &c2, s);
                            s.cache = cache;
                            s.drop = drop;
                        }
                        _ => {
                            let m = format!("ambiguous parser name {}", self.rt.names().display(id));
                            return s.mk_unexpected(&m, true);
                        }
                    }
                }
                if !s.has_error() && s.size() != n + 1 {
                    s.mk_unexpected("expected parser to return exactly one syntax object", true);
                }
            }
            P::WithOpen(p, whole) => {
                let top = s.back();
                let decl = if !*whole {
                    top
                } else if top.node_kind() == Some(self.k.open) {
                    top.args().get(1).cloned().unwrap_or(Stx::Missing)
                } else {
                    return self.run(*p, c, s);
                };
                let (ids, add_simple) = match decl.node_kind() {
                    Some(k) if k == self.k.open_simple => (decl.args().first().map(|a| a.args().to_vec()).unwrap_or_default(), true),
                    Some(k) if k == self.k.open_scoped => (decl.args().get(1).map(|a| a.args().to_vec()).unwrap_or_default(), false),
                    _ => return self.run(*p, c, s),
                };
                // `withNamespaces`, in a context that does not share the parser cache.
                let mut scope = (*c.scope).clone();
                let mut opened = (*c.opened).clone();
                for id in ids {
                    let Stx::Ident(_, _, n, _) = id else { continue };
                    for ns in self.rt.resolve_namespace(n, &opened) {
                        if add_simple {
                            opened.insert(0, ns);
                        }
                        scope.activate(ns);
                    }
                }
                let c2 = Ctx { scope: Rc::new(scope), opened: Rc::new(opened), ..c.clone() };
                let drop = std::mem::replace(&mut s.drop, 0);
                let cache = std::mem::take(&mut s.cache);
                self.run(*p, &c2, s);
                s.cache = cache;
                s.drop = drop;
            }
            P::Lean(h, decl, _) => {
                let (g, k, src, lines, ae) = (self.g, self.k, self.src, self.lines, self.antiquot_expr);
                let (mut unsupported, mut needed): (FxHashMap<Name, u32>, Vec<Name>) = (FxHashMap::default(), Vec::new());
                let mut lean_error = None;
                let mut native = |rt: &mut dyn Interp, id: Pid, input: &str, c: &Ctx, s: &mut St| {
                    let own;
                    let lines: &[u32] = if input == src {
                        lines
                    } else {
                        own = line_starts(input);
                        &own
                    };
                    let mut e = Engine::new(g, rt, k, input, lines, ae);
                    e.run(id, c, s);
                    for (n, k) in e.unsupported {
                        *unsupported.entry(n).or_default() += k;
                    }
                    needed.extend(e.needed);
                    if lean_error.is_none() { lean_error = e.lean_error; }
                };
                let r = self.rt.lean_run(*h, src, c, s, &mut native);
                for (n, k) in unsupported {
                    *self.unsupported.entry(n).or_default() += k;
                }
                self.needed.extend(needed);
                if self.lean_error.is_none() { self.lean_error = lean_error; }
                if let Err(m) = r {
                    *self.unsupported.entry(*decl).or_default() += 1;
                    s.mk_unexpected(&format!("Lean parser {}: {m}", self.rt.names().display(*decl)), true);
                    self.lean_error.get_or_insert((*decl, m));
                }
            }
            P::Unsupported(n) => {
                // Read where Lean did not run (a builtin table): the driver reads it in Lean, then parses again.
                if self.rt.runs_lean() && !self.g.is_lean_unreadable(n) {
                    self.needed.push(*n);
                    return s.mk_unexpected("parser not read yet", true);
                }
                *self.unsupported.entry(*n).or_default() += 1;
                let m = format!("unsupported parser {}", self.rt.names().display(*n));
                s.mk_unexpected(&m, true);
            }
        }
    }

    /// `rawAux`: the text from `start` as an atom, with the whitespace after it if `trailing`.
    fn raw_aux(&mut self, start: u32, trailing: bool, c: &Ctx, s: &mut St) {
        let stop = s.pos;
        let val: Rc<str> = self.src[start as usize..stop as usize].into();
        let trail = if trailing {
            self.whitespace(c, s);
            s.pos
        } else {
            stop
        };
        s.stack.push(Stx::Atom(Info::Orig { lead: start, pos: start, trail, end: stop }, val));
    }

    /// `interpolatedStrFn`.
    fn interpolated_str(&mut self, p: Pid, c: &Ctx, s: &mut St) {
        let size = s.size();
        let (kind, lit) = (self.k.interpolated_str, self.k.interpolated_str_lit);
        let mut start = s.pos;
        if self.at_end(start) {
            s.mk_unexpected("unexpected end of input", true);
            return;
        }
        if self.get(start) != '"' {
            s.mk_error(&"interpolated string".into());
            return;
        }
        s.pos = self.next(start);
        loop {
            let i = s.pos;
            if self.at_end(i) {
                s.mk_error(&"unterminated string literal".into());
                s.mk_node(kind, size);
                return;
            }
            let cur = self.get(i);
            s.pos = self.next(i);
            if cur == '"' {
                self.node_token(lit, start, c, s);
                s.mk_node(kind, size);
                return;
            } else if cur == '\\' {
                match Lexer::new(self.src, &c.scope.tokens).quoted_char_core(s.pos as usize, true, true) {
                    Ok(j) => s.pos = j as u32,
                    Err(e) => return self.lex_error(e, s),
                }
            } else if cur == '{' {
                self.node_token(lit, start, c, s);
                self.run(p, c, s);
                if s.has_error() {
                    return;
                }
                let i = s.pos;
                if self.get(i) == '}' {
                    s.pos = self.next(i);
                    start = i;
                } else {
                    s.mk_error(&"'}'".into());
                    s.mk_node(kind, size);
                    return;
                }
            }
        }
    }

    /// `mkNodeToken k start` with the whitespace after it.
    fn node_token(&mut self, k: Name, start: u32, c: &Ctx, s: &mut St) {
        if s.has_error() {
            return;
        }
        let stop = s.pos;
        self.whitespace(c, s);
        let info = Info::Orig { lead: start, pos: start, trail: s.pos, end: stop };
        s.stack.push(Stx::node(k, vec![Stx::Atom(info, self.src[start as usize..stop as usize].into())]));
    }

    fn g_name_parser_of_stack(&mut self) -> Name {
        self.rt.names_mut().of("Lean.Parser.parserOfStack")
    }

    fn next(&self, i: u32) -> u32 {
        i + self.src.get(i as usize..).and_then(|s| s.chars().next()).map_or(1, |c| c.len_utf8() as u32)
    }

    fn is_antiquot(&self, stx: &Stx) -> bool {
        matches!(stx, Stx::Node(_, k, _) if matches!(self.rt.names().part(*k), Part::Str(s) if s == self.k.antiquot))
    }
    /// Lean's `isAntiquots`.
    fn is_antiquots(&self, stx: &Stx) -> bool {
        self.is_antiquot(stx) || (stx.node_kind() == Some(self.k.choice) && !stx.args().is_empty() && stx.args().iter().all(|a| self.is_antiquot(a)))
    }

    /// Whether the trailing whitespace of `prev` (its range and the source) satisfies `f`.
    fn check_tail(&self, prev: &Stx, f: impl Fn((u32, u32), &str) -> bool) -> bool {
        match prev.tail_info() {
            Some(Info::Orig { trail, end, .. }) => f((end, trail.max(end)), self.src),
            _ => false,
        }
    }

    fn orelse(&mut self, p: Pid, q: Pid, b: Antiquot, c: &Ctx, s: &mut St) {
        let (ini, pos) = (s.size(), s.pos);
        self.run(p, c, s);
        if let Some(e1) = s.err.clone() {
            if s.pos == pos {
                s.restore(ini, pos);
                self.run(q, c, s);
                if let Some(e2) = &s.err
                    && s.pos == pos
                {
                    s.err = Some(e1.merge(e2));
                }
            }
            return;
        }
        let p_back = s.back();
        if b == Antiquot::AcceptLhs || s.size() != ini + 1 || !self.is_antiquots(&p_back) {
            return;
        }
        let p_pos = s.pos;
        s.restore(ini, pos);
        self.run(q, c, s);
        if s.has_error() {
            s.restore(ini, p_pos);
            s.stack.push(p_back);
            return;
        }
        if s.pos > p_pos {
            return;
        }
        if s.pos < p_pos || b != Antiquot::Merge || s.size() != ini + 1 || !self.is_antiquots(&s.back()) {
            s.restore(ini, p_pos);
            s.stack.push(p_back);
            return;
        }
        let q_back = s.back();
        s.pop();
        for x in [p_back, q_back] {
            if x.node_kind() == Some(self.k.choice) {
                s.stack.extend(x.args().iter().cloned());
            } else {
                s.stack.push(x);
            }
        }
        s.mk_node(self.k.choice, ini);
    }

    fn with_antiquot(&mut self, a: Pid, p: Pid, b: Antiquot, c: &Ctx, s: &mut St) {
        if self.get(s.pos) == '$' {
            self.orelse(a, p, b, c, s);
        } else {
            self.run(p, c, s);
        }
    }

    fn many_aux(&mut self, p: Pid, c: &Ctx, s: &mut St) {
        loop {
            let (ini, pos) = (s.size(), s.pos);
            self.run(p, c, s);
            if s.has_error() {
                if pos == s.pos {
                    s.restore(ini, pos);
                }
                return;
            }
            if pos == s.pos {
                s.mk_unexpected("invalid 'many' parser combinator application, parser did not consume anything", true);
                return;
            }
            if s.size() > ini + 1 {
                s.mk_node(self.k.null, ini);
            }
        }
    }

    fn many1(&mut self, p: Pid, c: &Ctx, s: &mut St) {
        let ini = s.size();
        self.run(p, c, s);
        if !s.has_error() {
            self.many_aux(p, c, s);
        }
        s.mk_node(self.k.null, ini);
    }

    #[allow(clippy::too_many_arguments)]
    fn sep_by(&mut self, p: Pid, sep: Pid, trailing: bool, ini: usize, mut p_opt: bool, c: &Ctx, s: &mut St) {
        let null = self.k.null;
        loop {
            let (sz, pos) = (s.size(), s.pos);
            self.run(p, c, s);
            if s.has_error() {
                if s.pos > pos {
                } else if p_opt {
                    s.restore(sz, pos);
                } else {
                    s.stack.push(Stx::Missing);
                }
                s.mk_node(null, ini);
                return;
            }
            if s.size() > sz + 1 {
                s.mk_node(null, sz);
            }
            let (sz, pos) = (s.size(), s.pos);
            self.run(sep, c, s);
            if s.has_error() {
                s.restore(sz, pos);
                s.mk_node(null, ini);
                return;
            }
            if s.size() > sz + 1 {
                s.mk_node(null, sz);
            }
            p_opt = trailing;
        }
    }

    fn satisfy_symbol(&mut self, ok: impl Fn(&Rc<str>) -> bool, ex: Vec<Rc<str>>, c: &Ctx, s: &mut St) {
        let ini = s.pos;
        self.token(ex.clone(), c, s);
        if s.has_error() {
            return;
        }
        if let Stx::Atom(_, v) = s.back()
            && ok(&v)
        {
            return;
        }
        s.mk_unexpected_token(ex, ini);
    }

    fn expect_token(&mut self, k: Name, desc: &Rc<str>, c: &Ctx, s: &mut St) {
        self.token(vec![desc.clone()], c, s);
        if !s.has_error() && !self.is_of_kind(&s.back(), k) {
            s.mk_unexpected_token(vec![desc.clone()], 0);
        }
    }

    /// Lean's `isOfKind`: an atom's kind is its value as a simple name.
    fn is_of_kind(&self, stx: &Stx, k: Name) -> bool {
        match stx {
            Stx::Node(_, kk, _) => *kk == k,
            Stx::Ident(..) => k == self.k.ident,
            Stx::Atom(_, v) => self.rt.names().prefix(k) == Name::ANON && self.rt.names().last_str(k) == Some(&**v),
            Stx::Missing => false,
        }
    }

    /// `tokenAntiquotFn` after a token: `%$x`.
    fn token_antiquot(&mut self, c: &Ctx, s: &mut St) {
        if s.has_error() {
            return;
        }
        let (ini, pos) = (s.size(), s.pos);
        let steps: [&dyn Fn(&mut Self, &Ctx, &mut St); 5] = [
            &|e, _, s| {
                if !e.check_tail(&pick_non_none(s, e.k.null), |t, _| t.0 == t.1) {
                    s.mk_error(&"".into());
                }
            },
            &|e, c, s| e.satisfy_symbol(|v| &**v == "%", vec!["'%'".into()], c, s),
            &|e, c, s| e.satisfy_symbol(|v| &**v == "$", vec!["'$'".into()], c, s),
            &|e, _, s| {
                if !e.check_tail(&pick_non_none(s, e.k.null), |t, _| t.0 == t.1) {
                    s.mk_error(&"".into());
                }
            },
            &|e, c, s| e.run(e.antiquot_expr, c, s),
        ];
        for f in steps {
            f(self, c, s);
            if s.has_error() {
                s.restore(ini, pos);
                return;
            }
        }
        s.mk_node(self.k.token_antiquot, ini - 1);
    }

    fn with_cache(&mut self, name: Name, c: &Ctx, s: &mut St, p: impl FnOnce(&mut Self, &Ctx, &mut St)) {
        let key = (s.pos, name);
        if let Some(es) = s.cache.get(&key)
            && let Some(r) = es.iter().find(|r| r.ctx.same_cacheable(c))
        {
            let (stx, lhs, pos, err) = (r.stx.clone(), r.lhs_prec, r.pos, r.err.clone());
            s.stack.push(stx);
            s.lhs_prec = lhs;
            s.pos = pos;
            s.err = err;
            return;
        }
        let ini = s.stack.len();
        let drop = std::mem::replace(&mut s.drop, ini);
        s.lhs_prec = 0;
        s.err = None;
        p(self, c, s);
        s.drop = drop;
        assert_eq!(s.stack.len(), ini + 1, "withCacheFn: unexpected stack growth");
        let e = CacheEntry { ctx: c.clone(), stx: s.stack.last().unwrap().clone(), lhs_prec: s.lhs_prec, pos: s.pos, err: s.err.clone() };
        s.cache.entry(key).or_default().push(e);
    }

    /// `categoryParserFnImpl`.
    fn category(&mut self, cat: Name, c: &Ctx, s: &mut St) {
        let cat = if cat == self.k.syntax { self.k.stx } else { cat };
        let scope = c.scope.clone();
        let Some(ct) = scope.cats.get(&cat) else {
            let m = format!("unknown parser category '{}'", self.rt.names().display(cat));
            s.mk_unexpected(&m, true);
            return;
        };
        // `prattParser`: the leading parser, with antiquotations accepted as they are, then the trailing loop.
        if self.get(s.pos) == '$' {
            let (ini, pos) = (s.size(), s.pos);
            self.run(ct.antiquot, c, s);
            if s.has_error() && s.pos == pos {
                let e1 = s.err.clone().unwrap();
                s.restore(ini, pos);
                self.leading(cat, ct, c, s);
                if let Some(e2) = &s.err
                    && s.pos == pos
                {
                    s.err = Some(e1.merge(e2));
                }
            }
        } else {
            self.leading(cat, ct, c, s);
        }
        if !s.has_error() {
            self.trailing_loop(ct, c, s);
        }
    }

    /// `leadingParserAux`.
    fn leading(&mut self, cat: Name, ct: &Category, c: &Ctx, s: &mut St) {
        let ini = s.size();
        let Some(found) = self.indexed(&ct.tables.leading_table, ct.behavior, c, s) else { return };
        let mut ps = ct.tables.leading_parsers.clone();
        ps.extend(found);
        if ps.is_empty() {
            let desc: Rc<str> = self.rt.names().display(cat).into();
            self.token(vec![desc.clone()], c, s);
            if s.has_error() {
                return;
            }
            s.mk_unexpected_token(vec![desc], 0);
            return;
        }
        self.longest_match(None, &ps, c, s);
        if s.size() != ini + 1 {
            s.mk_node(self.k.null, ini);
        }
    }

    /// `trailingLoop`.
    fn trailing_loop(&mut self, ct: &Category, c: &Ctx, s: &mut St) {
        loop {
            let (ini, pos) = (s.size(), s.pos);
            let Some(mut ps) = self.indexed(&ct.tables.trailing_table, Behavior::Default, c, s) else {
                s.restore(ini, pos);
                return;
            };
            if ps.is_empty() && ct.tables.trailing_parsers.is_empty() {
                return;
            }
            let left = s.back();
            s.pop();
            ps.extend(ct.tables.trailing_parsers.iter().copied());
            self.longest_match(Some(left.clone()), &ps, c, s);
            if s.has_error() {
                if s.pos == pos {
                    s.restore(ini - 1, pos);
                    s.stack.push(left);
                }
                return;
            }
        }
    }

    /// `indexed`: the parsers for the next token, or `None` with the error state when there is no token.
    fn indexed(&mut self, map: &im::HashMap<Rc<str>, Rc<[(Pid, u32)]>>, b: Behavior, c: &Ctx, s: &mut St) -> Option<Vec<(Pid, u32)>> {
        let tk = if s.tk_cache.start == s.pos {
            s.tk_cache.token.clone()
        } else {
            let (ini, pos) = (s.size(), s.pos);
            self.token(Vec::new(), c, s);
            if s.has_error() {
                return None;
            }
            let t = s.back();
            s.restore(ini, pos);
            t
        };
        let find = |k: &str| map.get(k).map_or_else(Vec::new, |ps| ps.to_vec());
        Some(match &tk {
            Stx::Atom(_, v) => find(v),
            Stx::Ident(_, _, val, _) => {
                let simple = (self.rt.names().prefix(*val) == Name::ANON).then(|| self.rt.names().last_str(*val)).flatten();
                let by_val = simple.and_then(|v| map.get(v));
                match (b, by_val) {
                    (Behavior::Default, _) | (_, None) => find("ident"),
                    (Behavior::Symbol, Some(ps)) => ps.to_vec(),
                    (Behavior::Both, Some(ps)) => {
                        if simple == Some("ident") {
                            ps.to_vec()
                        } else {
                            let mut v = ps.to_vec();
                            v.extend(find("ident"));
                            v
                        }
                    }
                }
            }
            Stx::Node(_, k, _) => match self.rt.names().last_str(*k) {
                Some(v) if self.rt.names().prefix(*k) == Name::ANON => find(v),
                _ => Vec::new(),
            },
            Stx::Missing => Vec::new(),
        })
    }

    /// `runLongestMatchParser`.
    fn run_longest(&mut self, left: &Option<Stx>, start_lhs: u32, p: Pid, c: &Ctx, s: &mut St) {
        s.lhs_prec = if left.is_some() { start_lhs } else { MAX_PREC };
        let start = s.size();
        if let Some(l) = left {
            s.stack.push(l.clone());
        }
        self.run(p, c, s);
        if s.size() == start + 1 {
        } else if s.has_error() {
            s.shrink(start);
            s.stack.push(Stx::Missing);
        } else {
            s.mk_error(&"longestMatch parsers must generate exactly one Syntax node".into());
        }
    }

    /// `longestMatchFn`.
    fn longest_match(&mut self, left: Option<Stx>, ps: &[(Pid, u32)], c: &Ctx, s: &mut St) {
        match ps {
            [] => s.mk_error(&"longestMatch: empty list".into()),
            [(p, _)] => self.run_longest(&left, s.lhs_prec, *p, c, s),
            [(p, prio), rest @ ..] => {
                let (start, start_lhs, start_pos) = (s.size(), s.lhs_prec, s.pos);
                self.run_longest(&left, s.lhs_prec, *p, c, s);
                let mut prev_prio = *prio;
                for &(p, prio) in rest {
                    let score = |s: &St, prio: u32| (s.pos, if s.err.is_some() { 0 } else { 1 }, prio);
                    let prev = score(s, prev_prio);
                    let (prev_err, prev_stop, prev_size, prev_lhs) = (s.err.clone(), s.pos, s.size(), s.lhs_prec);
                    s.restore(prev_size, start_pos);
                    self.run_longest(&left, start_lhs, p, c, s);
                    match prev.cmp(&score(s, prio)) {
                        std::cmp::Ordering::Less => {
                            let top = s.back();
                            s.shrink(start);
                            s.stack.push(top);
                            prev_prio = prio;
                        }
                        std::cmp::Ordering::Greater => {
                            s.shrink(prev_size);
                            s.lhs_prec = prev_lhs;
                            s.pos = prev_stop;
                            s.err = prev_err;
                        }
                        std::cmp::Ordering::Equal => {
                            match prev_err {
                                None => s.lhs_prec = s.lhs_prec.min(prev_lhs),
                                Some(old) => {
                                    if let Some(e) = &s.err {
                                        let ne = if old == *e { e.clone() } else { old.merge(e) };
                                        s.shrink(prev_size);
                                        s.err = Some(ne);
                                    }
                                }
                            }
                            prev_prio = prio;
                        }
                    }
                }
                if s.size() > start + 1 {
                    s.mk_node(self.k.choice, start);
                }
            }
        }
    }

    /// `tokenFn`.
    pub fn token(&mut self, expected: Vec<Rc<str>>, c: &Ctx, s: &mut St) {
        let i = s.pos;
        if self.at_end(i) {
            s.set_error(Error::new("unexpected end of input".into(), expected));
            s.stack.push(Stx::Missing);
            return;
        }
        if s.tk_cache.start == i {
            s.stack.push(s.tk_cache.token.clone());
            s.pos = s.tk_cache.stop;
            return;
        }
        let lx = Lexer::new(self.src, &c.scope.tokens);
        let (t, failed) = match lx.token(i as usize) {
            Ok(t) => (t, None),
            Err(LexError { token: Some(t), msg, .. }) => (t, Some(msg)),
            Err(e) => return self.lex_error(e, s),
        };
        {
            {
                let stx = match t.kind {
                    Kind::Atom => {
                        let v = &self.src[t.start..t.stop];
                        if c.forbidden.iter().any(|f| **f == *v) {
                            s.mk_error_at("forbidden token", i, None);
                            return;
                        }
                        Stx::Atom(orig(t), v.into())
                    }
                    Kind::Ident => {
                        let (_, parts) = lx.ident_parts(t.start).expect("identifier");
                        self.ident_stx(t, &parts)
                    }
                    Kind::Num => self.lit(self.k.num, t),
                    Kind::Scientific => self.lit(self.k.scientific, t),
                    Kind::Str => self.lit(self.k.str, t),
                    Kind::Char => self.lit(self.k.char, t),
                    Kind::Name => self.lit(self.k.name, t),
                };
                s.pos = t.trail as u32;
                s.stack.push(stx.clone());
                // `mkNodeToken`: the token pushed, then its whitespace's error (`updateTokenCache` caches no error).
                if let Some(msg) = failed {
                    s.mk_unexpected(msg, false);
                    return;
                }
                if s.size() > 0 {
                    s.tk_cache = TokenCache { start: i, stop: s.pos, token: stx };
                }
            }
        }
    }

    fn lex_error(&self, e: LexError, s: &mut St) {
        if e.expected {
            s.mk_error_at(e.msg, e.pos as u32, None);
        } else {
            s.pos = e.pos as u32;
            s.mk_unexpected(e.msg, e.push_missing);
        }
    }

    fn lit(&self, k: Name, t: Tok) -> Stx {
        Stx::node(k, vec![Stx::Atom(orig(t), self.src[t.start..t.stop].into())])
    }
    fn push_lit(&self, k: Name, t: Tok, s: &mut St) {
        s.pos = t.trail as u32;
        s.stack.push(self.lit(k, t));
    }
    fn push_lit_token(&self, k: Name, start: u32, stop: u32, lx: &Lexer, s: &mut St) {
        match lx.whitespace(stop as usize) {
            Ok(trail) => self.push_lit(k, Tok { kind: Kind::Num, start: start as usize, stop: stop as usize, trail }, s),
            // `mkNodeToken`: the literal pushed, then the whitespace's error.
            Err(e) => {
                self.push_lit(k, Tok { kind: Kind::Num, start: start as usize, stop: stop as usize, trail: e.pos }, s);
                self.lex_error(e, s);
            }
        }
    }

    fn ident_stx(&mut self, t: Tok, parts: &[(usize, usize)]) -> Stx {
        let mut n = Name::ANON;
        for &(a, b) in parts {
            n = self.rt.names_mut().str(n, &self.src[a..b]);
        }
        Stx::Ident(orig(t), (t.start as u32, t.stop as u32), n, Vec::new())
    }
}

/// The byte offsets of the line starts of `src`.
pub fn line_starts(src: &str) -> Vec<u32> {
    let mut lines = vec![0];
    lines.extend(src.bytes().enumerate().filter(|&(_, b)| b == b'\n').map(|(i, _)| i as u32 + 1));
    lines
}

fn orig(t: Tok) -> Info {
    Info::Orig { lead: t.start as u32, pos: t.start as u32, trail: t.trail as u32, end: t.stop as u32 }
}

/// `pickNonNone`: the last element of the stack that is not none.
fn pick_non_none(s: &St, null: Name) -> Stx {
    s.stack[s.drop..].iter().rev().find(|x| !x.is_none(null)).cloned().unwrap_or(Stx::Missing)
}
