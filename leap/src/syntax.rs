//! Lean syntax trees, read from the corpus JSON (bench/term-elab.md).
use crate::name::{Name, Names};
pub use crate::parse::stx::Info;
use rustc_hash::FxHashSet;
use serde_json::Value;
use std::sync::Arc;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum Pre {
    Namespace(Name),
    Decl(Name, Vec<Arc<str>>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IdentExtra {
    pub pre: Vec<Pre>,
    pub raw: Option<Arc<str>>,
}

/// Default `rawVal` text for a synthetic identifier without stored spelling: `Name.toString` of the
/// name with macro scopes erased (matching stock quotations and `IdentRaw` fallbacks).
pub fn default_ident_raw(names: &Names, n: Name) -> String {
    crate::pretty::names::to_string(names, names.erase_macro_scopes(n))
}

/// Whether `raw` equals [`default_ident_raw`]`(names, n)`, avoiding allocation for single-component names.
pub fn is_default_ident_raw(names: &Names, n: Name, raw: &str) -> bool {
    let base = names.erase_macro_scopes(n);
    if !base.is_anon()
        && names.prefix(base).is_anon()
        && let crate::name::Part::Str(sym) = names.part(base)
    {
        let s = names.sym_str(sym);
        if raw == s {
            let mut chars = s.chars();
            if chars.next().is_some_and(crate::parse::chars::is_id_first)
                && chars.all(crate::parse::chars::is_id_rest)
            {
                return true;
            }
        } else if !raw.starts_with('«') {
            return false;
        }
    }
    crate::pretty::names::to_string(names, base) == raw
}

/// Optional per-identifier metadata (preresolved names and/or explicit `rawVal` text when not recovered from
/// `Info::Orig`). Keeps `Node` at 32 bytes with zero heap allocation for ordinary parsed identifiers.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct IdentMeta(Option<Box<IdentExtra>>);

impl IdentMeta {
    pub const EMPTY: Self = Self(None);

    pub fn new(pre: Vec<Pre>, raw: Option<Arc<str>>) -> Self {
        if pre.is_empty() && raw.is_none() {
            Self(None)
        } else {
            Self(Some(Box::new(IdentExtra { pre, raw })))
        }
    }

    pub fn from_pre(pre: Vec<Pre>) -> Self {
        Self::new(pre, None)
    }

    pub fn pre(&self) -> &[Pre] {
        self.0.as_deref().map_or(&[], |e| &e.pre)
    }

    pub fn raw_val(&self) -> Option<&str> {
        self.0.as_deref().and_then(|e| e.raw.as_deref())
    }

    pub fn raw_arc(&self) -> Option<Arc<str>> {
        self.0.as_deref().and_then(|e| e.raw.clone())
    }
}

#[derive(Debug)]
pub enum Node {
    Missing,
    Atom(Arc<str>),
    Ident(Name, IdentMeta),
    Node(Name, Vec<Syntax>),
}

/// A syntax tree, cheap to clone, with the source information of its root (Lean's `SourceInfo`; none for a tree
/// the elaborator makes).
#[derive(Clone, Debug)]
pub struct Syntax(pub Arc<Node>, pub Info);

impl Syntax {
    /// The parser's tree of this one (the inverse of `Stx::to_syntax`): an identifier's raw text comes from its
    /// explicit `rawVal` when present, else its original source range.
    pub fn to_stx(&self) -> crate::parse::stx::Stx {
        use crate::parse::stx::{IdentRaw, Stx};
        match &*self.0 {
            Node::Missing => Stx::Missing,
            Node::Atom(v) => Stx::Atom(self.1, v.clone()),
            Node::Ident(n, meta) => {
                let raw = if let Some(text) = meta.raw_arc() {
                    IdentRaw::Text(text)
                } else {
                    match self.1 {
                        Info::Orig { pos, end, .. } => IdentRaw::Span(pos, end),
                        Info::Synth { .. } | Info::None => IdentRaw::EMPTY,
                    }
                };
                Stx::Ident(self.1, raw, *n, meta.pre().to_vec())
            }
            Node::Node(k, args) => Stx::Node(self.1, *k, args.iter().map(|a| a.to_stx()).collect()),
        }
    }
    pub fn of_node(node: Node) -> Syntax {
        Syntax(Arc::new(node), Info::None)
    }
    pub fn with_info(node: Node, info: Info) -> Syntax {
        Syntax(Arc::new(node), info)
    }
    /// The tree with `info` as the information of each atom, identifier and node that has none, as a quotation's
    /// syntax has `SourceInfo.fromRef` of its reference.
    pub fn with_ref_info(&self, info: Info) -> Syntax {
        let own = if matches!(self.1, Info::None) { info } else { self.1 };
        match &*self.0 {
            Node::Node(k, args) => Syntax::with_info(Node::Node(*k, args.iter().map(|a| a.with_ref_info(info)).collect()), own),
            _ => Syntax(self.0.clone(), own),
        }
    }
    /// This syntax with `info` as its own information when it has none, its children unchanged: what a quotation
    /// makes has its reference's (`SourceInfo.fromRef`), and the syntax it splices in keeps its own.
    pub fn quoted_at(self, info: Info) -> Syntax {
        if matches!(self.1, Info::None) { Syntax(self.0, info) } else { self }
    }
    pub(crate) fn range_with_trailing(&self) -> Option<std::ops::Range<u32>> {
        let start = self.head_pos()?;
        match self.tail_info()? {
            Info::Orig { trail, .. } => Some(start..trail),
            Info::Synth { end, .. } => Some(start..end),
            Info::None => None,
        }
    }

    /// Lean's `getPos?`: the position of the leftmost token or positioned node.
    pub fn head_pos(&self) -> Option<u32> {
        self.head_info().and_then(|info| info.pos())
    }

    /// Lean's `Syntax.getHeadInfo?`. A leaf with no source info still supplies the head.
    pub fn head_info(&self) -> Option<Info> {
        match &*self.0 {
            Node::Missing => None,
            Node::Node(_, children) if self.1 == Info::None => children.iter().find_map(Syntax::head_info),
            _ => Some(self.1),
        }
    }

    /// Lean's `Syntax.getHead?`: the leftmost positioned atom or identifier, or the leftmost node with source
    /// information.
    pub fn head(&self) -> Option<Syntax> {
        match &*self.0 {
            Node::Missing => None,
            Node::Atom(_) | Node::Ident(..) => self.1.pos().map(|_| self.clone()),
            Node::Node(_, children) if self.1 == Info::None => children.iter().find_map(Syntax::head),
            Node::Node(..) => Some(self.clone()),
        }
    }

    /// Lean's `getTailInfo?`, including the trailing whitespace of an original token.
    pub fn tail_info(&self) -> Option<Info> {
        match &*self.0 {
            Node::Missing => None,
            Node::Node(_, children) if self.1 == Info::None => children.iter().rev().find_map(Syntax::tail_info),
            _ => Some(self.1),
        }
    }

    /// Lean's `getPos? (canonicalOnly := true)`: the position of the leftmost token or positioned node when its
    /// information is original or canonical.
    pub fn head_pos_canonical(&self) -> Option<u32> {
        match self.head_info()? {
            Info::Orig { pos, .. } | Info::Synth { pos, canonical: true, .. } => Some(pos),
            _ => None,
        }
    }

    /// Lean's `getTailPos? (canonicalOnly := true)`: the end of the rightmost token or positioned node when its
    /// information is original or canonical.
    pub fn tail_end_canonical(&self) -> Option<u32> {
        match self.tail_info()? {
            Info::Orig { end, .. } | Info::Synth { end, canonical: true, .. } => Some(end),
            _ => None,
        }
    }

    /// The end of the tree's tail, its root's or else its last child's that has one.
    pub fn tail_end(&self) -> Option<u32> {
        let own = match self.1 {
            Info::None => None,
            Info::Orig { end, .. } | Info::Synth { end, .. } => Some(end),
        };
        own.or_else(|| self.args().iter().rev().find_map(|a| a.tail_end()))
    }

    /// Lean's `Syntax.unsetTrailing` on a piece of syntax spliced into a suggestion.
    pub fn unset_trailing(&self) -> Syntax {
        fn set_tail(s: &Syntax, info: Info) -> Option<Syntax> {
            match &*s.0 {
                Node::Missing => None,
                Node::Atom(_) | Node::Ident(..) => Some(Syntax(s.0.clone(), info)),
                Node::Node(k, children) => {
                    let (index, last) = children.iter().enumerate().rev()
                        .find_map(|(i, c)| Some((i, set_tail(c, info)?)))?;
                    let mut args = children.clone();
                    args[index] = last;
                    Some(Syntax::with_info(Node::Node(*k, args), s.1))
                }
            }
        }
        match self.tail_info() {
            Some(Info::Orig { lead, pos, end, .. }) =>
                set_tail(self, Info::Orig { lead, pos, end, trail: end }).unwrap_or_else(|| self.clone()),
            _ => self.clone(),
        }
    }

    /// Lean's `SourceInfo.fromRef`: synthetic, the range of `self`; none when it has no position.
    pub fn synth_info(&self) -> Info {
        match (self.head_pos(), self.tail_end()) {
            (Some(pos), Some(end)) => Info::Synth { pos, end, canonical: false },
            _ => Info::None,
        }
    }

    /// Lean's `SourceInfo.fromRef (canonical := true)`: canonical synthetic range when `self`'s head and tail
    /// positions are original or canonical synthetic, otherwise non-canonical synthetic when positioned, or none.
    pub fn synth_info_canonical(&self) -> Info {
        match (self.head_pos_canonical(), self.tail_end_canonical()) {
            (Some(pos), Some(end)) => Info::Synth { pos, end, canonical: true },
            _ => self.synth_info(),
        }
    }

    /// The source ranges of the components of an original identifier, including identifier escapes.
    /// As in `Syntax.identComponents?`, mismatched source and name arity leave the original range intact.
    pub fn identifier_component_spans(&self, text: &str, count: usize) -> Vec<Info> {
        use crate::parse::chars::{ID_BEGIN_ESCAPE, ID_END_ESCAPE, is_id_first, is_id_rest};
        let Info::Orig { lead, pos, end, trail } = self.1 else { return Vec::new() };
        let Some(mut raw) = text.get(pos as usize..end as usize) else { return Vec::new() };
        let mut spans = Vec::with_capacity(count);
        let mut start = pos;
        while let Some(first) = raw.chars().next() {
            let len = if first == ID_BEGIN_ESCAPE {
                let Some(i) = raw.find(ID_END_ESCAPE) else { return Vec::new() };
                i + ID_END_ESCAPE.len_utf8()
            } else if is_id_first(first) {
                raw.find(|c| !is_id_rest(c)).unwrap_or(raw.len())
            } else if first.is_ascii_digit() {
                raw.find(|c: char| !c.is_ascii_digit()).unwrap_or(raw.len())
            } else { return Vec::new() };
            let stop = start + len as u32;
            spans.push(Info::Orig { lead: if start == pos { lead } else { start }, pos: start,
                end: stop, trail: if stop == end { trail } else { stop } });
            if stop == end { return if spans.len() == count { spans } else { Vec::new() }; }
            let Some(rest) = raw[len..].strip_prefix('.') else { return Vec::new() };
            start = stop + 1;
            raw = rest;
        }
        Vec::new()
    }

    /// Replace source information throughout a syntax tree, preserving identifiers and their pre-resolutions.
    pub fn with_source_info_recursive(&self, info: Info) -> Syntax {
        if let Node::Node(k, args) = &*self.0 {
            let args = args.iter().map(|a| a.with_source_info_recursive(info)).collect();
            Syntax::with_info(Node::Node(*k, args), info)
        } else {
            Syntax(self.0.clone(), info)
        }
    }
    /// A quotation's syntax at `info` (`SourceInfo.fromRef`): new tokens without source information take `info`;
    /// syntax returned from an antiquotation in `original` retains its own source information.
    pub fn with_quotation_info(&self, info: Info, original: &Syntax) -> Syntax {
        if Arc::ptr_eq(&self.0, &original.0) || original.args().iter().any(|arg| Arc::ptr_eq(&self.0, &arg.0)) {
            return self.clone();
        }
        fn collect(s: &Syntax, nodes: &mut FxHashSet<usize>) {
            nodes.insert(Arc::as_ptr(&s.0) as usize);
            for child in s.args() { collect(child, nodes); }
        }
        fn fill(s: &Syntax, info: Info, original: &FxHashSet<usize>, root: bool) -> Syntax {
            if original.contains(&(Arc::as_ptr(&s.0) as usize)) { return s.clone(); }
            match &*s.0 {
                Node::Node(k, args) => {
                    let args = args.iter().map(|a| fill(a, info, original, false)).collect();
                    let own = if root && s.1 == Info::None { info } else { s.1 };
                    Syntax::with_info(Node::Node(*k, args), own)
                }
                Node::Atom(_) | Node::Ident(..) if s.1 == Info::None => Syntax(s.0.clone(), info),
                _ => s.clone(),
            }
        }
        let mut nodes = FxHashSet::default();
        collect(original, &mut nodes);
        fill(self, info, &nodes, true)
    }
    pub fn missing() -> Syntax {
        Syntax::of_node(Node::Missing)
    }
    pub fn node(kind: Name, args: Vec<Syntax>) -> Syntax {
        Syntax::of_node(Node::Node(kind, args))
    }
    /// Lean's `Syntax.mkSep`: a null node with a separator between each pair of elements.
    pub fn sep(null: Name, elements: impl IntoIterator<Item = Syntax>, separator: Syntax) -> Syntax {
        let mut entries = Vec::new();
        for element in elements {
            if !entries.is_empty() {
                entries.push(separator.clone());
            }
            entries.push(element);
        }
        Syntax::node(null, entries)
    }
    pub fn atom(s: &str) -> Syntax {
        Syntax::of_node(Node::Atom(s.into()))
    }
    pub fn ident(n: Name) -> Syntax {
        Syntax::of_node(Node::Ident(n, IdentMeta::EMPTY))
    }
    pub fn kind(&self) -> Name {
        match &*self.0 {
            Node::Node(k, _) => *k,
            _ => Name::ANON,
        }
    }
    /// Lean's `Syntax.getKind`, including the pseudo-kinds of leaves.
    pub fn kind_in(&self, names: &mut Names) -> Name {
        match &*self.0 {
            Node::Node(k, _) => *k,
            Node::Ident(..) => names.of("ident"),
            Node::Atom(value) => names.str(Name::ANON, value),
            Node::Missing => names.of("missing"),
        }
    }
    pub fn args(&self) -> &[Syntax] {
        match &*self.0 {
            Node::Node(_, a) => a,
            _ => &[],
        }
    }
    /// Replace an argument, preserving the source information of the containing node.
    pub fn set_arg(&self, i: usize, value: Syntax) -> Syntax {
        let Node::Node(k, args) = &*self.0 else { return self.clone() };
        if i >= args.len() { return self.clone(); }
        let mut args = args.clone();
        args[i] = value;
        Syntax::with_info(Node::Node(*k, args), self.1)
    }
    /// The `i`-th child, or missing.
    pub fn arg(&self, i: usize) -> Syntax {
        self.args().get(i).cloned().unwrap_or_else(Syntax::missing)
    }
    pub fn nargs(&self) -> usize {
        self.args().len()
    }
    /// Compare the represented syntax modulo source positions, as Lean does for macro alternatives.
    pub fn struct_eq(&self, other: &Self) -> bool {
        if Arc::ptr_eq(&self.0, &other.0) { return true; }
        match (&*self.0, &*other.0) {
            (Node::Missing, Node::Missing) => true,
            (Node::Ident(a, p), Node::Ident(b, q)) => a == b && p.pre() == q.pre(),
            (Node::Atom(a), Node::Atom(b)) => a == b,
            (Node::Node(k, xs), Node::Node(l, ys)) => k == l && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| x.struct_eq(y)),
            _ => false,
        }
    }
    pub fn is_missing(&self) -> bool {
        matches!(&*self.0, Node::Missing)
    }
    /// Lean's `hasMissing`.
    pub fn has_missing(&self) -> bool {
        match &*self.0 {
            Node::Missing => true,
            Node::Node(_, args) => args.iter().any(Syntax::has_missing),
            _ => false,
        }
    }
    pub fn is_ident(&self) -> bool {
        matches!(&*self.0, Node::Ident(..))
    }
    /// Lean's `getId`: the identifier's name, or the anonymous name of anything else, such as an identifier that isn't
    /// typed yet.
    pub fn get_id(&self) -> Name { self.ident_name().unwrap_or(Name::ANON) }
    pub fn ident_name(&self) -> Option<Name> {
        match &*self.0 {
            Node::Ident(n, _) => Some(*n),
            _ => None,
        }
    }
    pub fn pre(&self) -> &[Pre] {
        match &*self.0 {
            Node::Ident(_, meta) => meta.pre(),
            _ => &[],
        }
    }
    pub fn ident_raw(&self) -> Option<&str> {
        match &*self.0 {
            Node::Ident(_, meta) => meta.raw_val(),
            _ => None,
        }
    }
    pub fn atom_val(&self) -> Option<&str> {
        match &*self.0 {
            Node::Atom(a) => Some(a),
            _ => None,
        }
    }
    /// Whether the tree contains an atom `a`.
    pub fn has_atom(&self, a: &str) -> bool {
        match &*self.0 {
            Node::Atom(v) => &**v == a,
            Node::Node(_, xs) => xs.iter().any(|x| x.has_atom(a)),
            _ => false,
        }
    }
    /// The first atom or identifier in the tree, for messages.
    pub fn head_token(&self, names: &Names) -> String {
        match &*self.0 {
            Node::Atom(a) => a.to_string(),
            Node::Ident(n, _) => names.display(*n),
            Node::Node(_, xs) => xs.iter().map(|x| x.head_token(names)).find(|s| !s.is_empty()).unwrap_or_default(),
            Node::Missing => String::new(),
        }
    }
    /// The source text, approximately, for messages.
    pub fn text(&self, names: &Names) -> String {
        let mut out = Vec::new();
        self.tokens(names, &mut out);
        out.join(" ")
    }
    fn tokens(&self, names: &Names, out: &mut Vec<String>) {
        match &*self.0 {
            Node::Atom(a) => out.push(a.to_string()),
            Node::Ident(n, _) => out.push(names.display(names.erase_macro_scopes(*n))),
            Node::Node(_, xs) => xs.iter().for_each(|x| x.tokens(names, out)),
            Node::Missing => {}
        }
    }
}

pub fn name_of_json(names: &mut Names, v: &Value) -> Name {
    crate::info::name(names, v)
}

pub fn of_json(names: &mut Names, v: &Value) -> Syntax {
    let mut s=of_json_core(names,v);
    if let Some(r)=v.get("diagnosticRange").and_then(Value::as_array) {
        let (pos,end)=(r[0].as_u64().unwrap() as u32,r[1].as_u64().unwrap() as u32);
        s.1=Info::Orig {lead:pos,pos,end,trail:end};
    }
    s
}

fn of_json_core(names: &mut Names, v: &Value) -> Syntax {
    if v.is_null() {
        return Syntax::missing();
    }
    let o = v.as_object().expect("syntax object");
    if let Some(a) = o.get("a") {
        return Syntax::atom(a.as_str().expect("atom"));
    }
    if let Some(i) = o.get("i") {
        let n = name_of_json(names, i);
        let pre = o["p"]
            .as_array()
            .expect("preresolved")
            .iter()
            .map(|p| {
                if let Some(ns) = p.get("ns") {
                    Pre::Namespace(name_of_json(names, ns))
                } else {
                    let d = name_of_json(names, &p["decl"]);
                    let fs = p["fields"].as_array().unwrap().iter().map(|f| f.as_str().unwrap().into()).collect();
                    Pre::Decl(d, fs)
                }
            })
            .collect();
        return Syntax::of_node(Node::Ident(n, IdentMeta::from_pre(pre)));
    }
    let k = name_of_json(names, &o["k"]);
    let args = o["c"].as_array().expect("children").iter().map(|c| of_json(names, c)).collect();
    Syntax::node(k, args)
}

#[cfg(test)]
mod trailing_tests {
    use super::*;

    #[test]
    fn ident_meta_preserves_node_size_and_roundtrips_raw_text() {
        assert_eq!(std::mem::size_of::<Node>(), 32);
        let mut names = Names::new();
        let n = names.of("a._@.Mod._hyg.2");
        let s = Syntax::with_info(
            Node::Ident(n, IdentMeta::new(Vec::new(), Some(Arc::from("a")))),
            Info::Synth { pos: 10, end: 11, canonical: false },
        );
        let stx = s.to_stx();
        let back = stx.to_syntax();
        assert_eq!(back.ident_name(), Some(n));
        assert_eq!(back.ident_raw(), Some("a"));
        assert!(s.struct_eq(&back));
    }

    #[test]
    fn trailing_whitespace_and_tail_position_follow_their_own_lean_queries() {
        let token = Syntax::with_info(Node::Atom("x".into()), Info::Orig { lead: 0, pos: 0, end: 1, trail: 4 });
        let tree = Syntax::node(Name::ANON, vec![token.clone(), Syntax::missing()]);
        let trimmed = tree.unset_trailing();
        assert!(matches!(trimmed.arg(0).1, Info::Orig { end: 1, trail: 1, .. }));
        let generated = Syntax::node(Name::ANON, vec![token, Syntax::atom("generated")]);
        let unchanged = generated.unset_trailing();
        assert!(Arc::ptr_eq(&generated.0, &unchanged.0));
        assert_eq!(generated.tail_end(), Some(1));
    }

    #[test]
    fn synth_info_canonical_matches_source_info_from_ref() {
        let orig = Syntax::with_info(Node::Atom("_".into()), Info::Orig { lead: 1, pos: 2, end: 5, trail: 6 });
        assert_eq!(orig.synth_info_canonical(), Info::Synth { pos: 2, end: 5, canonical: true });

        let canon = Syntax::with_info(Node::Atom("_".into()), Info::Synth { pos: 2, end: 5, canonical: true });
        assert_eq!(canon.synth_info_canonical(), Info::Synth { pos: 2, end: 5, canonical: true });

        let noncanon = Syntax::with_info(Node::Atom("_".into()), Info::Synth { pos: 2, end: 5, canonical: false });
        assert_eq!(noncanon.synth_info_canonical(), Info::Synth { pos: 2, end: 5, canonical: false });

        let mixed = Syntax::node(Name::ANON, vec![orig.clone(), noncanon.clone()]);
        assert_eq!(mixed.synth_info_canonical(), Info::Synth { pos: 2, end: 5, canonical: false });

        let unpos = Syntax::atom("_");
        assert_eq!(unpos.synth_info_canonical(), Info::None);
    }
}

#[cfg(test)]
mod tests {
    /// A command that is still being typed lacks the parts that aren't there yet, and a panic ends the file's process. The
    /// elaborator reads a part with `arg`, a name with `get_id` and puts one in with `set_arg`, as Lean's functions do, which
    /// have an answer for a part that is missing.
    #[test]
    fn the_elaborator_reads_syntax_without_assuming_its_parts() {
        fn files(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
            for entry in std::fs::read_dir(dir).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() { files(&path, out); } else if path.extension().is_some_and(|e| e == "rs") { out.push(path); }
            }
        }
        let mut sources = Vec::new();
        files(&std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/elab"), &mut sources);
        assert!(sources.len() > 100, "{}", sources.len());
        let refused = [".args()[", ".ident_name().unwrap()", ".ident_name().expect(", ".node_kind().unwrap()", ".node_kind().expect("];
        let found: Vec<String> = sources.iter().flat_map(|path| {
            let text = std::fs::read_to_string(path).unwrap();
            text.lines().enumerate().filter(|(_, line)| refused.iter().any(|r| line.contains(r)))
                .map(|(i, line)| format!("{}:{}: {}", path.display(), i + 1, line.trim())).collect::<Vec<_>>()
        }).collect();
        assert!(found.is_empty(), "{}", found.join("\n"));
    }
}
