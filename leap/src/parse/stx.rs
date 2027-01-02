//! The syntax trees the parser produces, with source information as stock's `Syntax` carries it (positions are
//! byte offsets into the file).
use crate::name::Name;
use std::rc::Rc;

/// Lean's `SourceInfo`: `Orig` spans `pos..end` with leading whitespace from `lead` and trailing whitespace to
/// `trail`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum Info {
    None,
    Orig { lead: u32, pos: u32, trail: u32, end: u32 },
    Synth { pos: u32, end: u32, canonical: bool },
}

impl Info {
    pub fn pos(self) -> Option<u32> {
        match self {
            Info::None => None,
            Info::Orig { pos, .. } | Info::Synth { pos, .. } => Some(pos),
        }
    }
    /// Lean's `SourceInfo.getTailPos?`.
    pub fn end(self) -> Option<u32> {
        match self {
            Info::None => None,
            Info::Orig { end, .. } | Info::Synth { end, .. } => Some(end),
        }
    }
}

/// The raw source text of a parsed or synthetic identifier (`Lean.Syntax.ident`'s `rawVal`):
/// a byte span into the module's source text, or owned text when it does not come from the module's source.
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum IdentRaw {
    Span(u32, u32),
    Text(std::sync::Arc<str>),
}

/// Where an identifier's `rawVal` is.
pub enum IdentText<'a> {
    Source(u32, u32),
    Text(&'a std::sync::Arc<str>),
    /// It is the name's text (`crate::syntax::default_ident_raw`), as Lean's `mkIdent` and quotations give it.
    Name,
}

impl IdentRaw {
    /// Of an identifier that no source text has and none was given for.
    pub const NAME: Self = Self::Span(0, 0);

    /// The text of an identifier with the source information `info`. One that the parser inserts has an empty range of the source.
    pub fn text(&self, info: Info) -> IdentText<'_> {
        match self {
            Self::Text(t) => IdentText::Text(t),
            &Self::Span(a, b) if a < b || matches!(info, Info::Orig { .. }) => IdentText::Source(a, b),
            Self::Span(..) => IdentText::Name,
        }
    }

    pub fn slice<'a>(&'a self, src: &'a str) -> &'a str {
        match self {
            Self::Text(t) => t,
            Self::Span(a, b) => &src[*a as usize..*b as usize],
        }
    }
}

#[derive(Clone, Debug)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum Stx {
    Missing,
    Atom(Info, std::sync::Arc<str>),
    /// An identifier: its raw source text or span `raw`, its value, and its preresolved names (Lean's
    /// `Syntax.Preresolved`: namespaces, and declarations with fields; only macro expansions and quotations make any).
    Ident(Info, IdentRaw, Name, Vec<crate::syntax::Pre>),
    Node(Info, Name, Rc<[Stx]>),
}

impl Stx {
    pub fn node(kind: Name, args: Vec<Stx>) -> Stx {
        Stx::Node(Info::None, kind, args.into())
    }
    /// The elaborator's tree (`crate::syntax::Syntax`), with this one's source information.
    pub fn to_syntax(&self) -> crate::syntax::Syntax {
        use crate::syntax::{IdentMeta, Node, Syntax};
        match self {
            Stx::Missing => Syntax::missing(),
            Stx::Atom(i, v) => Syntax::with_info(Node::Atom(v.clone()), *i),
            Stx::Ident(i, raw, n, pre) => {
                let raw_text = match raw {
                    IdentRaw::Text(t) => Some(t.clone()),
                    IdentRaw::Span(..) => None,
                };
                Syntax::with_info(Node::Ident(*n, IdentMeta::new(pre.clone(), raw_text)), *i)
            }
            Stx::Node(i, k, a) => Syntax::with_info(Node::Node(*k, a.iter().map(Stx::to_syntax).collect()), *i),
        }
    }
    /// Structural equality up to source information: compares identifiers by value and preresolved
    /// names, ignoring `rawVal` spelling (stock `Syntax.structEq` compares `rawVal` by content).
    pub fn struct_eq(&self, o: &Stx) -> bool {
        match (self, o) {
            (Stx::Missing, Stx::Missing) => true,
            (Stx::Atom(_, a), Stx::Atom(_, b)) => a == b,
            (Stx::Ident(_, _, a, p), Stx::Ident(_, _, b, q)) => a == b && p == q,
            (Stx::Node(_, k, a), Stx::Node(_, l, b)) => k == l && a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.struct_eq(y)),
            _ => false,
        }
    }
    /// A hash of the tree with its source information.
    pub fn fingerprint(&self) -> u64 {
        fn add(stx: &Stx, h: &mut rustc_hash::FxHasher) {
            use std::hash::Hash;
            std::mem::discriminant(stx).hash(h);
            match stx {
                Stx::Missing => {}
                Stx::Atom(i, v) => (i, v).hash(h),
                Stx::Ident(i, raw, n, pre) => {
                    (i, n, pre).hash(h);
                    match raw {
                        IdentRaw::Span(a, b) => (a, b).hash(h),
                        IdentRaw::Text(t) => t.hash(h),
                    }
                }
                Stx::Node(i, k, args) => {
                    (i, k, args.len()).hash(h);
                    args.iter().for_each(|a| add(a, h));
                }
            }
        }
        let mut h = Default::default();
        add(self, &mut h);
        std::hash::Hasher::finish(&h)
    }
    pub fn args(&self) -> &[Stx] {
        match self {
            Stx::Node(_, _, a) => a,
            _ => &[],
        }
    }
    /// The node kind, for nodes.
    pub fn node_kind(&self) -> Option<Name> {
        match self {
            Stx::Node(_, k, _) => Some(*k),
            _ => None,
        }
    }
    /// Lean's `isNone`: missing, or an empty null node.
    pub fn is_none(&self, null: Name) -> bool {
        match self {
            Stx::Missing => true,
            Stx::Node(_, k, a) => *k == null && a.is_empty(),
            _ => false,
        }
    }
    /// The tree with `info` as the information of each atom, identifier and node that has none, as a quotation's
    /// syntax has `SourceInfo.fromRef` of its reference.
    pub fn with_ref_info(&self, info: Info) -> Stx {
        let own = |i: &Info| if matches!(i, Info::None) { info } else { *i };
        match self {
            Stx::Missing => Stx::Missing,
            Stx::Atom(i, v) => Stx::Atom(own(i), v.clone()),
            Stx::Ident(i, raw, n, pre) => Stx::Ident(own(i), raw.clone(), *n, pre.clone()),
            Stx::Node(i, k, args) => Stx::Node(own(i), *k, args.iter().map(|a| a.with_ref_info(info)).collect()),
        }
    }
    /// Lean's `hasMissing`.
    pub fn has_missing(&self) -> bool {
        match self {
            Stx::Missing => true,
            Stx::Node(_, _, a) => a.iter().any(Stx::has_missing),
            _ => false,
        }
    }
    /// Lean's `getTailInfo?`.
    pub fn tail_info(&self) -> Option<Info> {
        match self {
            Stx::Atom(i, _) | Stx::Ident(i, ..) => Some(*i),
            Stx::Node(Info::None, _, a) => a.iter().rev().find_map(Stx::tail_info),
            Stx::Node(i, ..) => Some(*i),
            Stx::Missing => None,
        }
    }
    /// Lean's `getHeadInfo?`.
    pub fn head_info(&self) -> Option<Info> {
        match self {
            Stx::Atom(i, _) | Stx::Ident(i, ..) => Some(*i),
            Stx::Node(Info::None, _, a) => a.iter().find_map(Stx::head_info),
            Stx::Node(i, ..) => Some(*i),
            Stx::Missing => None,
        }
    }
    /// Lean's `setTailInfo`: the last atom or identifier gets `info`.
    pub fn set_tail_info(&self, info: Info) -> Stx {
        self.set_tail_aux(info).unwrap_or_else(|| self.clone())
    }
    /// Lean's `setHeadInfo`: the first atom or identifier gets `info`.
    pub fn set_head_info(&self, info: Info) -> Stx {
        self.set_head_aux(info).unwrap_or_else(|| self.clone())
    }
    fn set_head_aux(&self, info: Info) -> Option<Stx> {
        match self {
            Stx::Atom(_, v) => Some(Stx::Atom(info, v.clone())),
            Stx::Ident(_, r, v, pre) => Some(Stx::Ident(info, r.clone(), *v, pre.clone())),
            Stx::Node(i, k, a) => {
                for j in 0..a.len() {
                    if let Some(x) = a[j].set_head_aux(info) {
                        let mut v = a.to_vec();
                        v[j] = x;
                        return Some(Stx::Node(*i, *k, v.into()));
                    }
                }
                None
            }
            Stx::Missing => None,
        }
    }
    fn set_tail_aux(&self, info: Info) -> Option<Stx> {
        match self {
            Stx::Atom(_, v) => Some(Stx::Atom(info, v.clone())),
            Stx::Ident(_, r, v, pre) => Some(Stx::Ident(info, r.clone(), *v, pre.clone())),
            Stx::Node(i, k, a) => {
                for j in (0..a.len()).rev() {
                    if let Some(x) = a[j].set_tail_aux(info) {
                        let mut v = a.to_vec();
                        v[j] = x;
                        return Some(Stx::Node(*i, *k, v.into()));
                    }
                }
                None
            }
            Stx::Missing => None,
        }
    }
}
