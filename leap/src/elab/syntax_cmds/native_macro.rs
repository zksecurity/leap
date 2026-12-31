//! A module's own macros whose every alternative's right side is a syntax quotation (`notation`, the mixfix
//! commands, `macro`, `macro_rules`). Lean runs the macro the command declares; the module's code is not compiled,
//! so the expansion is the one that macro computes, done natively: the alternatives' patterns tested as Lean's
//! `match_syntax` tests them (`getHeadInfo`), and the quotation built with its antiquotations substituted, each
//! identifier with the expansion's macro scope in the quotation context (`addMacroScope`) and the names the
//! quotation preresolved it to where the macro was declared. A macro whose elaborated definition returns
//! anything else is left to its code.
use crate::env::Store;
use crate::expr::{E, Expr};
use crate::name::{Name, Names};
use crate::syntax::{Info, Node, Pre, Syntax};
use std::sync::Arc;

/// A pattern of a macro alternative, as Lean's compiled match tests it.
#[derive(Clone, Debug)]
pub enum Pat {
    /// An atom, `_`, or an antiquotation of a syntax category: no test; binds the variable if any.
    Any(Option<Name>),
    /// An antiquotation of node kinds: one of them; binds the variable if any.
    Kinds(Vec<Name>, Option<Name>),
    /// A node of a kind (`isOfKind`), its arguments' patterns tested on `getArg`.
    Node(Name, Vec<Pat>),
    /// A `null` node of exactly as many arguments (`matchesNull`).
    Null(Vec<Pat>),
    /// An identifier, up to macro scopes (`matchesIdent`).
    Ident(Name),
    /// A literal of a kind with its text (`matchesLit`).
    Lit(Name, Arc<str>),
}

/// A quotation's syntax, its antiquotations variables.
#[derive(Clone, Debug)]
pub enum Tmpl {
    Atom(Arc<str>),
    /// An identifier, the names the quotation preresolved it to, and whether the quotation was hygienic (the
    /// `hygiene` option): its identifiers take the expansion's macro scope.
    Ident(Name, Vec<Pre>, bool),
    Node(Name, Vec<Tmpl>),
    /// An antiquotation of a variable, whose syntax takes its place as it is ([`returns_templates`]).
    Var(Name),
}

/// A macro the module declared, of syntax kind `kind`: its alternatives, tried in order.
#[derive(Clone, Debug)]
pub struct NativeMacro {
    pub decl: Name,
    pub kind: Name,
    pub alts: Vec<(Pat, Tmpl)>,
}

/// Whether `s` matches `p`, the variables it binds pushed to `binds`.
pub fn matches(names: &mut Names, p: &Pat, s: &Syntax, binds: &mut Vec<(Name, Syntax)>) -> bool {
    match p {
        Pat::Any(x) => {
            if let Some(x) = x {
                binds.push((*x, s.clone()));
            }
            true
        }
        Pat::Kinds(ks, x) => {
            let k = s.kind_in(names);
            if !ks.contains(&k) {
                return false;
            }
            if let Some(x) = x {
                binds.push((*x, s.clone()));
            }
            true
        }
        Pat::Node(k, ps) => *k == s.kind() && ps.iter().enumerate().all(|(i, p)| matches(names, p, &s.arg(i), binds)),
        Pat::Null(ps) => {
            let null = names.of("null");
            s.kind() == null && s.nargs() == ps.len() && ps.iter().zip(s.args()).all(|(p, a)| matches(names, p, a, binds))
        }
        Pat::Ident(id) => s.ident_name().is_some_and(|n| names.erase_macro_scopes(n) == names.erase_macro_scopes(*id)),
        Pat::Lit(k, v) => {
            *k == s.kind() && s.nargs() == 1 && matches!(&*s.arg(0).0, Node::Atom(a) if a == v)
        }
    }
}

/// Quoted syntax uses the macro invocation's source information and scope. Antiquoted syntax keeps its own info.
pub fn instantiate(t: &Tmpl, binds: &[(Name, Syntax)], info: Info, scoped: &mut dyn FnMut(Name) -> Name) -> Syntax {
    let node = match t {
        Tmpl::Atom(v) => Node::Atom(v.clone()),
        Tmpl::Ident(n, pre, hygienic) => Node::Ident(if *hygienic { scoped(*n) } else { *n }, crate::syntax::IdentMeta::from_pre(pre.clone())),
        Tmpl::Node(k, args) => Node::Node(*k, args.iter().map(|a| instantiate(a, binds, info, scoped)).collect()),
        Tmpl::Var(x) => return binds.iter().rev().find(|(y, _)| y == x).map(|(_, s)| s.clone()).expect("a pattern variable"),
    };
    Syntax::with_info(node, info)
}

/// Whether the macro elaborated to `value` returns what `templates` build. The elaborated quotation can hold more than its
/// syntax shows: where a variable's kind is not the one its place asks for, the elaborator puts the coercion found between
/// the two around it, which can build any syntax (`Coe Ident (TSyntax `rcasesPat)`). So everything the macro can return is
/// followed in `value`, and has to be a quotation of the shape of a template, with a variable's own syntax in the place of
/// each variable, and one for each template: a coercion only adds nodes, so none can make one template's quotation look
/// like another's while all of them are there. A term of another form is not judged: the macro's code runs then.
///
/// The operations (`bind`, `pure`, `map`, `throw`, the scope and reference a quotation asks for) are known by their names, and
/// taken to be those of `MacroM`: a project's own instance of one of these classes for `MacroM` is not looked for.
pub fn returns_templates(st: &mut Store, value: Expr, templates: &[&Tmpl]) -> bool {
    // Such a quotation can't be told from a returned variable of the macro's code.
    if templates.iter().any(|t| matches!(t, Tmpl::Var(_))) { return false; }
    let known = Known::new(st);
    let mut returned = vec![false; templates.len()];
    Returns { st, known, templates, returned: &mut returned }.all(value) && returned.iter().all(|&r| r)
}

/// The constants a macro of quotations consists of.
struct Known {
    raw: Name, mk: Name, atom: Name, ident: Name, node: Name,
    /// `Syntax.node1` to `Syntax.node8`.
    nodes: [Name; 8],
    /// `#[]` to `#[_, …, _]` with eight elements.
    arrays: [Name; 9],
    list_to_array: Name, cons: Name, nil: Name,
    ite: Name, bind: Name, map: Name, pure: Name, throw: Name,
    /// The actions a quotation begins with.
    context: [Name; 3],
}

impl Known {
    fn new(st: &mut Store) -> Self {
        let mut n = |s: &str| st.names.of(s);
        Known {
            raw: n("Lean.TSyntax.raw"), mk: n("Lean.TSyntax.mk"), atom: n("Lean.Syntax.atom"), ident: n("Lean.Syntax.ident"), node: n("Lean.Syntax.node"),
            nodes: std::array::from_fn(|i| n(&format!("Lean.Syntax.node{}", i + 1))), arrays: std::array::from_fn(|i| n(&format!("Array.mkArray{i}"))),
            list_to_array: n("List.toArray"), cons: n("List.cons"), nil: n("List.nil"),
            ite: n("ite"), bind: n("Bind.bind"), map: n("Functor.map"), pure: n("Pure.pure"), throw: n("MonadExcept.throw"),
            context: [n("Lean.MonadRef.mkInfoFromRefPos"), n("Lean.MonadQuotation.getCurrMacroScope"), n("Lean.MonadQuotation.getContext")],
        }
    }
}

struct Returns<'a> { st: &'a Store, known: Known, templates: &'a [&'a Tmpl], returned: &'a mut [bool] }

impl Returns<'_> {
    fn head(&self, mut e: Expr) -> (E, Vec<Expr>) {
        while let E::MData(_, x) = self.st.get(e) { e = x; }
        let (f, args) = self.st.app_args(e);
        (self.st.get(f), args.to_vec())
    }

    /// Whether all that the macro code `e` returns is understood, and a template's.
    fn all(&mut self, e: Expr) -> bool {
        match self.head(e) {
            (E::Lam(_, _, _, b), args) if args.is_empty() => self.all(b),
            // A local function is what several alternatives share. The other values are the parts of the macro's argument.
            (E::Let(_, _, v, b, _), args) if args.is_empty() => (!matches!(self.head(v).0, E::Lam(..)) || self.all(v)) && self.all(b),
            // A call of such a function.
            (E::BVar(_), args) => !args.is_empty(),
            (E::Const(c, _), args) => {
                let k = &self.known;
                match args[..] {
                    [_, _, _, t, e] if c == k.ite => self.all(t) && self.all(e),
                    [_, _, _, _, x, f] if c == k.bind => (matches!(self.head(x).0, E::Const(a, _) if self.known.context.contains(&a)) || self.all(x)) && self.all(f),
                    [_, _, _, _, f, x] if c == k.map => matches!(self.head(f), (E::Const(g, _), ks) if g == self.known.raw && ks.len() == 1) && self.all(x),
                    [_, _, _, a] if c == k.pure => self.template(a),
                    _ => c == k.throw,
                }
            }
            _ => false,
        }
    }

    /// Whether the returned syntax `e` is what another action returned, or a template's that no other one is.
    fn template(&mut self, e: Expr) -> bool {
        let mut tree = e;
        while let (E::Const(c, _), args) = self.head(tree)
            && (c == self.known.raw || c == self.known.mk)
            && let [_, x] = args[..]
        {
            tree = x;
        }
        if matches!(self.st.get(tree), E::BVar(_)) { return true; }
        let found = self.templates.iter().enumerate().position(|(i, t)| !self.returned[i] && self.is(tree, t));
        if let Some(i) = found { self.returned[i] = true; }
        found.is_some()
    }

    /// Whether the syntax `e` is `t`, its variables bound ones.
    fn is(&self, e: Expr, t: &Tmpl) -> bool {
        let (f, args) = self.head(e);
        let k = &self.known;
        match (t, f) {
            (Tmpl::Var(_), E::BVar(_)) => args.is_empty(),
            (Tmpl::Var(_), E::Const(c, _)) => (c == k.raw || c == k.mk) && matches!(args[..], [_, x] if self.is(x, t)),
            (Tmpl::Atom(_), E::Const(c, _)) => c == k.atom,
            (Tmpl::Ident(..), E::Const(c, _)) => c == k.ident,
            (Tmpl::Node(_, ts), E::Const(c, _)) => {
                let parts = if k.nodes.contains(&c) { args.get(2..).map(<[_]>::to_vec) } else if c == k.node { args.get(2).and_then(|&a| self.elements(a)) } else { None };
                parts.is_some_and(|parts| parts.len() == ts.len() && parts.iter().zip(ts).all(|(&p, t)| self.is(p, t)))
            }
            _ => false,
        }
    }

    /// The elements of an array literal.
    fn elements(&self, e: Expr) -> Option<Vec<Expr>> {
        let (E::Const(c, _), args) = self.head(e) else { return None };
        if self.known.arrays.contains(&c) { return args.get(1..).map(<[_]>::to_vec); }
        let [_, mut list] = args[..] else { return None };
        if c != self.known.list_to_array { return None; }
        let mut out = Vec::new();
        loop {
            let (E::Const(c, _), args) = self.head(list) else { return None };
            match args[..] {
                [_, x, rest] if c == self.known.cons => { out.push(x); list = rest; }
                _ => return (c == self.known.nil).then_some(out),
            }
        }
    }
}

/// Whether every variable of `t` is one `p` binds.
pub fn closed(p: &Pat, t: &Tmpl) -> bool {
    fn bound(p: &Pat, out: &mut Vec<Name>) {
        match p {
            Pat::Any(x) | Pat::Kinds(_, x) => out.extend(x.iter().copied()),
            Pat::Node(_, ps) | Pat::Null(ps) => ps.iter().for_each(|p| bound(p, out)),
            Pat::Ident(_) | Pat::Lit(..) => {}
        }
    }
    fn uses(t: &Tmpl, vs: &[Name]) -> bool {
        match t {
            Tmpl::Var(x) => vs.contains(x),
            Tmpl::Node(_, ts) => ts.iter().all(|t| uses(t, vs)),
            Tmpl::Atom(_) | Tmpl::Ident(..) => true,
        }
    }
    let mut vs = Vec::new();
    bound(p, &mut vs);
    uses(t, &vs)
}
