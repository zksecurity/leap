//! Syntax that the elaborator itself makes where Lean's code has a quotation, and `String.quote`. Lean's macros aren't here:
//! their own code expands them (`Elab::lean_meta_expand_interpreted_macro`).
use super::Elab;
use crate::core::Core;
use crate::name::Name;
use crate::syntax::{Node, Pre, Syntax};

/// Lean's `String.quote`.
pub(super) fn quote_str(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            c if (c as u32) <= 31 || c == '\x7f' => out.push_str(&format!("\\x{:02x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

impl<C: Core> Elab<C> {
    pub(super) fn expand_named_error(&mut self, stx: &Syntax, decl: &str, name: Name, explicit_ref: bool) -> Syntax {
        let sc = self.fresh_macro_scope();
        let msg = stx.arg(stx.nargs().saturating_sub(1));
        let msg = self.quoted_message(msg, sc);
        let name = self.quote_name(name);
        let args = if explicit_ref { vec![stx.arg(1), name, msg] } else { vec![name, msg] };
        let f = self.quoted_global_in(sc, decl);
        self.quoted_application(f, args)
    }

    fn quoted_message(&mut self, msg: Syntax, sc: u64) -> Syntax {
        if msg.kind() == self.m.st().names.of("interpolatedStrKind") {
            let m = self.m.st().names.of("Lean.termM!_");
            let m = Syntax::node(m, vec![Syntax::atom("m!"), msg]);
            self.quoted_paren(sc, m)
        } else {
            msg
        }
    }

    /// A quotation's `(e)`.
    fn quoted_paren(&mut self, sc: u64, e: Syntax) -> Syntax {
        let lparen = self.hygienic_lparen_in(sc);
        Syntax::node(self.k.paren, vec![lparen, e, Syntax::atom(")")])
    }

    /// A quotation's `hygienicLParen` in the macro scope `sc`: its `·`s are its own, not those of the syntax it is
    /// put around.
    fn hygienic_lparen_in(&mut self, sc: u64) -> Syntax {
        let info = Syntax::node(self.k.hygiene_info, vec![Syntax::ident(self.add_scope(Name::ANON, sc))]);
        Syntax::node(self.m.st().names.of("Lean.Parser.Term.hygienicLParen"), vec![Syntax::atom("("), info])
    }

    /// A quotation's `hygienicLParen` in the current macro scope, the last one taken (an elaborator's own quotation,
    /// in `elabTermAux`'s scope).
    pub(super) fn hygienic_lparen(&mut self) -> Syntax {
        let sc = crate::elab::hygiene::next_scope() - 1;
        self.hygienic_lparen_in(sc)
    }

    /// An identifier of a quotation naming the global `full`, with the macro scope `sc`.
    fn quoted_global_in(&mut self, sc: u64, full: &str) -> Syntax {
        let full = self.m.st().names.of(full);
        let scoped = self.add_scope(full, sc);
        Syntax::of_node(Node::Ident(scoped, crate::syntax::IdentMeta::from_pre(vec![Pre::Decl(full, Vec::new())])))
    }

    fn quoted_application(&mut self, f: Syntax, args: Vec<Syntax>) -> Syntax {
        Syntax::node(self.k.app, vec![f, Syntax::node(self.k.null, args)])
    }
}
