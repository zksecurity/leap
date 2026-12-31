//! `macro_rules` (Lean's `elabMacroRules`) and the `aux_def` declarations it and `notation` make
//! (`elabAuxDef`): the definition's name as stock's declaration name generator makes it, and its value, the
//! alternatives' syntax match elaborated by the term elaborator.
use super::cmd::{attr_kind, private_name};
use super::quot::{Pat, Q};
use super::{Host, Out, R, arg, ident, is_none};
use crate::env::Kind as ConstKind;
use crate::expr::Expr;
use crate::name::{Name, Part};
use crate::parse::module::Kind;
use crate::parse::stx::Stx;
use crate::syntax::{Info, Node, Syntax};

struct RuleGroup {
    kind: Name,
    alts: Vec<Stx>,
    remaining_end: Option<u32>,
}

fn tail_end(stx: &Stx) -> Option<u32> {
    match stx {
        Stx::Missing => None,
        Stx::Atom(info, _) | Stx::Ident(info, ..) => info.end(),
        Stx::Node(info, _, args) => info.end().or_else(|| args.iter().rev().find_map(tail_end)),
    }
}

/// A positioned reference spanning the given syntax, without converting its subtrees.
fn span<'a>(parts: impl DoubleEndedIterator<Item = &'a Stx> + Clone) -> Syntax {
    let pos = parts.clone().find_map(Stx::head_info).and_then(Info::pos);
    let end = parts.rev().find_map(tail_end);
    span_ref(pos, end)
}

fn span_ref(pos: Option<u32>, end: Option<u32>) -> Syntax {
    let info = match (pos, end) {
        (Some(pos), Some(end)) => Info::Synth { pos, end, canonical: false },
        _ => Info::None,
    };
    Syntax::with_info(Node::Atom("".into()), info)
}

/// The kinds of a `macro_rules` or `elab_rules` command `cmd`'s alternatives `alts`, each with its alternatives:
/// `(kind := k)` resolved, else `expandNoKindMacroRulesAux`'s grouping, the first alternative's kind first.
fn kind_groups<H: Host>(h: &mut H, opt_kind: &Stx, alts: Vec<Stx>, cmd: &str) -> R<Vec<RuleGroup>> {
    if !is_none(h, opt_kind) {
        let id = ident(&arg(opt_kind, 3)).ok_or("unsupported syntax")?;
        return Ok(vec![RuleGroup { kind: resolve_syntax_kind(h, id)?, alts, remaining_end: None }]);
    }
    let mut groups = Vec::new();
    let mut rest = alts;
    while !rest.is_empty() {
        // Each recursive expansion uses the alternatives that remain in its reference.
        let remaining_end = rest.iter().rev().find_map(tail_end);
        let mut k = alt_kind(h, &rest[0])?;
        if h.st_ref().names.last_str(k) == Some("antiquot") {
            k = h.st_ref().names.prefix(k);
        }
        if h.st_ref().names.display(k) == "choice" {
            return Err(format!(
                "invalid {cmd} alternative, multiple interpretations for pattern (solution: specify node kind using `{cmd} (kind := ...) ...`)"
            ).into());
        }
        let (mut of_k, mut others) = (Vec::new(), Vec::new());
        for a in rest {
            let ak = alt_kind(h, &a)?;
            if check_rule_kind(h, ak, k) { of_k.push(a) } else { others.push(a) }
        }
        // `(kind := k)` resolves `k` again.
        groups.push(RuleGroup { kind: resolve_syntax_kind(h, k)?, alts: of_k, remaining_end });
        rest = others;
    }
    Ok(groups)
}

/// Each syntax kind expands to a separate command. Its handlers must be compiled
/// and registered before later groups elaborate quotations of that kind.
fn elab_rule_groups<H: Host>(
    h: &mut H, groups: Vec<RuleGroup>, out: &mut Out,
    mut elaborate: impl FnMut(&mut H, usize, usize, RuleGroup, &mut Out) -> R<()>,
) -> R<()> {
    let n = groups.len();
    let several = n > 1;
    let mut errors = Vec::new();
    for (i, group) in groups.into_iter().enumerate() {
        let r = elaborate(h, i, n, group, out);
        if several {
            if let Err(e) = r.and_then(|()| h.finish_syntax(out)) {
                errors.push(e);
            }
        } else {
            r?;
        }
    }
    out.errors.extend(errors);
    Ok(())
}

/// The scopes the commands `expandNoKindMacroRulesAux` makes take before group `i` of `n` reaches its `aux_def`:
/// the command of the group's kind, after the sequence `$(mkCmd k altsK) $(mkCmd none altsNotK)` and the command of the
/// alternatives that remain for each group but the last.
fn no_kind_group_scopes(i: usize, n: usize) -> usize {
    match (i, n) {
        (_, 1) => 1,
        (0, _) => 2,
        (i, n) if i + 1 == n => 2,
        _ => 3,
    }
}

/// Elaborate, by `elaborate`, a command that the elaborators of `n` commands made, one of another, each in a fresh macro
/// scope (`elabCommand`): its quotations are in the last one.
pub fn made_command<H: Host, T>(h: &mut H, n: usize, elaborate: impl FnOnce(&mut H) -> T) -> T {
    if n == 0 { return elaborate(h); }
    h.take_macro_scopes(n - 1);
    h.with_fresh_macro_scope(elaborate)
}

/// `elabAuxDef` on the definition `decl`: the scopes of its own `elabCommand`, the definition's and the two declaration
/// macros Lean tries on it, then `define`, the definition's elaboration (its quotations' expansion included), in its
/// quotation context.
pub fn aux_def<H: Host, T>(h: &mut H, decl: Name, define: impl FnOnce(&mut H) -> R<T>) -> R<T> {
    h.take_macro_scopes(4);
    let outer = h.enter_decl_context(decl);
    let r = define(h);
    h.leave_decl_context(outer);
    r
}

/// `elabAuxDef`'s name: `_aux_<module>___<suggestions>_<i>` in the current namespace, the first index
/// without a conflict; private when `private`.
pub fn aux_def_name<H: Host>(h: &mut H, suggestions: &[Name], private: bool) -> Name {
    let names = &h.st_ref().names;
    let mut comps: Vec<String> = vec!["_aux".into()];
    let module = h.module();
    let part = |p: Part| match p {
        Part::Str(s) => names.sym_str(s).to_string(),
        Part::Num(k) => k.to_string(),
    };
    comps.extend(names.parts(module).into_iter().map(part));
    comps.push("_".into());
    for s in suggestions {
        let s = names.erase_macro_scopes(*s);
        comps.extend(names.parts(s).into_iter().map(part));
    }
    let infix = comps.join("_");
    let ns = h.namespace();
    let mut i = 1;
    loop {
        let base = format!("{infix}_{i}");
        let n = {
            let names = &mut h.st().names;
            names.str(ns, &base)
        };
        let p = private_name(h, n);
        if h.find(n).is_none() && h.find(p).is_none() {
            return if private { p } else { n };
        }
        i += 1;
    }
}

/// `checkRuleKind`.
fn check_rule_kind<H: Host>(h: &mut H, actual: Name, expected: Name) -> bool {
    actual == expected || h.st_ref().names.last_str(actual) == Some("antiquot") && h.st_ref().names.prefix(actual) == expected
}

/// `resolveSyntaxKind`: `k` in the innermost enclosing namespace where it is a node kind.
fn resolve_syntax_kind<H: Host>(h: &mut H, k: Name) -> R<Name> {
    let mut ns = h.namespace();
    loop {
        let n = h.st().names.append(ns, k);
        if h.is_node_kind(n) {
            return Ok(n);
        }
        if ns.is_anon() {
            return Err(format!("invalid syntax node kind `{}`", h.st_ref().names.display(k)).into());
        }
        ns = h.st_ref().names.prefix(ns);
    }
}

/// The kind of an alternative's first pattern's quotation (`inferMacroRulesAltKind`).
fn alt_kind<H: Host>(h: &mut H, alt: &Stx) -> R<Name> {
    let mut pats = super::quot::alt_pats_iter(alt)?;
    let (Some(pat), None) = (pats.next(), pats.next()) else { return Err("unsupported syntax".into()) };
    let q = Q::new(&mut *h);
    if !q.is_quot(pat) {
        return Err("unsupported syntax".into());
    }
    let content = q.quot_content_pub(pat);
    Ok(quoted_kind(h, &content))
}

fn quoted_kind<H: Host>(h: &mut H, content: &Stx) -> Name {
    match content {
        Stx::Ident(..) => h.st().names.of("ident"),
        Stx::Atom(_, v) => h.st().names.str(Name::ANON, v),
        Stx::Missing => h.st().names.of("missing"),
        Stx::Node(_, k, _) => *k,
    }
}

/// Lean's `checkRuleAltKind`: the alternative `alt` with its first pattern's quotation one of kind `expected` (of an
/// ambiguous quotation, the interpretation of that kind), and the syntax that it quotes. The command `cmd` checks all
/// its alternatives before anything else.
fn check_alt<H: Host>(h: &mut H, alt: &Stx, expected: Name, cmd: &str) -> R<(Stx, Stx)> {
    let first = super::quot::alt_pats_iter(alt)?.next().ok_or("unsupported syntax")?;
    let q = Q::new(&mut *h);
    if !q.is_quot(first) {
        return Err("unsupported syntax".into());
    }
    let quoted = q.quot_content_pub(first);
    let actual = quoted_kind(h, &quoted);
    if check_rule_kind(h, actual, expected) {
        return Ok((alt.clone(), quoted));
    }
    let refused = |h: &H, what: &str, kind: Name| {
        let kind = crate::pretty::names::to_string(&h.st_ref().names, kind);
        Err(super::Error::at(alt, format!("invalid {cmd} alternative, {what} syntax node kind `{kind}`")))
    };
    if actual != h.st().names.of("choice") {
        return refused(h, "unexpected", actual);
    }
    for choice in quoted.args() {
        let actual = quoted_kind(h, choice);
        if check_rule_kind(h, actual, expected) {
            let at = alt.args()[1].args().iter().position(|g| !matches!(g, Stx::Atom(..))).expect("a pattern group");
            return Ok((with_arg(alt, &[1, at, 0, 1], choice.clone()), choice.clone()));
        }
    }
    refused(h, "expected", expected)
}

/// `stx` with `new` at the arguments `path`.
fn with_arg(stx: &Stx, path: &[usize], new: Stx) -> Stx {
    let [i, rest @ ..] = path else { return new };
    let Stx::Node(info, kind, args) = stx else { return stx.clone() };
    let args: Vec<Stx> = args.iter().enumerate().map(|(j, a)| if j == *i { with_arg(a, rest, new.clone()) } else { a.clone() }).collect();
    Stx::Node(*info, *kind, args.into())
}

/// The alternative `` | `(pat) => rhs`` of a command that Lean's quotations make.
pub fn quot_alt<H: Host>(h: &mut H, pat: Stx, rhs: Syntax) -> Syntax {
    let pat = super::notation::term_quot(h, pat).to_syntax();
    Q::new(h).match_alt(vec![pat], rhs)
}

/// `| _ => no_error_if_unused% $throw`.
fn otherwise<H: Host>(q: &mut Q<'_, H>, throw: Syntax) -> Syntax {
    let (hole, throw) = (q.hole(), q.no_error_if_unused(throw));
    q.match_alt(vec![hole], throw)
}

/// A `macro_rules` command. Without `(kind := k)`, `expandNoKindMacroRulesAux`: the alternatives of the first
/// one's kind make a `macro_rules (kind := k)` command, the others again a `macro_rules` command, each with the
/// command's doc comment and attributes.
pub fn macro_rules<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<()> {
    let kind = attr_kind(h, stx, 2)?;
    let alts: Vec<Stx> = arg(&arg(stx, 5), 0).args().to_vec();
    let opt_kind = arg(stx, 4);
    let explicit_kind = !is_none(h, &opt_kind);
    let keyword = arg(stx, 3);
    let keyword_pos = keyword.head_info().and_then(Info::pos);
    let doc = arg(stx, 0);
    let attrs = arg(stx, 1);
    if explicit_kind
        && let [alt] = alts.as_slice()
        && let [Stx::Ident(_, _, binder, _)] = super::quot::alt_pats(alt)?.as_slice()
    {
        let kind_id = arg(&opt_kind, 3);
        let raw_kind = ident(&kind_id).ok_or("unsupported syntax")?;
        let k = resolve_syntax_kind(h, raw_kind)?;
        let name = aux_def_name(h, &[raw_kind, raw_kind], matches!(kind, Kind::Local));
        let rhs = arg(alt, 3);
        let deprecated = h.is_deprecated_syntax(k);
        h.with_deprecation_context(deprecated, |h| {
            aux_def(h, name, |h| {
                let mut q = Q::new(&mut *h);
                let quoted = q.is_quot(&rhs).then(|| q.quot_content_pub(&rhs));
                let value = q.fun_pub(*binder, rhs.to_syntax());
                let elaborated = publish_macro(h, kind, k, name, &value, &attrs, out)?;
                if let (Some(quoted), Some(value)) = (quoted, elaborated) {
                    native(h, kind, k, name, value, &[(Pat::Var(*binder), quoted)], out);
                }
                Ok(())
            })
        })?;
        // `withRef (mkNullNode #[tk, rhs])`: the range leaves out the documentation and modifiers.
        let range = span([&keyword, &rhs].into_iter());
        let selection = span([&keyword, &kind_id].into_iter());
        out.ranges.push((name, range, selection));
        out.decorate(h, name, &doc, &attrs);
        return Ok(());
    }
    let groups = kind_groups(h, &opt_kind, alts, "macro_rules")?;
    let explicit_selection = explicit_kind.then(|| keyword.to_syntax());
    let mut keyword_end = tail_end(&keyword);
    elab_rule_groups(h, groups, out, |h, i, n, RuleGroup { kind: k, alts, remaining_end }, out| {
        let selection = explicit_selection.clone().unwrap_or_else(|| {
            keyword_end = remaining_end.or(keyword_end);
            span_ref(keyword_pos, keyword_end)
        });
        let name = made_command(h, if explicit_kind { 0 } else { no_kind_group_scopes(i, n) }, |h| {
            let checked = alts.iter().map(|alt| check_alt(h, alt, k, "macro_rules")).collect::<R<Vec<_>>>()?;
            let name = rules_name(h, kind, k);
            let deprecated = h.is_deprecated_syntax(k);
            h.with_deprecation_context(deprecated, |h| {
                // The alternatives with one pattern and a syntax quotation on the right, for native expansion.
                let mut pure = Some(Vec::new());
                for (alt, quoted) in &checked {
                    let (rhs, q) = (arg(alt, 3), Q::new(&mut *h));
                    pure = match pure {
                        Some(mut v) if super::quot::alt_pats(alt)?.len() == 1 && q.is_quot(&rhs) => {
                            v.push((Pat::Quot(quoted.clone()), q.quot_content_pub(&rhs)));
                            Some(v)
                        }
                        _ => None,
                    };
                }
                let elaborated = rules(h, kind, k, name, checked.iter().map(|(alt, _)| alt.to_syntax()).collect(), &attrs, out)?;
                if let (Some(alts), Some(value)) = (pure, elaborated) {
                    native(h, kind, k, name, value, &alts, out);
                }
                super::R::Ok(())
            })?;
            R::Ok(name)
        })?;
        // `withRef (mkNullNode #[tk, mkNullNode alts])`: the range leaves out the documentation and modifiers.
        let range = span(std::iter::once(&keyword).chain(&alts));
        out.ranges.push((name, range, selection));
        out.decorate(h, name, &doc, &attrs);
        Ok(())
    })
}

/// The name of `elabMacroRulesAux`'s `aux_def macroRules k`.
pub fn rules_name<H: Host>(h: &mut H, kind: Kind, k: Name) -> Name {
    let mr = h.st().names.of("macroRules");
    aux_def_name(h, &[mr, k], matches!(kind, Kind::Local))
}

/// `elabMacroRulesAux`'s definition `name`: the macro of kind `k` whose alternatives are `alts`,
/// `fun $alts:matchAlt* | _ => no_error_if_unused% throw Lean.Macro.Exception.unsupportedSyntax`. Its elaborated value,
/// `None` after an error.
pub fn rules<H: Host>(h: &mut H, kind: Kind, k: Name, name: Name, mut alts: Vec<Syntax>, attrs: &Stx, out: &mut Out) -> R<Option<Expr>> {
    let mut q = Q::new(&mut *h);
    let throw = q.throw_unsupported("Lean.Macro.Exception.unsupportedSyntax");
    alts.push(otherwise(&mut q, throw));
    let value = q.fun_alts(alts);
    aux_def(h, name, |h| publish_macro(h, kind, k, name, &value, attrs, out))
}

fn publish_macro<H: Host>(h: &mut H, kind: Kind, k: Name, name: Name, value: &Syntax, attrs: &Stx, out: &mut Out) -> R<Option<Expr>> {
    let elaborated = elab_def(h, name, "Lean.Macro", value, attrs, out)?;
    out.macros.push((k, name, kind));
    Ok(elaborated)
}

/// The definition `name : ty := value` as `meta def` adds it, after the auxiliary declarations it makes. Its elaborated
/// value, `None` after an error.
pub fn elab_def<H: Host>(h: &mut H, name: Name, ty: &str, value: &Syntax, attrs: &Stx, out: &mut Out) -> R<Option<Expr>> {
    let ty = Q::new(h).cid(ty);
    let definition = h.elab_value(value, &ty, name, attrs)?;
    let mut elaborated = None;
    for (c, exported) in definition.consts {
        if c.name == name {
            if let ConstKind::Def { value, .. } = &c.kind && !definition.has_error {
                elaborated = Some(*value);
            }
            out.add_meta_def(h, c, exported);
        } else {
            out.add_const(h, c, exported);
        }
    }
    out.refusals.extend(definition.refusals);
    out.check_limits.extend(definition.check_limits);
    out.groups.extend(definition.groups);
    Ok(elaborated)
}

/// The macro of kind `k`, elaborated to `value`, whose alternatives are `alts` (a pattern and its quotation's content),
/// for native expansion (`native_macro`) when each alternative is covered, its quotation's variables are its pattern's
/// and `value` returns the quotations as they are written.
pub fn native<H: Host>(h: &mut H, kind: Kind, k: Name, decl: Name, value: Expr, alts: &[(Pat, Stx)], out: &mut Out) {
    let built = (|| {
        let mut q = Q::new(&mut *h);
        let mut native = Vec::new();
        for (p, t) in alts {
            let p = q.native_pattern(p)?;
            let t = q.native_template(t)?;
            if !super::native_macro::closed(&p, &t) {
                return Err(super::Error::from("native macro: a quotation variable the pattern does not bind"));
            }
            native.push((p, t));
        }
        Ok(native)
    })();
    let alts = built.ok().filter(|alts| {
        super::native_macro::returns_templates(h.st(), value, &alts.iter().map(|(_, t)| t).collect::<Vec<_>>())
    });
    // For the test that says which macros these are, a line per macro: its syntax kind, and `native` or `code`.
    if let Some(file) = std::env::var_os("LEAP_TEST_NATIVE_MACROS") {
        use std::io::Write;
        let line = format!("{} {}\n", h.st().names.display(k), if alts.is_some() { "native" } else { "code" });
        std::fs::OpenOptions::new().create(true).append(true).open(file).and_then(|mut f| f.write_all(line.as_bytes())).expect("LEAP_TEST_NATIVE_MACROS names a file to append to");
    }
    if let Some(alts) = alts {
        out.native_macros.push((kind, super::native_macro::NativeMacro { kind: k, decl, alts }));
    }
}

/// An `elab_rules` command (Lean's `elabElabRules`): the alternatives grouped by kind as `macro_rules`' are, each
/// group `elabElabRulesAux`'s.
pub fn elab_rules<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<()> {
    let kind = attr_kind(h, stx, 2)?;
    let alts: Vec<Stx> = arg(&arg(stx, 7), 0).args().to_vec();
    let opt_ident = |h: &mut H, s: Stx| if is_none(h, &s) { None } else { ident(&arg(&s, 1)) };
    let cat = opt_ident(h, arg(stx, 5));
    let expty = (!is_none(h, &arg(stx, 6))).then(|| arg(&arg(stx, 6), 1));
    let groups = kind_groups(h, &arg(stx, 4), alts, "elab_rules")?;
    let explicit_kind = !is_none(h, &arg(stx, 4));
    elab_rule_groups(h, groups, out, |h, i, n, RuleGroup { kind: k, alts, .. }, out| {
        made_command(h, if explicit_kind { 0 } else { no_kind_group_scopes(i, n) }, |h| {
            let checked = alts.iter().map(|alt| Ok(check_alt(h, alt, k, "elab_rules")?.0.to_syntax())).collect::<R<Vec<_>>>()?;
            let deprecated = h.is_deprecated_syntax(k);
            h.with_deprecation_context(deprecated, |h| {
                elab_aux(h, kind, &arg(stx, 2), k, cat, expty.as_ref(), &arg(stx, 0), &arg(stx, 1), out, checked)
            })
        })
    })
}

/// `elabElabRulesAux` on the checked alternatives `alts` of kind `k`: `aux_def elabRules k : ty := value` with the
/// elaborator type and attribute of category `cat` (`term` when only `expty` is given), after the attributes
/// `attrs` given, of the attribute kind `attr_kind`. The category is compared as it is written: with macro scopes, as an
/// identifier in a quotation has them, it is none of these.
#[allow(clippy::too_many_arguments)]
pub fn elab_aux<H: Host>(h: &mut H, kind: Kind, attr_kind: &Stx, k: Name, cat: Option<Name>, expty: Option<&Stx>,
    doc: &Stx, attrs: &Stx, out: &mut Out, mut alts: Vec<Syntax>) -> R<()> {
    let cat = match (cat, expty) {
        (Some(c), _) => crate::pretty::names::to_string(&h.st_ref().names, c),
        (None, Some(_)) => "term".to_string(),
        (None, None) => return Err("invalid elab_rules command, specify category using `elab_rules : <cat> ...`".into()),
    };
    if let Some(expty) = expty && !matches!(cat.as_str(), "term" | "doElem") {
        return Err(super::Error::at(expty, format!("syntax category `{cat}` does not support expected type specification")));
    }
    let (attr, ty) = match cat.as_str() {
        "term" => ("term_elab", "Lean.Elab.Term.TermElab"),
        "command" => ("command_elab", "Lean.Elab.Command.CommandElab"),
        "tactic" | "conv" => ("tactic", "Lean.Elab.Tactic.Tactic"),
        "doElem" => return Err("elab_rules : doElem: not ported yet".into()),
        c => return Err(format!("unsupported syntax category `{c}`").into()),
    };
    let mut q = Q::new(&mut *h);
    let throw = q.capp("Lean.Elab.throwUnsupportedSyntax", vec![]);
    alts.push(otherwise(&mut q, throw));
    let value = if cat == "term" {
        let stx = Syntax::ident(q.h.quoted_name("stx"));
        let body = q.match_alts(vec![stx.clone()], alts);
        match expty.and_then(ident) {
            // `fun stx expectedType? => Lean.Elab.Term.withExpectedType expectedType? fun $expId => match stx with …`
            Some(id) => {
                let expected = Syntax::ident(q.h.quoted_name("expectedType?"));
                let of_type = q.fun_pub(id, body);
                let body = q.capp("Lean.Elab.Term.withExpectedType", vec![expected.clone(), of_type]);
                q.fun_binders(vec![stx, expected], body)
            }
            None => {
                let hole = q.hole();
                q.fun_binders(vec![stx, hole], body)
            }
        }
    } else {
        q.fun_alts(alts)
    };
    let er = h.st().names.of("elabRules");
    let name = aux_def_name(h, &[er, k], matches!(kind, Kind::Local));
    aux_def(h, name, |h| elab_def(h, name, ty, &value, attrs, out))?;
    let attrs = with_attribute(h, attrs, attr_kind, attr, k);
    out.decorate(h, name, doc, &attrs);
    Ok(())
}

/// The optional attributes `attrs` with the instance `attr_kind attr k` last.
fn with_attribute<H: Host>(h: &mut H, attrs: &Stx, attr_kind: &Stx, attr: &str, k: Name) -> Stx {
    let node = |h: &mut H, kind: &str, args: Vec<Stx>| {
        let n = h.st().names.of(kind);
        Stx::node(n, args)
    };
    let id = |n: Name| Stx::Ident(crate::parse::stx::Info::None, crate::parse::stx::IdentRaw::EMPTY, n, Vec::new());
    let a = h.st().names.of(attr);
    let k_arg = node(h, "null", vec![id(k)]);
    let simple = node(h, "Lean.Parser.Attr.simple", vec![id(a), k_arg]);
    let inst = node(h, "Lean.Parser.Term.attrInstance", vec![attr_kind.clone(), simple]);
    let atom = |s: &str| Stx::Atom(crate::parse::stx::Info::None, s.into());
    let (open, mut insts, close) = if is_none(h, attrs) {
        (atom("@["), Vec::new(), atom("]"))
    } else {
        let a = arg(attrs, 0);
        (arg(&a, 0), arg(&a, 1).args().to_vec(), arg(&a, 2))
    };
    if !insts.is_empty() {
        insts.push(atom(","));
    }
    insts.push(inst);
    let insts = node(h, "null", insts);
    let a = node(h, "Lean.Parser.Term.attributes", vec![open, insts, close]);
    node(h, "null", vec![a])
}
