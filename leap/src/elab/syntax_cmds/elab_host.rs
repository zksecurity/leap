//! The syntax commands and quotations inside `elab_command`: the [`Host`] over the elaborator and the parser
//! state the driver gives it, and a command's [`Out`] turned into the command's effects.
use std::sync::Arc;
use super::{Host, Out, R};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::command::ParserEffect;
use crate::env::Const;
use crate::name::Name;
use crate::parse::engine::Scope;
use crate::parse::module::Kind;
use crate::parse::parsers::AliasInfo;
use crate::parse::stx::Stx;
use crate::syntax::Syntax;
use rustc_hash::FxHashMap;

/// The declaration ranges of the definitions a syntax command makes, as Lean's elaboration of the `def`s its
/// expansion makes gives them (the syntax's reference positions): the parser definitions', the category
/// declaration's (with its name), and the other definitions', each a range and a selection, or none.
#[derive(Clone, Default)]
pub struct SyntaxRanges {
    pub parser: Option<(Syntax, Syntax)>,
    pub category: Option<(Name, Syntax, Syntax)>,
    pub other: Option<(Syntax, Syntax)>,
}

/// What the elaborator sees of the parser while it elaborates a command: the parser state the command was
/// parsed in, the parser aliases, and the file's text. The driver sets it before each command.
#[derive(Clone)]
pub struct ParserView {
    pub scope: Arc<Scope>,
    pub aliases: Arc<FxHashMap<Name, AliasInfo>>,
    pub src: std::sync::Arc<str>,
}

struct ElabHost<'a, C: Core> {
    e: &'a mut Elab<C>,
    view: ParserView,
}

/// `base._@.module._hyg.k`, Lean's macro-scoped name.
fn hygienic(names: &mut crate::name::Names, base: &str, module: Name, k: u64) -> Name {
    let b = names.str(Name::ANON, base);
    let at = names.str(b, "_@");
    let m = names.append(at, module);
    let hyg = names.str(m, "_hyg");
    names.num(hyg, k)
}

impl<C: Core> Host for ElabHost<'_, C> {
    fn log_error(&mut self, reference: &Syntax, message: String) -> R<()> {
        self.e.log_at(reference, crate::elab::log::Severity::Error, message.into()).map_err(|e| format!("{e:?}").into())
    }
    fn st(&mut self) -> &mut crate::env::Store {
        self.e.m.st()
    }
    fn st_ref(&self) -> &crate::env::Store {
        self.e.m.st_ref()
    }
    fn find(&self, n: Name) -> Option<&Const> {
        self.e.m.find(n)
    }
    fn finish_syntax(&mut self, out: &mut Out) -> R<()> {
        for (entry, _) in &out.parser {
            if let crate::parse::state::Entry::Kind(k) = entry {
                Arc::make_mut(&mut self.view.scope).kinds.insert(*k);
            }
        }
        self.e.apply_out(std::mem::take(out)).and_then(|()| self.e.finish_command()).map_err(super::Error::from)
    }
    fn namespace(&self) -> Name {
        self.e.command.scope.ns
    }
    fn module(&self) -> Name {
        self.e.main_module()
    }
    fn parser_scope(&self) -> &Scope {
        &self.view.scope
    }
    fn resolve_global(&mut self, id: Name) -> Vec<(Name, Vec<String>)> {
        let r = self.e.resolve_global(id);
        r.into_iter().map(|(n, fs)| (n, fs.iter().map(|f| self.e.m.st_ref().names.display(*f)).collect())).collect()
    }
    fn resolve_namespace(&mut self, id: Name) -> Vec<Name> {
        self.e.resolve_namespace(id).unwrap_or_default()
    }
    fn section_var_uid(&self, id: Name) -> Option<Name> {
        self.e.command.scope.vars.iter().rev().find(|v| v.name == id).map(|v| v.uid)
    }
    fn source(&self) -> &str {
        &self.view.src
    }
    fn fresh_name(&mut self, base: &str) -> Name {
        self.e.macro_scoped(base)
    }
    fn quoted_name(&mut self, base: &str) -> Name {
        let b = self.e.m.st().names.of(base);
        self.e.add_scope(b, self.e.command_scope)
    }
    fn with_fresh_macro_scope<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let scope = self.e.fresh_macro_scope();
        let outer = std::mem::replace(&mut self.e.command_scope, scope);
        let result = f(self);
        self.e.command_scope = outer;
        result
    }
    fn take_macro_scopes(&mut self, n: usize) {
        self.e.take_macro_scopes(n);
    }
    fn take_section_variable_scopes(&mut self) {
        self.e.take_section_variable_scopes();
    }
    type DeclContext = (crate::elab::hygiene::DeclQuotOuter, bool, Name);
    fn enter_decl_context(&mut self, decl: Name) -> Self::DeclContext {
        let names = &mut self.e.m.st().names;
        let last = names.last_str(decl).expect("an auxiliary definition's name").to_string();
        let id = names.str(Name::ANON, &last);
        let hint = crate::elab::hygiene::names_hash(names, &[id]);
        let quot = self.e.enter_decl_quot_context(hint);
        let info = self.e.enter_parent_decl_info_context();
        (quot, info, decl)
    }
    fn take_decl_context(&mut self, name: Name) {
        let id = match self.e.decl_namespace(name) {
            Some(ns) => {
                let (base, scopes) = self.e.split_macro_scopes(name);
                let short = self.e.m.st().names.strip_prefix(ns, base).expect("the name's namespace");
                self.e.review(short, scopes)
            }
            None => name,
        };
        let hint = crate::elab::hygiene::names_hash(&self.e.m.st_ref().names, &[id]);
        let outer = self.e.enter_decl_quot_context(hint);
        self.e.leave_decl_quot_context(outer);
    }
    fn leave_decl_context(&mut self, (outer, info, decl): Self::DeclContext) {
        let _ = self.e.leave_parent_decl_info_context(info, decl);
        self.e.leave_decl_quot_context(outer);
    }
    fn hygiene(&self) -> bool {
        self.e.m.opts().hygiene
    }
    fn is_node_kind(&self, n: Name) -> bool {
        self.view.scope.kinds.contains(&n)
    }
    fn elab_value(&mut self, v: &crate::syntax::Syntax, ty: &crate::syntax::Syntax, decl: Name, attrs: &Stx) -> R<super::Definition> {
        self.e.syntax_value(v, ty, decl, attrs)
    }
    fn decl_export(&mut self, c: &Const, attrs: &Stx) -> crate::modules::Exported {
        self.e.syntax_export(c, attrs)
    }
    fn regular_hints(&self, value: crate::expr::Expr) -> crate::env::Hints {
        self.e.regular_hints(value)
    }
    fn expand_macro(&mut self, stx: &Stx) -> Option<R<Stx>> {
        self.e.lean_meta_expand_macro(&stx.to_syntax()).map(|r| r.map(|x| x.to_stx()).map_err(super::Error::from))
    }
    fn expand_macro_reporting_deprecated(&mut self, stx: &Stx) -> Option<R<Stx>> {
        self.e.expand_macro_reporting_deprecated(&stx.to_syntax()).map(|r| r.map(|x| x.to_stx()).map_err(super::Error::from))
    }
    fn with_macro_stack_entry<T>(&mut self, stx: &Stx, new: &Stx, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.e.term_reader.expansions.push_back((stx.to_syntax(), new.to_syntax()));
        let r = f(self);
        self.e.term_reader.expansions.pop_back();
        r
    }
    fn expand_cdot(&mut self, reference: &Stx, e: &Stx, info: Option<Name>) -> R<Option<Stx>> {
        Ok(self.e.expand_cdot(&reference.to_syntax(), &e.to_syntax(), info)?.map(|s| s.to_stx()))
    }
    fn with_section_variables_in_quotations<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let opts = *self.e.m.opts();
        self.e.command.scope.options.push(("quotPrecheck.allowSectionVars".into(), "true".into()));
        let r = f(self);
        self.e.command.scope.options.pop();
        *self.e.m.opts_mut() = opts;
        r
    }
    fn set_exporting(&mut self, exporting: bool) -> bool {
        let old = self.e.exporting();
        self.e.set_exporting(exporting);
        old
    }
    fn scope_public(&self) -> bool {
        self.e.command.scope.public
    }
    fn record_extra_mod_use_from_decl(&mut self, decl: Name, is_meta: bool) -> R<()> {
        self.e.record_extra_mod_use_from_decl(decl, is_meta).map_err(super::Error::from)
    }
    fn alias(&self, n: Name) -> Option<AliasInfo> {
        self.view.aliases.get(&n).copied()
    }
    fn check_deprecated_const(&mut self, stx: &Stx, c: Name) -> R<()> {
        let e = self.e.m.st().cnst(c, &[]);
        self.e.check_term_deprecation(&stx.to_syntax(), e, None, crate::elab::lean_meta::DeprecationHint::Ident).map_err(super::Error::from)
    }
    fn with_deprecation_context<T>(&mut self, deprecated: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        let prev = self.e.check_deprecated;
        if deprecated {
            self.e.check_deprecated = crate::elab::DeprecationCheck::None;
        }
        let r = f(self);
        self.e.check_deprecated = prev;
        r
    }
    fn is_deprecated_syntax(&mut self, kind: Name) -> bool {
        self.e.syntax_is_deprecated(kind).unwrap_or(false)
    }
    fn add_const_term_info(&mut self, stx: &Stx, decl: Name, parent: Option<Name>) {
        if !self.e.info.enabled || matches!(stx, Stx::Missing) || self.e.m.find(decl).is_none() {
            return;
        }
        let e = self.e.m.st().cnst(decl, &[]);
        let syn = stx.to_syntax();
        let _ = self.e.with_save_info_context(|me| {
            let emit = |me: &mut Elab<C>| {
                me.add_term_info(&syn, e, None, None, crate::elab::info_tree::Elaborator::Anonymous, false);
                Ok(())
            };
            match parent {
                Some(p) => me.with_save_parent_decl_info_context(p, emit),
                None => emit(me),
            }
        });
    }
}

impl<C: Core> Elab<C> {
    /// `runTermElabM`'s elaboration of the section variables, the elaboration's state left as it was: only the scopes
    /// it takes stay taken.
    fn take_section_variable_scopes(&mut self) {
        if self.command.scope.vars.is_empty() {
            return;
        }
        let saved = self.save_elab();
        let lctx = self.m.lctx();
        let errors = std::mem::take(&mut self.errors);
        let univs = std::mem::replace(&mut self.level_names, self.command.scope.univs.clone());
        let vars = self.command.scope.vars.clone();
        let messages = self.messages.clone();
        let _ = self.elab_section_vars(&vars, vars.len(), None);
        self.messages = messages;
        self.restore_elab(&saved);
        self.m.set_lctx(lctx);
        self.errors = errors;
        self.level_names = univs;
    }

    /// The definition `decl : ty := value` as `meta def` elaborates it: the auxiliary declarations the elaboration
    /// makes (matchers), then the definition, metavariables instantiated, with the regular hints Lean gives it.
    /// The elaboration's terms are discarded by the next elaboration unless persisted; auxiliary metadata stays as the command commits it.
    pub(super) fn syntax_value(&mut self, value: &crate::syntax::Syntax, ty: &crate::syntax::Syntax, decl: Name, attrs: &Stx) -> R<super::Definition> {
        // Each definition is a command of its own: it has reports that an error of the same command suppresses.
        self.with_fresh_aux_name_base(decl, |me| me.with_core_messages(|me| Ok(me.syntax_value_inner(value, ty, decl, attrs)))?)
    }

    fn syntax_value_inner(&mut self, value: &crate::syntax::Syntax, ty: &crate::syntax::Syntax, decl: Name, attrs: &Stx) -> R<super::Definition> {
        self.reset();
        self.command.scope.sync(&mut self.m);
        // `elabMutualDef`'s context: the declaration name for auxiliary names, exported unless private or the body
        // is not exposed (a generated `meta def` outside an `@[expose] meta section`).
        self.decl_name = decl;
        // Generated syntax definitions are meta, including auxiliary code emitted while elaborating their bodies.
        self.mark_meta(decl);
        self.let_recs_to_lift.clear();
        let private = self.m.st_ref().names.is_private(decl);
        let exposed = self.syntax_exposed(attrs);
        self.set_exporting(self.module_file && !private && exposed);
        // Retain the instantiated body (`mkBodyInfo`) for consumers of the info tree, as `elabFunValues` does.
        let elab = |me: &mut Self| {
            let ty = me.elab_type(ty)?;
            let body = me.with_body_info(value, |me| {
                let x = me.elab(value, Some(ty))?;
                // `elabMutualDef`'s `synthesizeSyntheticMVarsNoPostponing`.
                me.synthesize(crate::elab::Postpone::No)?;
                Ok(me.m.instantiate_mvars(x))
            });
            match body {
                Ok(x) => Ok((ty, x)),
                Err(ex) => {
                    me.log_fun_values_failure(ex)?;
                    Ok((ty, me.mk_labeled_sorry(ty, true, true)?))
                }
            }
        };
        // `runTermElabM` elaborates the section variables first. The check of a local notation's quotation can name them.
        let vars = self.command.scope.vars.clone();
        let r: crate::meta::R<_> = if vars.is_empty() { elab(self) } else {
            let lctx = self.m.lctx();
            let univs = std::mem::replace(&mut self.level_names, self.command.scope.univs.clone());
            let r = self.with_section_vars(&vars, |me, locals| {
                me.section_fvars = vars.iter().map(|v| v.uid).zip(locals[locals.len() - vars.len()..].iter().copied()).collect();
                elab(me)
            });
            self.section_fvars.clear();
            self.level_names = univs;
            self.m.set_lctx(lctx);
            r
        };
        let (ty, mut x) = r?;
        // `elabMutualDef` instantiates elaborated values again after `elabFunValues` (`MutualDef.lean:1404`),
        // resolving delayed metavariables whose pending values became mvar-free during the first pass's write-back.
        x = self.m.instantiate_mvars(x);
        if !vars.is_empty() && self.m.st_ref().has_fvar(x) {
            return Err("elaboration: the value depends on a section variable".into());
        }
        let (mut lparams, mut ty, mut aux_before, mut custom_hints) = (Vec::new(), ty, None, None);
        let mut groups = Vec::new();
        if !self.let_recs_to_lift.is_empty() {
            let main = crate::elab::let_rec::MainDef {
                ref_: self.get_ref().clone(),
                declaration: crate::syntax::Syntax::missing(),
                name: decl,
                kind: crate::elab::decl::DeclKind::Def,
                example: false,
                header: ty,
                value: x,
                fun_local: None,
                var_ids: Vec::new(),
                used: None,
                user_univs: Vec::new(),
                modifiers: crate::elab::predef::Modifiers {
                    compute_kind: crate::elab::predef::ComputeKind::Meta,
                    ..Default::default()
                },
                termination: crate::elab::predef::TerminationHints::none(),
            };
            let elab = self.with_command_aux_names(|me| me.let_rec_closure(vec![main]))?;
            lparams = elab.lparams;
            ty = elab.ty;
            x = elab.value;
            aux_before = Some(elab.aux_before);
            custom_hints = elab.hints;
            groups = elab.groups;
        } else {
            // `MutualClosure.main` instantiates main values (`MutualDef.lean:1125`) even with no `let rec`s.
            x = self.m.instantiate_mvars(x);
        }
        let mut out = Vec::new();
        let [before, after] = self.drain_aux_decls_around(aux_before.unwrap_or(usize::MAX));
        let mut refusals = Vec::new();
        let mut check_limits = rustc_hash::FxHashMap::default();
        let mut push_aux = |me: &mut Self, a: crate::elab::decl::AuxDecl, out: &mut Vec<(Const, crate::modules::Exported)>| -> R<()> {
            let (ty, value) = (crate::env::strip_unexported_mdata(me.m.st(), a.ty), crate::env::strip_unexported_mdata(me.m.st(), a.value));
            let kind = a.const_kind(value);
            let c = Const { name: a.name, lparams: a.lparams, ty, kind, unsafe_: a.unsafe_ };
            if let Some(limit) = a.check_limit { check_limits.insert(a.name, limit); }
            if a.kernel_replacement.is_none() {
                // `addDecl`'s `warnIfUsesSorry`, at the command.
                let reference = me.get_ref().clone();
                me.warn_if_uses_sorry(&reference, &[&c])?;
            }
            out.push((me.prepare_syntax_const(c, a.kernel_replacement.map(|axiom| *axiom), &mut refusals)?, a.exported));
            Ok(())
        };
        for a in before {
            push_aux(self, a, &mut out)?;
        }
        self.commit_aux_info();
        // `instantiateMVarsAtPreDecls` (`MutualDef.lean:1442`) runs before checking for unassigned metavariables.
        ty = self.m.instantiate_mvars(ty);
        x = self.m.instantiate_mvars(x);
        // `addPreDefinitions`' reports of the metavariables that are left.
        if self.m.st_ref().ex.has_mvar(x) {
            let pending = self.m.get_mvars(x);
            if self.log_unassigned_using_error_infos(&pending, None)? {
                x = self.mk_labeled_sorry(ty, true, true)?;
            }
        }
        x = self.recover_predef_levels(decl, x)?;
        let probe = Const { name: decl, lparams, ty, kind: crate::env::Kind::Def { value: x, hints: crate::env::Hints::Opaque, all: crate::env::Block::Alone, partial: false }, unsafe_: false };
        let exported = self.syntax_export_with_exposed(&probe, exposed);
        let hints = custom_hints.unwrap_or_else(|| {
            let outer = self.replace_exporting(exported == crate::modules::Exported::AsIs);
            let h = self.regular_hints(x);
            self.set_exporting(outer);
            h
        });
        let c = Const { kind: crate::env::Kind::Def { value: x, hints, all: crate::env::Block::Alone, partial: false }, ..probe };
        let reference = self.get_ref().clone();
        self.warn_if_uses_sorry(&reference, &[&c])?;
        let (at, main) = (out.len(), c);
        for a in after {
            push_aux(self, a, &mut out)?;
        }
        let main = self.prepare_syntax_const(main, None, &mut refusals)?;
        out.insert(at, (main, exported));
        let has_error = self.has_sorry(x) || self.m.st_ref().is_open(x);
        Ok(super::Definition { consts: out, refusals, check_limits, groups, has_error })
    }

    /// The constant `c` as it is published: when the kernel can't take its terms, an axiom, with the refusal in `refusals`.
    fn prepare_syntax_const(&mut self, c: Const, replacement: Option<Const>, refusals: &mut Vec<(Name, crate::elab::command::LocalRefusal)>) -> R<Const> {
        let (c, refusal) = self.prepare_publication(c, replacement)?;
        if let Some(refusal) = refusal {
            let st = self.m.st();
            let refusal = refusal.map(|axiom| Const { ty: st.persist(axiom.ty).expect("the persistent segment is full"), ..axiom }, |info| info);
            refusals.push((c.name, refusal));
        }
        Ok(c)
    }

    /// The generated `meta def`'s body exposure, including its explicit declaration attributes.
    fn syntax_exposed(&mut self, attrs: &Stx) -> bool {
        let attrs = attrs.to_syntax();
        let list = attrs.arg(0).arg(1);
        let mut expose = false;
        let mut no_expose = false;
        for a in list.args() {
            if a.atom_val().is_some() {
                continue;
            }
            if a.arg(0).has_atom("scoped") && self.command.scope.ns.is_anon() {
                continue;
            }
            let body = a.arg(1);
            let Ok(attr) = self.with_exporting(false, |me| me.expand_attr_macros(&body, 0)) else {
                continue;
            };
            let inst = if std::sync::Arc::ptr_eq(&attr.0, &body.0) { a.clone() } else { a.set_arg(1, attr) };
            if self.attr_named(&inst, "no_expose") {
                no_expose = true;
            } else if self.attr_named(&inst, "expose") {
                expose = true;
            }
        }
        !no_expose && (expose || (self.command.scope.expose && self.command.scope.meta))
    }

    pub(super) fn syntax_export(&mut self, c: &Const, attrs: &Stx) -> crate::modules::Exported {
        let exposed = self.syntax_exposed(attrs);
        self.syntax_export_with_exposed(c, exposed)
    }

    fn syntax_export_with_exposed(&self, c: &Const, exposed: bool) -> crate::modules::Exported {
        use crate::modules::Exported;
        if let Some(export) = self.private_decl_export(c.name) {
            export
        } else if !self.module_file {
            Exported::AsIs
        } else if matches!(c.kind, crate::env::Kind::Thm { .. }) || !exposed {
            Exported::Axiom
        } else {
            Exported::AsIs
        }
    }

    /// The parser view the next commands are elaborated with.
    pub fn set_parser_view(&mut self, v: ParserView) {
        self.parser_view = Some(v);
    }

    fn host(&mut self) -> crate::meta::R<ElabHost<'_, C>> {
        let Some(view) = self.parser_view.clone() else { return crate::meta::err("the parser view is not set (set_parser_view)") };
        Ok(ElabHost { e: self, view })
    }

    /// `stxQuot.expand` uses the scope already reserved by `elabTermAux`.
    pub(in crate::elab) fn term_quotation(&mut self, stx: &Stx) -> crate::meta::R<Syntax> {
        let result = {
            let mut host = self.host()?;
            super::quot::Q::new(&mut host).expand_quotation(stx)
        };
        result.or_else(|error| self.syntax_error(error))
    }

    /// `match_syntax.expand` on a term `match` with quotation patterns: its patterns as written, its right-hand
    /// sides elaborated lazily.
    pub(crate) fn expand_syntax_match(&mut self, m: &crate::syntax::Syntax) -> crate::meta::R<crate::syntax::Syntax> {
        let r = {
            let mut h = self.host()?;
            super::quot::Q::new(&mut h).match_syntax_of(m)
        };
        r.or_else(|e| self.syntax_error(e))
    }

    /// A syntax-extending command, its effects added to the command's; `None` when `stx` is none of them.
    pub fn syntax_command(&mut self, stx: &Stx) -> Option<crate::meta::R<()>> {
        if (self.m.opts().trace_elab_command || self.parser_view.is_none())
            && let Some(r) = self.lean_syntax_command(stx)
        {
            return Some(r);
        }
        if self.parser_view.is_none() {
            return None;
        }
        let ranges = self.syntax_command_ranges(stx);
        let outer = std::mem::replace(&mut self.syntax_ranges, ranges);
        let r = self.syntax_command_with_ranges(stx);
        self.syntax_ranges = outer;
        r
    }

    /// With `trace.Elab.command`, which shows the commands a syntax-extending command expands to, Lean's own
    /// elaboration of it: the `syntax` command elaborators make their definitions' commands and the macros expand into
    /// commands, each elaborated as a command. `None` for other commands.
    fn lean_syntax_command(&mut self, stx: &Stx) -> Option<crate::meta::R<()>> {
        let kind = self.m.st_ref().names.display(stx.node_kind()?);
        let elaborator = match kind.as_str() {
            "Lean.Parser.Command.syntax" => "Leap.elabSyntaxCommand",
            "Lean.Parser.Command.syntaxAbbrev" => "Lean.Elab.Command.elabSyntaxAbbrev",
            "Lean.Parser.Command.notation" | "Lean.Parser.Command.mixfix" | "Lean.Parser.Command.macro"
            | "Lean.Parser.Command.macro_rules" | "Lean.Parser.Command.elab" | "Lean.Parser.Command.elab_rules" => {
                return self.lean_meta_core_command(stx);
            }
            _ => return None,
        };
        Some(self.lean_builtin_command(elaborator, &kind, false, stx))
    }

    /// `SyntaxRanges` of the syntax command `stx`. `syntax`: the parser definition's range is the command's, its
    /// selection the `(name := n)` identifier, else the keyword. `macro` quotes its parser and rules from the
    /// keyword through the right-hand side. `declare_syntax_cat c` selects `c` for the category. Standalone
    /// `macro_rules` sets its own ranges for each group.
    fn syntax_command_ranges(&mut self, stx: &Stx) -> SyntaxRanges {
        let both = || {
            let whole = stx.to_syntax();
            Some((whole.clone(), whole))
        };
        let kind = stx.node_kind().map(|k| self.m.st_ref().names.display(k)).unwrap_or_default();
        match kind.as_str() {
            "Lean.Parser.Command.syntax" | "Lean.Parser.Command.macro" | "Lean.Parser.Command.notation"
            | "Lean.Parser.Command.elab" => {
                let range = if kind == "Lean.Parser.Command.macro" {
                    let tail = super::arg(stx, 8);
                    Syntax::node(self.k.null, vec![super::arg(stx, 3).to_syntax(), super::arg(&tail, 3).to_syntax()])
                } else {
                    stx.to_syntax()
                };
                let named = super::arg(stx, 5);
                let selection = if !named.args().is_empty() {
                    let id = super::arg(&super::arg(&named, 0), 3).to_syntax();
                    if id.ident_name().and_then(|n| self.decl_namespace(n)).is_some() { range.clone() } else { id }
                } else if matches!(kind.as_str(), "Lean.Parser.Command.syntax" | "Lean.Parser.Command.elab") {
                    super::arg(stx, 3).to_syntax()
                } else {
                    range.clone()
                };
                let other = (kind != "Lean.Parser.Command.syntax").then(|| (range.clone(), range.clone()));
                SyntaxRanges { parser: Some((range, selection)), other, ..Default::default() }
            }
            "Lean.Parser.Command.syntaxAbbrev" => {
                let id = super::arg(stx, 3);
                let selection = if super::ident(&id).and_then(|n| self.decl_namespace(n)).is_some() { stx.clone() } else { id };
                SyntaxRanges { other: Some((stx.to_syntax(), selection.to_syntax())), ..Default::default() }
            }
            "Lean.Parser.Command.elab_rules" | "Lean.Parser.Command.mixfix" => SyntaxRanges { other: both(), ..Default::default() },
            "Lean.Parser.Command.syntaxCat" => {
                let cat = super::ident(&super::arg(stx, 2)).unwrap_or(Name::ANON);
                let category = self.m.st().names.of("Lean.Parser.Category");
                let decl = self.m.st().names.append(category, cat);
                SyntaxRanges { parser: both(), category: Some((decl, stx.to_syntax(), super::arg(stx, 2).to_syntax())), other: both() }
            }
            _ => SyntaxRanges::default(),
        }
    }

    fn syntax_command_with_ranges(&mut self, stx: &Stx) -> Option<crate::meta::R<()>> {
        let mut h = match self.host() {
            Ok(h) => h,
            Err(e) => return Some(Err(e)),
        };
        let out = match super::command(&mut h, stx)? {
            Ok(out) => out,
            Err(e) => return Some(self.syntax_error(e)),
        };
        Some(self.apply_out(out))
    }

    /// A syntax command's error, at its syntax.
    pub(crate) fn syntax_error<T>(&mut self, e: super::Error) -> crate::meta::R<T> {
        match &e.at {
            Some(at) => self.with_ref(at, |_| Err(e.ex)),
            None => Err(e.ex),
        }
    }

    /// The attribute instance `$kind $attr $arg`.
    fn attr_instance(&mut self, attr: &str, arg: crate::name::Name, kind: Kind) -> crate::syntax::Syntax {
        use crate::syntax::Syntax;
        let mut n = |s: &str| self.m.st().names.of(s);
        let null = n("null");
        let modifier = match kind {
            Kind::Global => Vec::new(),
            Kind::Scoped(_) => vec![Syntax::node(n("Lean.Parser.Term.scoped"), vec![Syntax::atom("scoped")])],
            Kind::Local => vec![Syntax::node(n("Lean.Parser.Term.local"), vec![Syntax::atom("local")])],
        };
        let attr_kind = Syntax::node(n("Lean.Parser.Term.attrKind"), vec![Syntax::node(null, modifier)]);
        let simple = Syntax::node(n("Lean.Parser.Attr.simple"), vec![Syntax::ident(n(attr)), Syntax::node(null, vec![Syntax::ident(arg)])]);
        Syntax::node(n("Lean.Parser.Term.attrInstance"), vec![attr_kind, simple])
    }

    fn apply_out(&mut self, out: Out) -> crate::meta::R<()> {
        // `elabDeclareSyntaxCat` registers the category (`registerParserCategory`) before it elaborates anything.
        let (categories, entries): (Vec<_>, Vec<_>) =
            out.parser.iter().cloned().partition(|(e, _)| matches!(e, crate::parse::state::Entry::Category { .. }));
        self.lean_meta_parser_entries(&categories)?;
        // Parser declaration attributes may inspect whether the declaration already exists.
        let mut after_attrs = Vec::new();
        for (decl, attrs) in out.attrs {
            let attrs = attrs.to_syntax();
            let mut insts = self.elab_decl_attrs(&attrs)?;
            let private = self.m.st_ref().names.is_private(decl);
            let default_exposed = self.command.scope.expose && self.command.scope.meta;
            self.with_exporting(!private, |me| me.warn_expose_attributes(&insts, default_exposed))?;
            insts.retain(|a| !self.attr_named(a, "expose") && !self.attr_named(a, "no_expose"));
            let deprecated = insts.iter().any(|a| self.attr_named(a, "deprecated"));
            for inst in insts {
                let attr = self.attr_inst_name(&inst);
                let name = self.m.st().names.str(Name::ANON, &attr);
                if self.lean_attr_time(name) == crate::elab::lean_meta::AttrTime::BeforeElaboration {
                    let before = self.aux_decls.len();
                    self.with_deprecation_context(deprecated, |me| me.with_aux_name_base(decl, |me| me.apply_attr(decl, &inst)))?;
                    self.commit_aux_since(before)?;
                } else {
                    after_attrs.push((decl, inst, deprecated));
                }
            }
        }
        // `addPreDefinitions`' `Elab.definition.body` for the definitions of the commands this one expands to.
        if self.m.opts().trace_definition_body {
            let lctx = self.m.lctx();
            self.m.set_lctx(crate::meta::Ctx(0));
            let traced = out.metas.iter().try_for_each(|name| {
                let Some((c, _)) = out.consts.iter().find(|(c, _)| c.name == *name) else { return Ok(()) };
                let crate::env::Kind::Def { value, .. } = c.kind else { return Ok(()) };
                use crate::elab::lean_meta::traces::Part;
                self.capture_trace("Elab.definition.body", &[
                    Part::Name(c.name), Part::Text(" : "), Part::Expr(c.ty), Part::Text(" :=\n"), Part::Expr(value),
                ])
            });
            self.m.set_lctx(lctx);
            traced?;
        }
        let mut refusals: rustc_hash::FxHashMap<_, _> = out.refusals.into_iter().collect();
        // Lean's `addDecl` throws for these, before the definition is compiled.
        let malformed: Vec<Name> = refusals.iter().filter(|(_, r)| matches!(r, crate::elab::command::Refusal::Malformed { .. })).map(|(n, _)| *n).collect();
        for (c, export) in out.consts {
            let name = c.name;
            let (refusal, limit) = (refusals.remove(&name), out.check_limits.get(&name).copied());
            // A lifted `let rec` is added at its name.
            let reference = out.groups.iter().flat_map(|g| &g.refs).find(|(n, _)| *n == name).map_or_else(|| self.get_ref().clone(), |(_, r)| r.clone());
            self.with_ref(&reference, |me| {
                if refusal.is_some() { return me.publish_prepared(c, export, refusal, limit); }
                me.install_const(c.clone(), export)?;
                me.effects.consts.push(c);
                // `addDecl`'s `registerNamePrefixes`.
                me.apply_aux_limit(name, limit);
                me.register_name_prefixes(name)
            })?;
        }
        for (decl, stx) in out.binder_infos {
            self.add_decl_binder_info(&stx.to_syntax(), decl, true)?;
        }
        // Each compiled as its `meta def` command is elaborated.
        let parsers: Vec<Name> = out.parser.iter().filter_map(|(e, _)| match e {
            crate::parse::state::Entry::Parser { decl, .. } => Some(*decl),
            _ => None,
        }).collect();
        let mut ranges = out.ranges;
        for name in out.metas {
            self.mark_meta(name);
            if !malformed.contains(&name) && !out.groups.iter().any(|g| g.members.iter().any(|(m, _)| *m == name)) {
                // A lifted let-rec group queues its own pre-definitions.
                self.fork_command_aux_names(1);
                self.with_command_aux_names(|me| me.compile_later(&[name]));
            }
            let r = &self.syntax_ranges;
            let declaration_range = match &r.category {
                Some((decl, range, selection)) if *decl == name => Some((range.clone(), selection.clone())),
                _ if parsers.contains(&name) => r.parser.clone(),
                _ => r.other.clone(),
            };
            if let Some((range, selection)) = declaration_range {
                ranges.push((name, range, selection));
            }
        }
        let previous = std::mem::replace(&mut self.decl_attrs, true);
        let publication = out.groups.into_iter().try_for_each(|group| {
            self.apply_predef_group_attrs(&group, |me, name, attrs| me.apply_decl_attrs_at(name, attrs, false))?;
            self.finish_predef_realizations(&group.realizations)?;
            for (name, attrs) in &group.members {
                self.apply_decl_attrs_at(*name, attrs, true)?;
                if let Some((_, ref_)) = group.refs.iter().find(|(n, _)| n == name) {
                    self.add_decl_binder_info(ref_, *name, true)?;
                }
            }
            Ok(())
        });
        self.decl_attrs = previous;
        publication?;
        // `declareSyntaxCatQuotParser` elaborates the category's quotation parser, compiled and registered, before the
        // category's definition, which `addPreDefDocs` documents once it is compiled.
        let registered = !categories.is_empty();
        if registered {
            self.compile_queued(self.compile_queue.len())?;
            self.lean_meta_parser_entries(&entries)?;
        }
        // The doc comments, as the elaboration of the definitions the command expands to adds them.
        // Compile before Verso docstrings (`addAndCompileNonRec` compiles before `addPreDefDocs`).
        let docs: Vec<(Name, Syntax)> = out.docs.into_iter().map(|(decl, doc)| (decl, doc.to_syntax())).collect();
        let verso = self.m.n("Lean.Parser.Command.versoCommentBody");
        if !registered && docs.iter().any(|(_, doc)| doc.arg(1).kind() == verso) {
            let saved_aux = (self.aux_name_base, self.aux_name_idx, self.aux_name_parents.clone(), self.command_aux_name_idx);
            let r = self.compile_queued(self.compile_queue.len());
            (self.aux_name_base, self.aux_name_idx, self.aux_name_parents, self.command_aux_name_idx) = saved_aux;
            r?;
        }
        for (decl, doc) in docs {
            // A syntax declaration's comment documents no parameters.
            let binders = Syntax::node(self.k.null, Vec::new());
            self.add_doc_comment(decl, doc, binders)?;
        }
        // The declarations' other attributes after type checking, before the parser attributes (applied after
        // compilation) register the parsers and their kinds.
        for (decl, inst, deprecated) in after_attrs {
            self.with_deprecation_context(deprecated, |me| me.with_aux_name_base(decl, |me| {
                if me.attr_after_compilation(&inst) {
                    me.defer_attribute(decl, &inst);
                    Ok(())
                } else {
                    me.apply_attr(decl, &inst)
                }
            }))?;
        }
        // Otherwise Lean's parser extension takes up a parser and the node kinds it adds once the parser's
        // declaration is compiled: the parser attribute applies after compilation, and adds them.
        if !registered && !entries.is_empty() {
            self.after_compile.push(crate::elab::AfterCompilation::ParserEntries(entries));
        }
        for (e, k) in out.parser {
            if matches!(e, crate::parse::state::Entry::Kind(_)) {
                continue;
            }
            let layer = self.m.local_entry_layer();
            self.effects.parser.push(ParserEffect::Register(e, k, layer));
        }
        // The generated parser definition publishes its range after the parser attribute.
        let mut other_ranges = Vec::new();
        for (name, range, selection) in ranges {
            if parsers.contains(&name) {
                self.after_compile.push(crate::elab::AfterCompilation::DeclarationRange(name, range, selection));
            } else {
                other_ranges.push((name, range, selection));
            }
        }
        // `@[macro k] decl`; a local one is not in the module's records.
        for (kind, m) in out.native_macros {
            self.add_native_macro(kind, m);
        }
        for (k, decl, kind) in out.macros {
            // Lean's `[macro k]` entry, which Lean code and the importers' macro expansion read, once `decl` is compiled.
            let inst = self.attr_instance("macro", k, kind);
            let deprecated = self.syntax_is_deprecated(k)?;
            self.with_deprecation_context(deprecated, |me| me.defer_attribute(decl, &inst));
            let scope = match kind {
                Kind::Global => None,
                Kind::Scoped(ns) => Some(ns),
                Kind::Local => continue,
            };
            let rec = crate::record::Record::Macro { name: k, decl, scope };
            self.m.add_entry(&rec);
            self.effects.entries.push(rec);
        }
        // `@[app_unexpander c] decl`, Lean's entry the pretty printer reads, once `decl` is compiled.
        // Lean 4.37 `elabNotation`: `delabDecl` (including its `@[app_unexpander]` attribute) runs under `withoutCheckDeprecated`.
        self.with_deprecation_context(true, |me| {
            for (c, decl, kind) in out.unexpanders {
                let inst = me.attr_instance("app_unexpander", c, kind);
                me.defer_attribute(decl, &inst);
            }
        });
        for (name, range, selection) in other_ranges {
            self.after_compile.push(crate::elab::AfterCompilation::DeclarationRange(name, range, selection));
        }
        if !out.deprecated_syntaxes.is_empty() && crate::elab::lean_meta::in_file_build() {
            let null = self.k.null;
            for (kind, text, since) in out.deprecated_syntaxes {
                let opt_str = |s: Option<Stx>| match s {
                    Some(stx) => Syntax::node(null, vec![stx.to_syntax()]),
                    None => Syntax::node(null, Vec::new()),
                };
                let args = Syntax::node(null, vec![Syntax::ident(kind), opt_str(text), opt_str(since)]);
                self.lean_builtin_command("Leap.addDeprecatedSyntaxCommand", "deprecatedSyntax", false, &args.to_stx())?;
            }
            self.forget_deprecated_syntax();
        }
        // What the command made stays, after the errors Lean logs, each at its syntax.
        for e in out.errors {
            if let Err(ex) = self.syntax_error::<()>(e) {
                self.log_exception(ex)?;
            }
        }
        Ok(())
    }

    /// A native macro the module declared (`native_macro`), in force as `kind` says.
    fn add_native_macro(&mut self, kind: Kind, m: super::native_macro::NativeMacro) {
        let command = &mut *self.command;
        command.macro_seq += 1;
        let m = std::sync::Arc::new(m);
        match kind {
            Kind::Local => command.scope.local_macros.push((command.macro_seq, m), self.m.local_entry_layer()),
            Kind::Scoped(ns) => command.module_macros.push((command.macro_seq, Some(ns), m), self.m.local_entry_layer()),
            Kind::Global => command.module_macros.push((command.macro_seq, None, m), self.m.local_entry_layer()),
        }
    }

    pub(in crate::elab) fn module_macros_for(&self, k: Name) -> Vec<std::sync::Arc<super::native_macro::NativeMacro>> {
        let mut ms: Vec<_> = self.command.scope.local_macros.iter().filter(|(_, m)| m.kind == k).cloned().collect();
        let active = &self.command.scope.active;
        ms.extend(self.command.module_macros.iter().filter(|(_, ns, m)| m.kind == k && ns.is_none_or(|ns| active.contains(&ns))).map(|(s, _, m)| (*s, m.clone())));
        ms.sort_by_key(|(seq, _)| std::cmp::Reverse(*seq));
        ms.into_iter().map(|(_, m)| m).collect()
    }

    pub(in crate::elab) fn expand_module_macro(&mut self, m: &super::native_macro::NativeMacro, stx: &crate::syntax::Syntax) -> Option<crate::syntax::Syntax> {
        let scope = self.fresh_macro_scope();
        self.expand_module_macro_at(m, stx, scope)
    }

    pub(in crate::elab) fn expand_module_macro_at(&mut self, m: &super::native_macro::NativeMacro, stx: &crate::syntax::Syntax, scope: u64) -> Option<crate::syntax::Syntax> {
        for (p, t) in &m.alts {
            let mut binds = Vec::new();
            if super::native_macro::matches(&mut self.m.st().names, p, stx, &mut binds) {
                return Some(super::native_macro::instantiate(t, &binds, stx.synth_info(), &mut |n| self.add_scope(n, scope)));
            }
        }
        None
    }

    /// Expand the first applicable local or module macro in registration order.
    pub(in crate::elab) fn module_macro_expand(&mut self, stx: &crate::syntax::Syntax) -> Option<crate::syntax::Syntax> {
        let k = self.syntax_kind(stx);
        self.module_macros_for(k).into_iter().find_map(|m| self.expand_module_macro(&m, stx))
    }
}
