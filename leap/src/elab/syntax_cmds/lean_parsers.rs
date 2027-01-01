//! The elaborator as the parser's host ([`Host`]): the parser reads the elaborator's names, expressions, constants
//! and namespace scope through its one borrow of the elaborator, and the parsers written in Lean (Mathlib's
//! superscripts and subscripts, ...) run on the elaborator's meta layer with that borrow: a parser's function runs
//! from IR, and the parsers of ours it takes as arguments are native parsers its code calls back, in the elaborator
//! the calling primitive lends.
use crate::elab::Elab;
use crate::elab::lean_meta::parser::{self as lp, NativeParsers};
use crate::env::Env;
use crate::expr::Exprs;
use crate::meta::Meta;
use crate::name::{Name, Names};
use crate::parse::engine::{Ctx, Graph, LeanParser, PInfo, Pid, St};
use crate::parse::eval::NsScope;
use crate::parse::parsers::Host;

impl NsScope for Elab<Meta> {
    fn current(&self) -> Name {
        self.ns_scope().current()
    }
    fn opened(&self) -> Vec<Name> {
        self.ns_scope().opened()
    }
    fn is_namespace(&self, n: Name) -> bool {
        self.ns_scope().is_namespace(n)
    }
}

/// The native parsers Lean code calls back, run by the parser's callback in the elaborator the primitive lends.
struct Native<'a>(&'a mut dyn FnMut(&mut dyn Host, Pid, &str, &Ctx, &mut St));

impl NativeParsers<Meta> for Native<'_> {
    fn run(&mut self, e: &mut Elab<Meta>, id: u32, input: &str, _file: &str, ctx: &Ctx, st: &mut St) {
        (self.0)(e, id, input, ctx, st)
    }
}

impl Host for Elab<Meta> {
    fn names(&self) -> &Names {
        &self.m.st.names
    }
    fn names_mut(&mut self) -> &mut Names {
        &mut self.m.st.names
    }
    fn ex(&self) -> &Exprs {
        &self.m.st.ex
    }
    fn env(&self) -> &Env {
        &self.m.env
    }
    fn env_get(&self, n: Name) -> Option<&crate::env::Const> {
        self.env_get_id(n).map(|(_, _, c)| c)
    }
    fn env_get_id(&self, n: Name) -> Option<(u32, Name, &crate::env::Const)> {
        let i = self.m.loaded_copy(n).filter(|&i| !self.m.is_kernel_only(i))?;
        let owner = self.m.modules.as_ref().map_or(Name::ANON, |ms| ms.name(ms.of_const(i)));
        Some((i as u32, owner, self.m.env.at(&self.m.st, i)))
    }
    fn env_decl_id(&self, n: Name) -> Option<(u32, Name)> {
        let i = self.m.loaded_copy(n).filter(|&i| !self.m.is_kernel_only(i))?;
        let owner = self.m.modules.as_ref().map_or(Name::ANON, |ms| ms.name(ms.of_const(i)));
        Some((i as u32, owner))
    }
    fn env_get_builtin_id(&self, n: Name) -> Option<(u32, Name, &crate::env::Const)> {
        let i = self.m.env.unseen_index_of(n)?;
        let owner = self.m.modules.as_ref().map_or(Name::ANON, |ms| ms.name(ms.of_const(i)));
        Some((i as u32, owner, self.m.env.at(&self.m.st, i)))
    }
    fn env_decl_builtin_id(&self, n: Name) -> Option<(u32, Name)> {
        let i = self.m.env.unseen_index_of(n)?;
        let owner = self.m.modules.as_ref().map_or(Name::ANON, |ms| ms.name(ms.of_const(i)));
        Some((i as u32, owner))
    }
    fn enter_parser_visibility_str(&mut self, module: &str) -> Option<crate::meta::ParserVisibilitySaved> {
        if self.m.loaded.is_some() || self.m.visible_constants.is_some() || !self.m.env.has_repeated() {
            return None;
        }
        let name = crate::meta::discr::parse_name(&mut self.m.st.names, module);
        self.m.enter_parser_visibility(name)
    }
    fn enter_parser_visibility(&mut self, module: Name) -> Option<crate::meta::ParserVisibilitySaved> {
        if self.m.loaded.is_none() && self.m.visible_constants.is_none() && !self.m.env.has_repeated() {
            return None;
        }
        self.m.enter_parser_visibility(module)
    }
    fn leave_parser_visibility(&mut self, saved: crate::meta::ParserVisibilitySaved) {
        self.m.leave_parser_visibility(saved);
    }
    fn env_contains(&self, n: Name) -> bool {
        self.m.contains_non_exporting(n)
    }
    /// The elaborator's `resolveGlobalName` (aliases, `protected` names, `open`s), with the private names of the
    /// module and its effective `import all` modules whatever the exporting state.
    fn resolve_global(&mut self, id: Name, opened: &[Name]) -> Vec<(Name, Vec<Name>)> {
        let mut private_modules = vec![self.main_module()];
        if self.module_file {
            private_modules.extend(self.m.import_all_modules.iter().copied());
        }
        let opens = if opened.is_empty() {
            self.command.scope.opens.clone()
        } else {
            let mut opens = (*self.command.scope.opens).clone();
            opens.extend(opened.iter().map(|&ns| crate::elab::OpenDecl::Simple(ns, Vec::new())));
            std::sync::Arc::new(opens)
        };
        let ns = self.command.scope.ns;
        let mut g = crate::elab::resolve::EnvNames {
            names: &mut self.m.st.names,
            env: &self.m.env,
            modules: self.m.modules.as_ref(),
            visible: self.m.visible_constants.as_ref(),
            info: Some(&self.m.info),
            private_modules,
            opens,
        };
        crate::elab::resolve::resolve_global_name(&mut g, ns, id)
    }
    fn runs_lean(&self) -> bool {
        true
    }
    fn lean_eval(&mut self, parser: LeanParser, args: &[Pid], graph: &mut Graph) -> Result<(u32, PInfo), String> {
        let objs = args.iter().map(|&p| {
            let info = graph.info(p);
            lp::native_parser(self, p, &info)
        }).collect::<Result<Vec<_>, _>>()?;
        lp::eval_parser(self, parser, &objs)
    }
    fn lean_info(&mut self, h: u32) -> Result<Option<PInfo>, String> {
        lp::imported_info(self, h)
    }
    fn lean_run(&mut self, h: u32, input: &str, c: &Ctx, s: &mut St, native: &mut dyn FnMut(&mut dyn Host, Pid, &str, &Ctx, &mut St)) -> Result<(), String> {
        lp::run_parser_fn(self, h, input, "", c, s, &mut Native(native))
    }
    fn imported_parser_info(&mut self, module: Option<&str>, decl: Name) -> Option<(bool, crate::parse::engine::First)> {
        lp::imported_parser_info(self, module, decl)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::Core;
    use crate::env::{Const, Env, Kind, Store};
    use crate::modules::{Exported, Modules};

    /// A `module` file that `meta import`s a `module` must see transitive private/meta parser
    /// helpers (`Exported::Absent`) in its loaded import closure while still excluding unimported
    /// siblings and resolving repeated names to the imported copy.
    #[test]
    fn parser_host_sees_private_helpers_in_loaded_closure_and_isolates_siblings() {
        let mut elab = Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Default::default()));
        let leaf = elab.m.n("Leaf");
        let leaf_b = elab.m.n("LeafB");
        let mid = elab.m.n("Mid");
        let sibling = elab.m.n("Sibling");
        let consumer = elab.m.n("Consumer");
        let consumer_ab = elab.m.n("ConsumerAB");
        let consumer_ba = elab.m.n("ConsumerBA");
        let priv_helper = elab.m.n("Leaf.privHelper");
        let shared_priv = elab.m.n("Shared.privHelper");
        let sib_only = elab.m.n("Sibling.only");
        let shared = elab.m.n("Shared.p");
        let prop = elab.m.st.prop();
        let mk_const = |name| Const { name, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };

        let mut modules = Modules::empty();
        let leaf_id = modules.add_module(leaf, &[], true);
        let leaf_b_id = modules.add_module(leaf_b, &[], true);
        let mid_id = modules.add_module(mid, &[(leaf_id, false, false, false)], true);
        let _sib_id = modules.add_module(sibling, &[], true);
        let _cons_id = modules.add_module(consumer, &[(mid_id, false, false, true)], true);
        let _cons_ab_id = modules.add_module(consumer_ab, &[(leaf_id, false, false, true), (leaf_b_id, false, false, true)], true);
        let _cons_ba_id = modules.add_module(consumer_ba, &[(leaf_b_id, false, false, true), (leaf_id, false, false, true)], true);
        elab.m.modules = Some(modules);

        elab.m.enter_module(leaf);
        elab.m.add_const(mk_const(priv_helper), Exported::Absent);
        let idx_priv = elab.m.env.unseen_index_of(priv_helper).expect("Leaf.privHelper") as u32;
        elab.m.add_const(mk_const(shared_priv), Exported::Absent);
        let idx_shared_priv_a = elab.m.env.unseen_index_of(shared_priv).expect("Leaf Shared.privHelper") as u32;
        elab.m.add_const(mk_const(shared), Exported::AsIs);
        let idx_shared_leaf = elab.m.env.unseen_index_of(shared).expect("Leaf Shared.p") as u32;

        elab.m.enter_module(leaf_b);
        elab.m.add_const(mk_const(shared_priv), Exported::Absent);
        let idx_shared_priv_b = elab.m.env.unseen_index_of(shared_priv).expect("LeafB Shared.privHelper") as u32;
        assert_ne!(idx_shared_priv_a, idx_shared_priv_b);

        elab.m.enter_module(sibling);
        elab.m.add_const(mk_const(sib_only), Exported::AsIs);
        elab.m.add_const(mk_const(shared), Exported::AsIs);
        let idx_shared_sib = elab.m.env.unseen_index_of(shared).expect("Sibling Shared.p") as u32;
        assert_ne!(idx_shared_leaf, idx_shared_sib);

        elab.m.enter_module(consumer);
        assert_eq!(Host::env_decl_id(&elab, priv_helper), Some((idx_priv, leaf)));
        assert_eq!(Host::env_get_id(&elab, priv_helper).map(|(i, o, _)| (i, o)), Some((idx_priv, leaf)));
        assert_eq!(Host::env_decl_id(&elab, sib_only), None);
        assert_eq!(Host::env_get_id(&elab, sib_only).map(|(i, o, _)| (i, o)), None);
        assert_eq!(Host::env_decl_id(&elab, shared), Some((idx_shared_leaf, leaf)));

        // Outside an active module (zygote startup), `enter_parser_visibility` applies the same
        // loaded-closure view for `consumer` and restores `visible_constants`, `loaded`, and `import_rank`.
        elab.m.visible_constants = None;
        elab.m.loaded = None;
        elab.m.import_rank = Default::default();
        let saved = Host::enter_parser_visibility(&mut elab, consumer).expect("enter_parser_visibility");
        assert_eq!(Host::env_decl_id(&elab, priv_helper), Some((idx_priv, leaf)));
        assert_eq!(Host::env_decl_id(&elab, sib_only), None);
        assert_eq!(Host::env_decl_id(&elab, shared), Some((idx_shared_leaf, leaf)));
        Host::leave_parser_visibility(&mut elab, saved);
        assert!(elab.m.visible_constants.is_none());
        assert!(elab.m.loaded.is_none());
        assert!(elab.m.import_rank.is_empty());

        // When two non-visible copies of a helper are both in the loaded closure, `enter_parser_visibility`
        // must tie-break by the entered module's import order regardless of ambient `import_rank` or `current`.
        elab.m.enter_module(consumer_ab);
        let ab_rank = elab.m.import_rank.clone();
        assert_eq!(Host::env_decl_id(&elab, shared_priv), Some((idx_shared_priv_b, leaf_b)));
        let saved = Host::enter_parser_visibility(&mut elab, consumer_ba).expect("enter consumer_ba from consumer_ab");
        assert_eq!(Host::env_decl_id(&elab, shared_priv), Some((idx_shared_priv_a, leaf)));
        Host::leave_parser_visibility(&mut elab, saved);
        assert_eq!(&*elab.m.import_rank, &*ab_rank);
        assert_eq!(Host::env_decl_id(&elab, shared_priv), Some((idx_shared_priv_b, leaf_b)));

        // Also when ambient `import_rank` is empty while `modules.current` still points to `consumer_ab`.
        elab.m.import_rank = Default::default();
        let saved = Host::enter_parser_visibility(&mut elab, consumer_ba).expect("enter consumer_ba with empty ambient rank");
        assert_eq!(Host::env_decl_id(&elab, shared_priv), Some((idx_shared_priv_a, leaf)));
        Host::leave_parser_visibility(&mut elab, saved);
        assert!(elab.m.import_rank.is_empty());
    }
}
