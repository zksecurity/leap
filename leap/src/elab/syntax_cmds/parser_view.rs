//! Parser queries during elaboration. A proof needs the same categories, aliases,
//! node kinds and source positions as its header. The parser graph and its
//! executable tables stay with the frontend.
#![forbid(unsafe_code)]
use crate::expr::syntax_value::SyntaxName;
use crate::name::{Name, NameSet, Names};
use crate::parse::engine::{Behavior, Scope};
use crate::parse::parsers::AliasInfo;
use rustc_hash::{FxHashMap, FxHashSet};
use std::rc::{Rc, Weak};
use std::sync::Arc;

type Aliases = FxHashMap<Name, AliasInfo>;

#[derive(Clone, Copy)]
pub struct CategoryInfo {
    pub decl: Name,
    pub behavior: Behavior,
}

#[derive(Clone)]
pub struct ParserView {
    tables: Tables,
    pub src: Arc<str>,
}

#[derive(Clone)]
enum Tables {
    Frontend(Rc<Scope>, Rc<Aliases>),
    Worker(Rc<WorkerTables>),
}

impl ParserView {
    pub fn new(scope: Rc<Scope>, aliases: Rc<Aliases>, src: Arc<str>) -> Self {
        Self { tables: Tables::Frontend(scope, aliases), src }
    }

    pub(crate) fn category(&self, n: Name) -> Option<CategoryInfo> {
        match &self.tables {
            Tables::Frontend(scope, _) => scope.cats.get(&n).map(|c| CategoryInfo { decl: c.decl, behavior: c.behavior }),
            Tables::Worker(w) => {
                let info = w.source.categories.get(&w.original(n)?)?;
                Some(CategoryInfo { decl: w.interned(info.decl), behavior: info.behavior })
            }
        }
    }

    pub(crate) fn category_contains(&self, cat: Name, kind: Name) -> bool {
        match &self.tables {
            Tables::Frontend(scope, _) => scope.cats.get(&cat).is_some_and(|c| c.decls.contains_key(&kind)),
            Tables::Worker(w) => w.original(cat).zip(w.original(kind))
                .is_some_and(|pair| w.source.members.contains(&pair)),
        }
    }

    pub(super) fn is_node_kind(&self, n: Name) -> bool {
        match &self.tables {
            Tables::Frontend(scope, _) => scope.kinds.contains(&n),
            Tables::Worker(w) => w.original(n).is_some_and(|name| w.source.kinds.contains(&name)),
        }
    }

    pub(super) fn alias(&self, n: Name) -> Option<AliasInfo> {
        match &self.tables {
            Tables::Frontend(_, aliases) => aliases.get(&n).copied(),
            Tables::Worker(w) => {
                let alias = w.source.aliases.get(&w.original(n)?)?;
                Some(AliasInfo { decl: w.interned(alias.decl), kind: alias.kind.map(|k| w.interned(k)), ..*alias })
            }
        }
    }
}

/// A snapshot uses the command thread's names. Imported names share their
/// indices. Only names interned after the fork need translation.
struct ParserSnapshot {
    shared: usize,
    kinds: NameSet,
    categories: FxHashMap<Name, CategoryInfo>,
    members: FxHashSet<(Name, Name)>,
    aliases: Aliases,
}

struct WorkerTables {
    source: Arc<ParserSnapshot>,
    to_command: FxHashMap<Name, Name>,
    to_worker: FxHashMap<Name, Name>,
}

impl WorkerTables {
    fn original(&self, n: Name) -> Option<Name> {
        if (n.0 as usize) < self.source.shared { Some(n) } else { self.to_command.get(&n).copied() }
    }

    fn interned(&self, n: Name) -> Name {
        if (n.0 as usize) < self.source.shared { n } else { self.to_worker[&n] }
    }
}

pub(in crate::elab) struct BranchParserView {
    source: Arc<ParserSnapshot>,
    local: Vec<(Name, SyntaxName)>,
    src: Arc<str>,
}

impl BranchParserView {
    pub(in crate::elab) fn replay(&self, names: &mut Names) -> ParserView {
        let mut to_command = FxHashMap::default();
        let mut to_worker = FxHashMap::default();
        for (command, value) in &self.local {
            let worker = value.intern(names);
            to_command.insert(worker, *command);
            to_worker.insert(*command, worker);
        }
        let tables = WorkerTables { source: Arc::clone(&self.source), to_command, to_worker };
        ParserView { tables: Tables::Worker(Rc::new(tables)), src: Arc::clone(&self.src) }
    }
}

/// The frontend makes the parser scope and the alias map unique before
/// modifying them. Weak references detect both replacement and mutation
/// without pinning a prior parser graph.
#[derive(Default)]
pub(in crate::elab) struct ParserCapture {
    scope: Weak<Scope>,
    aliases: Weak<Aliases>,
    src: Option<std::sync::Weak<str>>,
}

impl ParserCapture {
    pub(in crate::elab) fn advance(&mut self, view: &ParserView, names: &Names, shared: usize) -> Option<BranchParserView> {
        let Tables::Frontend(scope, aliases) = &view.tables else { unreachable!("only the frontend dispatches proofs") };
        let scope_key = Rc::downgrade(scope);
        let aliases_key = Rc::downgrade(aliases);
        let src_key = Arc::downgrade(&view.src);
        if self.scope.ptr_eq(&scope_key) && self.aliases.ptr_eq(&aliases_key)
            && self.src.as_ref().is_some_and(|src| src.ptr_eq(&src_key))
        {
            return None;
        }
        let mut local = FxHashSet::default();
        let mut visit = |n: Name| { if n.0 as usize >= shared { local.insert(n); } };
        let mut categories = FxHashMap::default();
        let mut members = FxHashSet::default();
        for (&name, cat) in &scope.cats {
            visit(name);
            visit(cat.decl);
            categories.insert(name, CategoryInfo { decl: cat.decl, behavior: cat.behavior });
            for &kind in cat.decls.keys() {
                visit(kind);
                members.insert((name, kind));
            }
        }
        for (&name, alias) in aliases.iter() {
            visit(name);
            visit(alias.decl);
            if let Some(kind) = alias.kind { visit(kind); }
        }
        for kind in scope.kinds.to_vec() { visit(kind); }
        let local = local.into_iter().map(|n| (n, SyntaxName::capture(names, n))).collect();
        let source = Arc::new(ParserSnapshot { shared, kinds: scope.kinds.clone(), categories, members, aliases: (**aliases).clone() });
        *self = Self { scope: scope_key, aliases: aliases_key, src: Some(src_key) };
        Some(BranchParserView { source, local, src: Arc::clone(&view.src) })
    }
}
