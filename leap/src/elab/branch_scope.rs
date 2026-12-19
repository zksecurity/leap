//! The native command scope read by a proof body on a worker.
#![forbid(unsafe_code)]
use super::{OpenDecl, Scope};
use crate::branch_terms::{BranchSyntax, BranchTerms, TermRoots};
use crate::elab::lean_meta::ScopeOp;
use crate::env::Store;
use crate::info::{InstanceScopeAction, UnificationHintAction};
use crate::name::Name;
use crate::syntax::Syntax;
use std::rc::Rc;

enum BranchOpenDecl {
    Simple(u32, Vec<u32>),
    Explicit(u32, u32),
}

struct BranchVar {
    name: u32,
    uid: u32,
    bi: crate::expr::BI,
    ty: BranchSyntax,
    anonymous: bool,
    tactic: Option<(usize, BranchSyntax)>,
}

enum BranchInstanceAction {
    Open(u32),
    Local(u32, crate::record::InstancePriority),
    Erase(u32),
    View {
        leaves: Vec<(Vec<String>, Vec<(u32, crate::record::InstancePriority, Vec<u32>)>)>,
        opened: Vec<u32>,
        closed: Vec<u32>,
        erased: Vec<u32>,
        restored: Vec<u32>,
    },
}

enum BranchHintAction {
    Open(u32),
    View {
        entries: Vec<(u32, Vec<String>)>,
        active: Vec<u32>,
    },
}

enum BranchRedChange {
    Open(u32),
    Local(u32, crate::info::Red),
}

enum BranchDiscrKey {
    Star,
    Other,
    Arrow,
    Lit(u64),
    BigLit(u32),
    Str(u32),
    Const(u32, u32),
    FVar(u32, u32),
    Proj(u32, u32, u32),
}

struct BranchExtEntry {
    name: u32,
    prio: u32,
    keys: Vec<BranchDiscrKey>,
    scope: Option<u32>,
}

enum BranchPat {
    Any(Option<u32>),
    Kinds(Vec<u32>, Option<u32>),
    Node(u32, Vec<BranchPat>),
    Null(Vec<BranchPat>),
    Ident(u32),
    Lit(u32, String),
}

enum BranchPre {
    Namespace(u32),
    Decl(u32, Vec<String>),
}

enum BranchTmpl {
    Atom(String),
    Ident(u32, Vec<BranchPre>, bool),
    Node(u32, Vec<BranchTmpl>),
    Var(u32, Option<(u32, u32)>),
}

struct BranchNativeMacro {
    decl: u32,
    kind: u32,
    alts: Vec<(BranchPat, BranchTmpl)>,
}

/// Native scope packet transported across proof runtimes. Lean Options are carried by `BranchScopeOptions`.
/// The packet's names and syntax can be replayed against an independent worker store.
pub(super) struct BranchNativeScope {
    terms: BranchTerms,
    /// Registration prefixes that the native scope events index into.
    registrations: (usize, usize, usize),
    native_options: crate::meta::Opts,
    ns: u32,
    opens: Vec<BranchOpenDecl>,
    univs: Vec<u32>,
    includes: Vec<u32>,
    omits: Vec<u32>,
    active: Vec<u32>,
    instance_scope: Vec<(usize, BranchInstanceAction)>,
    hint_scope: Vec<(usize, BranchHintAction)>,
    red_scope: Vec<(usize, BranchRedChange)>,
    local_ext: Vec<BranchExtEntry>,
    ext_erasures: Vec<(u32, bool)>,
    simproc_erasures: Vec<(u32, bool)>,
    local_macros: Vec<(u64, BranchNativeMacro)>,
    simp_depth: usize,
    expose: bool,
    meta: bool,
    noncomputable: bool,
    public: bool,
    var_decls: Vec<BranchSyntax>,
    var_uids: Vec<u32>,
    vars: Vec<BranchVar>,
}

enum BranchScopeOp {
    Push,
    Pop,
    Activate(u32),
    DelimitsLocal(usize),
}

/// Scope operations applied to Lean environment extensions from the module's start through the signature.
/// A fresh worker extension state replays the whole log, so its per-extension `scope_seen` starts at zero.
pub(super) struct BranchExtensionScope {
    terms: BranchTerms,
    ops: Vec<BranchScopeOp>,
}

impl BranchExtensionScope {
    pub(super) fn capture(st: &Store, ops: &[ScopeOp]) -> Self {
        let mut names = Vec::new();
        let ops = ops
            .iter()
            .map(|op| match op {
                ScopeOp::Push => BranchScopeOp::Push,
                ScopeOp::Pop => BranchScopeOp::Pop,
                ScopeOp::Activate(n) => {
                    let index = names.len() as u32;
                    names.push(*n);
                    BranchScopeOp::Activate(index)
                }
                ScopeOp::DelimitsLocal(depth) => BranchScopeOp::DelimitsLocal(*depth),
            })
            .collect();
        let terms = BranchTerms::capture(
            st,
            &TermRoots {
                names,
                levels: Vec::new(),
                exprs: Vec::new(),
            },
        );
        Self { terms, ops }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.ops.is_empty()
    }

    pub(super) fn replay_ref(&self, st: &mut Store) -> Vec<ScopeOp> {
        if self.ops.is_empty() {
            return Vec::new();
        }
        let names = self.terms.replay_ref(st).names;
        self.ops
            .iter()
            .map(|op| match *op {
                BranchScopeOp::Push => ScopeOp::Push,
                BranchScopeOp::Pop => ScopeOp::Pop,
                BranchScopeOp::Activate(index) => ScopeOp::Activate(names[index as usize]),
                BranchScopeOp::DelimitsLocal(depth) => ScopeOp::DelimitsLocal(depth),
            })
            .collect()
    }
}

impl BranchNativeScope {
    /// Capture the command scope at the proof's signature. Local ext, simproc and macro registrations require their own packet.
    pub(super) fn capture(
        scope: &Scope,
        m: &crate::meta::Meta,
        source: &std::sync::Arc<str>,
    ) -> Result<Self, String> {
        let st = &m.st;
        let info = &m.info;

        let registrations = (
            m.registered_instances_len(),
            info.unification_hints.entries.len(),
            info.red.extra_len(),
        );
        if scope
            .instance_scope
            .iter()
            .any(|event| event.after > registrations.0)
            || scope
                .unification_hint_scope
                .iter()
                .any(|event| event.after > registrations.1)
            || scope
                .red_scope
                .iter()
                .any(|event| event.after > registrations.2)
        {
            return Err("proof signature has a scope event beyond its registration prefix".into());
        }
        let mut roots = TermRoots {
            names: Vec::new(),
            levels: Vec::new(),
            exprs: Vec::new(),
        };
        let mut name = |n: Name| {
            let index = roots.names.len() as u32;
            roots.names.push(n);
            index
        };
        let syntax = |s: &Syntax| BranchSyntax::capture(s, st, source);
        let ns = name(scope.ns);
        let opens = scope
            .opens
            .iter()
            .map(|entry| match entry {
                OpenDecl::Simple(n, except) => BranchOpenDecl::Simple(
                    name(*n),
                    except.iter().copied().map(&mut name).collect(),
                ),
                OpenDecl::Explicit(n, rename) => BranchOpenDecl::Explicit(name(*n), name(*rename)),
            })
            .collect();
        let univs = scope.univs.iter().copied().map(&mut name).collect();
        let includes = scope.includes.iter().copied().map(&mut name).collect();
        let omits = scope.omits.iter().copied().map(&mut name).collect();
        let active = scope.active.iter().copied().map(&mut name).collect();
        let instance_scope = scope
            .instance_scope
            .iter()
            .map(|event| {
                let action = match &event.action {
                    InstanceScopeAction::Open(n) => BranchInstanceAction::Open(name(*n)),
                    InstanceScopeAction::Local(n, priority) => {
                        BranchInstanceAction::Local(name(*n), priority.clone())
                    }
                    InstanceScopeAction::Erase(n) => BranchInstanceAction::Erase(name(*n)),
                    InstanceScopeAction::View(view) => BranchInstanceAction::View {
                        leaves: view
                            .leaves
                            .iter()
                            .map(|leaf| {
                                (
                                    leaf.keys.clone(),
                                    leaf.values
                                        .iter()
                                        .map(|(n, priority, path)| {
                                            (name(*n), priority.clone(), path.clone())
                                        })
                                        .collect(),
                                )
                            })
                            .collect(),
                        opened: view.opened.iter().copied().map(&mut name).collect(),
                        closed: view.closed.iter().copied().map(&mut name).collect(),
                        erased: view.erased.iter().copied().map(&mut name).collect(),
                        restored: view.restored.iter().copied().map(&mut name).collect(),
                    },
                };
                (event.after, action)
            })
            .collect();
        let hint_scope = scope
            .unification_hint_scope
            .iter()
            .map(|event| {
                let action = match &event.action {
                    UnificationHintAction::Open(n) => BranchHintAction::Open(name(*n)),
                    UnificationHintAction::View(view) => BranchHintAction::View {
                        entries: view
                            .entries
                            .iter()
                            .map(|(n, keys)| (name(*n), keys.clone()))
                            .collect(),
                        active: view.active.iter().copied().map(&mut name).collect(),
                    },
                };
                (event.after, action)
            })
            .collect();
        let red_scope = scope
            .red_scope
            .iter()
            .map(|event| {
                let change = match event.change {
                    crate::info::RedScopeChange::Open(n) => BranchRedChange::Open(name(n)),
                    crate::info::RedScopeChange::Local(n, red) => {
                        BranchRedChange::Local(name(n), red)
                    }
                };
                (event.after, change)
            })
            .collect();
        let local_ext: Vec<BranchExtEntry> = scope.local_ext.iter().map(|entry| {
            let keys = entry.keys.iter().map(|k| match *k {
                crate::meta::discr::Key::Star => BranchDiscrKey::Star,
                crate::meta::discr::Key::Other => BranchDiscrKey::Other,
                crate::meta::discr::Key::Arrow => BranchDiscrKey::Arrow,
                crate::meta::discr::Key::Lit(v) => BranchDiscrKey::Lit(v),
                crate::meta::discr::Key::BigLit(i) => BranchDiscrKey::BigLit(i),
                crate::meta::discr::Key::Str(n) => BranchDiscrKey::Str(name(n)),
                crate::meta::discr::Key::Const(n, a) => BranchDiscrKey::Const(name(n), a),
                crate::meta::discr::Key::FVar(id, a) => BranchDiscrKey::FVar(id, a),
                crate::meta::discr::Key::Proj(n, i, a) => BranchDiscrKey::Proj(name(n), i, a),
            }).collect();
            BranchExtEntry {
                name: name(entry.name),
                prio: entry.prio,
                keys,
                scope: entry.scope.map(&mut name),
            }
        }).collect();
        let ext_erasures: Vec<(u32, bool)> = scope.ext_erasures.iter().map(|&(n, b)| (name(n), b)).collect();
        let simproc_erasures: Vec<(u32, bool)> = scope.simproc_erasures.iter().map(|&(n, b)| (name(n), b)).collect();
        fn cap_pat(p: &super::syntax_cmds::native_macro::Pat, name: &mut impl FnMut(Name) -> u32) -> BranchPat {
            use super::syntax_cmds::native_macro::Pat;
            match p {
                Pat::Any(x) => BranchPat::Any(x.map(&mut *name)),
                Pat::Kinds(ks, x) => BranchPat::Kinds(ks.iter().copied().map(&mut *name).collect(), x.map(&mut *name)),
                Pat::Node(k, ps) => BranchPat::Node(name(*k), ps.iter().map(|c| cap_pat(c, name)).collect()),
                Pat::Null(ps) => BranchPat::Null(ps.iter().map(|c| cap_pat(c, name)).collect()),
                Pat::Ident(n) => BranchPat::Ident(name(*n)),
                Pat::Lit(k, s) => BranchPat::Lit(name(*k), s.to_string()),
            }
        }
        fn cap_tmpl(t: &super::syntax_cmds::native_macro::Tmpl, name: &mut impl FnMut(Name) -> u32) -> BranchTmpl {
            use super::syntax_cmds::native_macro::Tmpl;
            match t {
                Tmpl::Atom(s) => BranchTmpl::Atom(s.to_string()),
                Tmpl::Ident(n, pres, hyg) => BranchTmpl::Ident(
                    name(*n),
                    pres.iter().map(|p| match p {
                        crate::syntax::Pre::Namespace(ns) => BranchPre::Namespace(name(*ns)),
                        crate::syntax::Pre::Decl(d, fs) => BranchPre::Decl(name(*d), fs.iter().map(|f| f.to_string()).collect()),
                    }).collect(),
                    *hyg,
                ),
                Tmpl::Node(k, ts) => BranchTmpl::Node(name(*k), ts.iter().map(|c| cap_tmpl(c, name)).collect()),
                Tmpl::Var(v, idn) => BranchTmpl::Var(name(*v), idn.map(|i| (name(i.kind), name(i.null)))),
            }
        }
        let local_macros: Vec<(u64, BranchNativeMacro)> = scope.local_macros.iter().map(|(id, m)| {
            let bm = BranchNativeMacro {
                decl: name(m.decl),
                kind: name(m.kind),
                alts: m.alts.iter().map(|(p, t)| (cap_pat(p, &mut name), cap_tmpl(t, &mut name))).collect(),
            };
            (*id, bm)
        }).collect();
        let var_decls = scope.var_decls.iter().map(syntax).collect();
        let var_uids = scope.var_uids.iter().copied().map(&mut name).collect();
        let vars = scope
            .vars
            .iter()
            .map(|var| BranchVar {
                name: name(var.name),
                uid: name(var.uid),
                bi: var.bi,
                ty: syntax(&var.ty),
                anonymous: var.anonymous,
                tactic: var.tactic.as_ref().map(|(i, tac)| (*i, syntax(tac))),
            })
            .collect();
        Ok(Self {
            terms: BranchTerms::capture(st, &roots),
            registrations,
            native_options: m.opts,
            ns,
            opens,
            univs,
            includes,
            omits,
            active,
            instance_scope,
            hint_scope,
            red_scope,
            local_ext,
            ext_erasures,
            simproc_erasures,
            local_macros,
            simp_depth: scope.simp_depth,
            expose: scope.expose,
            meta: scope.meta,
            noncomputable: scope.noncomputable,
            public: scope.public,
            var_decls,
            var_uids,
            vars,
        })
    }

    pub(super) fn replay(
        self,
        m: &mut crate::meta::Meta,
        options: super::lean_meta::ScopeOptions,
    ) -> Scope {
        self.replay_checked(m, options, true)
    }

    pub(super) fn replay_for_lint(
        self,
        m: &mut crate::meta::Meta,
        options: super::lean_meta::ScopeOptions,
    ) -> Scope {
        self.replay_checked(m, options, false)
    }

    fn replay_checked(
        self,
        m: &mut crate::meta::Meta,
        options: super::lean_meta::ScopeOptions,
        exact: bool,
    ) -> Scope {
        // The worker resets between jobs before the new command scope is installed.
        // Its native options must match the captured Lean reader for this command.
        m.opts = self.native_options;
        let actual = (
            m.registered_instances_len(),
            m.info.unification_hints.entries.len(),
            m.info.red.extra_len(),
        );
        if exact {
            assert_eq!(
                actual,
                self.registrations,
                "proof worker registration prefixes must match the signature",
            );
        } else {
            assert!(
                actual.0 >= self.registrations.0
                    && actual.1 >= self.registrations.1
                    && actual.2 >= self.registrations.2,
                "linter worker registration prefixes must be at least the command snapshot: actual={actual:?} expected={:?}",
                self.registrations,
            );
        }
        let st = &mut m.st;
        let names = self.terms.replay(st).names;
        let at = |i: u32| names[i as usize];
        Scope {
            ns: at(self.ns),
            opens: Rc::new(
                self.opens
                    .into_iter()
                    .map(|entry| match entry {
                        BranchOpenDecl::Simple(n, except) => {
                            OpenDecl::Simple(at(n), except.into_iter().map(at).collect())
                        }
                        BranchOpenDecl::Explicit(n, rename) => {
                            OpenDecl::Explicit(at(n), at(rename))
                        }
                    })
                    .collect(),
            ),
            univs: self.univs.into_iter().map(at).collect(),
            includes: self.includes.into_iter().map(at).collect(),
            omits: self.omits.into_iter().map(at).collect(),
            active: super::local_entries::LocalEntries::of_module(
                self.active.into_iter().map(at).collect(),
            ),
            instance_scope: super::local_entries::LocalEntries::of_module(
                self.instance_scope
                    .into_iter()
                    .map(|(after, action)| crate::info::InstanceScopeEvent {
                        after,
                        action: match action {
                            BranchInstanceAction::Open(n) => InstanceScopeAction::Open(at(n)),
                            BranchInstanceAction::Local(n, priority) => {
                                InstanceScopeAction::Local(at(n), priority)
                            }
                            BranchInstanceAction::Erase(n) => InstanceScopeAction::Erase(at(n)),
                            BranchInstanceAction::View {
                                leaves,
                                opened,
                                closed,
                                erased,
                                restored,
                            } => InstanceScopeAction::View(std::sync::Arc::new(
                                crate::info::InstanceViewChange {
                                    leaves: leaves
                                        .into_iter()
                                        .map(|(keys, values)| crate::info::InstanceLeafChange {
                                            keys,
                                            values: values
                                                .into_iter()
                                                .map(|(n, priority, path)| (at(n), priority, path))
                                                .collect(),
                                        })
                                        .collect(),
                                    opened: opened.into_iter().map(at).collect(),
                                    closed: closed.into_iter().map(at).collect(),
                                    erased: erased.into_iter().map(at).collect(),
                                    restored: restored.into_iter().map(at).collect(),
                                },
                            )),
                        },
                    })
                    .collect(),
            ),
            unification_hint_scope: super::local_entries::LocalEntries::of_module(
                self.hint_scope
                    .into_iter()
                    .map(|(after, action)| crate::info::UnificationHintScope {
                        after,
                        action: match action {
                            BranchHintAction::Open(n) => UnificationHintAction::Open(at(n)),
                            BranchHintAction::View { entries, active } => {
                                UnificationHintAction::View(std::sync::Arc::new(
                                    crate::info::UnificationHintView {
                                        entries: entries
                                            .into_iter()
                                            .map(|(n, keys)| (at(n), keys))
                                            .collect(),
                                        active: active.into_iter().map(at).collect(),
                                    },
                                ))
                            }
                        },
                    })
                    .collect(),
            ),
            red_scope: super::local_entries::LocalEntries::of_module(
                self.red_scope
                    .into_iter()
                    .map(|(after, change)| crate::info::RedScopeEvent {
                        after,
                        change: match change {
                            BranchRedChange::Open(n) => crate::info::RedScopeChange::Open(at(n)),
                            BranchRedChange::Local(n, red) => {
                                crate::info::RedScopeChange::Local(at(n), red)
                            }
                        },
                    })
                    .collect(),
            ),
            local_ext: super::local_entries::LocalEntries::of_module(
                self.local_ext.into_iter().map(|e| crate::info::ExtEntry {
                    name: at(e.name),
                    prio: e.prio,
                    keys: e.keys.into_iter().map(|k| match k {
                        BranchDiscrKey::Star => crate::meta::discr::Key::Star,
                        BranchDiscrKey::Other => crate::meta::discr::Key::Other,
                        BranchDiscrKey::Arrow => crate::meta::discr::Key::Arrow,
                        BranchDiscrKey::Lit(v) => crate::meta::discr::Key::Lit(v),
                        BranchDiscrKey::BigLit(i) => crate::meta::discr::Key::BigLit(i),
                        BranchDiscrKey::Str(n) => crate::meta::discr::Key::Str(at(n)),
                        BranchDiscrKey::Const(n, a) => crate::meta::discr::Key::Const(at(n), a),
                        BranchDiscrKey::FVar(id, a) => crate::meta::discr::Key::FVar(id, a),
                        BranchDiscrKey::Proj(n, i, a) => crate::meta::discr::Key::Proj(at(n), i, a),
                    }).collect(),
                    scope: e.scope.map(&at),
                }).collect(),
            ),
            ext_erasures: super::local_entries::LocalEntries::of_module(
                self.ext_erasures.into_iter().map(|(n, b)| (at(n), b)).collect(),
            ),
            simproc_erasures: super::local_entries::LocalEntries::of_module(
                self.simproc_erasures.into_iter().map(|(n, b)| (at(n), b)).collect(),
            ),
            local_macros: {
                fn rep_pat(p: BranchPat, at: &impl Fn(u32) -> Name) -> super::syntax_cmds::native_macro::Pat {
                    use super::syntax_cmds::native_macro::Pat;
                    match p {
                        BranchPat::Any(x) => Pat::Any(x.map(at)),
                        BranchPat::Kinds(ks, x) => Pat::Kinds(ks.into_iter().map(at).collect(), x.map(at)),
                        BranchPat::Node(k, ps) => Pat::Node(at(k), ps.into_iter().map(|c| rep_pat(c, at)).collect()),
                        BranchPat::Null(ps) => Pat::Null(ps.into_iter().map(|c| rep_pat(c, at)).collect()),
                        BranchPat::Ident(n) => Pat::Ident(at(n)),
                        BranchPat::Lit(k, s) => Pat::Lit(at(k), Rc::from(s)),
                    }
                }
                fn rep_tmpl(t: BranchTmpl, at: &impl Fn(u32) -> Name) -> super::syntax_cmds::native_macro::Tmpl {
                    use super::syntax_cmds::native_macro::{IdentNode, Tmpl};
                    match t {
                        BranchTmpl::Atom(s) => Tmpl::Atom(Rc::from(s)),
                        BranchTmpl::Ident(n, pres, hyg) => Tmpl::Ident(
                            at(n),
                            pres.into_iter().map(|p| match p {
                                BranchPre::Namespace(ns) => crate::syntax::Pre::Namespace(at(ns)),
                                BranchPre::Decl(d, fs) => crate::syntax::Pre::Decl(at(d), fs.into_iter().map(Rc::from).collect()),
                            }).collect(),
                            hyg,
                        ),
                        BranchTmpl::Node(k, ts) => Tmpl::Node(at(k), ts.into_iter().map(|c| rep_tmpl(c, at)).collect()),
                        BranchTmpl::Var(v, idn) => Tmpl::Var(at(v), idn.map(|(k, n)| IdentNode { kind: at(k), null: at(n) })),
                    }
                }
                super::local_entries::LocalEntries::of_module(
                    self.local_macros.into_iter().map(|(id, m)| {
                        (id, Rc::new(super::syntax_cmds::native_macro::NativeMacro {
                            decl: at(m.decl),
                            kind: at(m.kind),
                            alts: m.alts.into_iter().map(|(p, t)| (rep_pat(p, &at), rep_tmpl(t, &at))).collect(),
                        }))
                    }).collect(),
                )
            },
            simp_depth: self.simp_depth,
            expose: self.expose,
            meta: self.meta,
            noncomputable: self.noncomputable,
            public: self.public,
            var_decls: self.var_decls.into_iter().map(|s| s.replay(st)).collect(),
            var_uids: self.var_uids.into_iter().map(at).collect(),
            vars: self
                .vars
                .into_iter()
                .map(|var| super::decl::Var {
                    name: at(var.name),
                    uid: at(var.uid),
                    bi: var.bi,
                    ty: var.ty.replay(st),
                    anonymous: var.anonymous,
                    tactic: var.tactic.map(|(i, tac)| (i, tac.replay(st))),
                })
                .collect(),
            options,
            ..Scope::default()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::decl::Var;
    use crate::expr::BI;

    #[test]
    fn native_scope_crosses_a_store() {
        fn assert_send<T: Send>() {}
        assert_send::<BranchNativeScope>();
        assert_send::<BranchExtensionScope>();
        let mut source = Store::empty();
        let ns = source.names.of("Proof.Scope");
        let opened = source.names.of("Std.Data");
        let var = source.names.of("x");
        let mut scope = Scope {
            ns,
            opens: Rc::new(vec![OpenDecl::Simple(opened, vec![var])]),
            univs: vec![source.names.of("u")],
            includes: vec![var],
            active: super::super::local_entries::LocalEntries::of_module(vec![opened]),
            instance_scope: super::super::local_entries::LocalEntries::of_module(vec![
                crate::info::InstanceScopeEvent {
                    after: 0,
                    action: InstanceScopeAction::Open(opened),
                },
            ]),
            unification_hint_scope: super::super::local_entries::LocalEntries::of_module(vec![
                crate::info::UnificationHintScope {
                    after: 0,
                    action: UnificationHintAction::Open(opened),
                },
            ]),
            red_scope: super::super::local_entries::LocalEntries::of_module(vec![
                crate::info::RedScopeEvent {
                    after: 0,
                    change: crate::info::RedScopeChange::Open(opened),
                },
            ]),
            expose: true,
            public: true,
            var_decls: vec![Syntax::ident(var)],
            var_uids: vec![var],
            vars: vec![Var {
                name: var,
                uid: var,
                bi: BI::Default,
                ty: Syntax::ident(var),
                anonymous: false,
                tactic: None,
            }],
            ..Scope::default()
        };
        scope.local_ext.push(
            crate::info::ExtEntry {
                name: var,
                prio: 0,
                keys: Vec::new(),
                scope: None,
            },
            crate::record::MODULE_LAYER,
        );
        let mut source_meta = crate::meta::Meta::new(source, crate::env::Env::new(Vec::new()), crate::info::Info::default());
        source_meta.opts.simprocs = false;
        let packet =
            BranchNativeScope::capture(&scope, &source_meta, &std::sync::Arc::from("")).unwrap();
        let mut worker = Store::empty();
        worker.names.of("unrelated");
        let mut worker_meta = crate::meta::Meta::new(worker, crate::env::Env::new(Vec::new()), crate::info::Info::default());
        let replayed = packet.replay(&mut worker_meta, Default::default());
        assert!(!worker_meta.opts.simprocs);
        assert_eq!(worker_meta.st.names.display(replayed.ns), "Proof.Scope");
        assert_eq!(worker_meta.st.names.display(replayed.univs[0]), "u");
        assert_eq!(worker_meta.st.names.display(replayed.vars[0].name), "x");
        assert!(replayed.expose && replayed.public);
        assert_eq!(replayed.opens.len(), 1);
        assert_eq!(replayed.local_ext.len(), 1);
        assert_eq!(worker_meta.st.names.display(replayed.local_ext[0].name), "x");
        assert!(
            matches!(replayed.instance_scope[0].action, InstanceScopeAction::Open(n) if worker_meta.st.names.display(n) == "Std.Data")
        );
        assert!(
            matches!(replayed.unification_hint_scope[0].action, UnificationHintAction::Open(n) if worker_meta.st.names.display(n) == "Std.Data")
        );
        assert!(
            matches!(replayed.red_scope[0].change, crate::info::RedScopeChange::Open(n) if worker_meta.st.names.display(n) == "Std.Data")
        );

        let ops = [
            ScopeOp::Push,
            ScopeOp::Activate(opened),
            ScopeOp::DelimitsLocal(2),
            ScopeOp::Pop,
        ];
        let packet = BranchExtensionScope::capture(&source_meta.st, &ops);
        let replayed = packet.replay_ref(&mut worker_meta.st);
        assert!(
            matches!(replayed.as_slice(), [ScopeOp::Push, ScopeOp::Activate(n), ScopeOp::DelimitsLocal(2), ScopeOp::Pop]
            if worker_meta.st.names.display(*n) == "Std.Data")
        );
    }
}
