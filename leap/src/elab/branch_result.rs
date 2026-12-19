//! An elaborated declaration transported back to the command thread.
#![forbid(unsafe_code)]
use super::Elab;
use crate::branch_terms::{BranchTerms, TermRoots};
use crate::core::Core;
use crate::env::{Block, Store};
use crate::modules::Exported;
use crate::name::Name;
use crate::record::Record;

/// Changes to the async constant map since the last worker step. The two
/// indices are independent: a realization can be in several branches, and
/// replaying those branches in key order would choose the wrong owner.
pub(super) struct BranchTheorems {
    names: BranchTerms,
    next: u32,
    members: Vec<(u32, Option<(u32, Vec<u32>)>)>,
    owners: Vec<(u32, Option<u32>)>,
    writes: Vec<(u32, Option<super::lean_meta::BranchWrites>)>,
}

impl BranchTheorems {
    pub(super) fn capture(st: &Store, before: &super::TheoremBranches, after: &super::TheoremBranches) -> Self {
        fn changes<'a, T: PartialEq>(
            before: &'a im::OrdMap<Name, T>, after: &'a im::OrdMap<Name, T>,
        ) -> impl Iterator<Item = (Name, Option<&'a T>)> {
            use im::ordmap::DiffItem::*;
            before.diff(after).map(|change| match change {
                Add(&k, v) | Update { new: (&k, v), .. } => (k, Some(v)),
                Remove(&k, _) => (k, None),
            })
        }
        let mut roots = TermRoots { names: Vec::new(), levels: Vec::new(), exprs: Vec::new() };
        let mut name = |n: Name| {
            let i = roots.names.len() as u32;
            roots.names.push(n);
            i
        };
        let members = changes(&before.members, &after.members).map(|(key, group)| {
            (name(key), group.map(|made| (made.position, made.members.iter().copied().map(&mut name).collect())))
        }).collect();
        let owners = changes(&before.owners, &after.owners).map(|(n, owner)| {
            (name(n), owner.copied().map(&mut name))
        }).collect();
        let writes = changes(&before.writes, &after.writes).map(|(n, writes)| {
            (name(n), writes.cloned())
        }).collect();
        Self { names: BranchTerms::capture(st, &roots), next: after.next, members, owners, writes }
    }

    pub(super) fn install(&self, st: &mut Store, branches: &mut super::TheoremBranches) {
        let names = self.names.replay_ref(st).names;
        let at = |i: u32| names[i as usize];
        branches.next = self.next;
        for (key, group) in &self.members {
            let key = at(*key);
            if let Some((position, made)) = group {
                branches.members.insert(key, super::TheoremBranch {
                    position: *position, members: made.iter().copied().map(at).collect(),
                });
            } else {
                branches.members.remove(&key);
            }
        }
        for (n, writes) in &self.writes {
            if let Some(writes) = writes {
                branches.writes.insert(at(*n), writes.clone());
            } else {
                branches.writes.remove(&at(*n));
            }
        }
        for &(n, owner) in &self.owners {
            if let Some(owner) = owner {
                branches.owners.insert(at(n), at(owner));
            } else {
                branches.owners.remove(&at(n));
            }
        }
    }
}

struct BranchRealizationOwner {
    installed: bool,
    owner: u32,
    owner_installed: bool,
    key: Option<u32>,
}

/// A command's native realization view, in the receiving store's names.
/// Both the body and its linter can observe adoptions and restorations
/// that leave the number of constants and records unchanged.
struct BranchRealizationMemo {
    names: BranchTerms,
    entries: Vec<(u32, Vec<u32>, Vec<(bool, serde_json::Value)>)>,
    realized: Vec<u32>,
    enabled: Vec<(u32, super::RealizationSite)>,
    next_order: u32,
    async_realized: Vec<u32>,
    branch_realized: Vec<u32>,
    dropped: Vec<u32>,
    branch_only: Vec<u32>,
    private: Vec<u32>,
    branch_decls: Vec<u32>,
    superseded: Vec<u32>,
    unsafe_cliques: Vec<u32>,
    replayed: Vec<u32>,
    realized_for: Vec<(u32, Vec<BranchRealizationOwner>)>,
    realizations_of: Vec<(u32, Vec<u32>)>,
    realizations_off: Vec<(u32, Vec<u32>)>,
    realization_barriers: Vec<Vec<u32>>,
}

impl BranchRealizationMemo {
    fn capture(e: &Elab<crate::meta::Meta>) -> Self {
        let mut roots = TermRoots { names: Vec::new(), levels: Vec::new(), exprs: Vec::new() };
        let mut name = |n: Name| {
            let index = roots.names.len() as u32;
            roots.names.push(n);
            index
        };
        let entries = e.realized_by.iter().map(|(&key, realization)| {
            let records = realization.records.iter().map(|entry| {
                let (installed, record) = match entry {
                    super::RealizationRecord::Installed(record) => (true, record),
                    super::RealizationRecord::Pending(record) => (false, record),
                };
                (installed, record.to_json(&e.m.st.names))
            }).collect();
            (name(key), realization.consts.iter().copied().map(&mut name).collect(), records)
        }).collect();
        let realized = e.realized_consts.iter().copied().map(&mut name).collect();
        let enabled = e.realizations_enabled.positions.iter().map(|(&n, &v)| (name(n), v)).collect();
        let async_realized = e.async_realized.iter().copied().map(&mut name).collect();
        let branch_realized = e.branch_realized.iter().copied().map(&mut name).collect();
        let dropped = e.dropped_realized.iter().copied().map(&mut name).collect();
        let branch_only = e.branch_only_realized.iter().copied().map(&mut name).collect();
        let private = e.private_realizations.iter().copied().map(&mut name).collect();
        let branch_decls = e.branch_decls.iter().copied().map(&mut name).collect();
        let superseded = e.superseded.iter().copied().map(&mut name).collect();
        let unsafe_cliques = e.unsafe_cliques.iter().copied().map(&mut name).collect();
        let replayed = e.replayed.iter().copied().map(&mut name).collect();
        let realized_for = e.realized_for.iter().map(|(&n, owners)| {
            let mapped = owners.iter().map(|&(inst, owner)| BranchRealizationOwner {
                installed: inst.is_some(), owner: name(owner.name),
                owner_installed: owner.installation.is_some(), key: owner.key.map(&mut name),
            }).collect();
            (name(n), mapped)
        }).collect();
        let realizations_of = e.realizations_of.iter().map(|(&owner, owned)|
            (name(owner), owned.iter().copied().map(&mut name).collect())).collect();
        let realizations_off = e.realizations_off.iter().map(|(&decl, off)|
            (name(decl), off.iter().copied().map(&mut name).collect())).collect();
        let realization_barriers = e.realization_barriers.iter().map(|bar|
            bar.iter().copied().map(&mut name).collect()).collect();
        Self {
            names: BranchTerms::capture(&e.m.st, &roots), entries, realized, enabled,
            next_order: e.realizations_enabled.next,
            async_realized, branch_realized, dropped, branch_only, private,
            branch_decls, superseded, unsafe_cliques, replayed,
            realized_for, realizations_of, realizations_off, realization_barriers,
        }
    }

    fn install(self, e: &mut Elab<crate::meta::Meta>) -> Result<(), String> {
        assert!(e.realized_by.is_empty() && e.realized_consts.is_empty(), "proof worker needs a fresh realization memo");
        let names = self.names.replay_ref(&mut e.m.st).names;
        let at = |i: u32| names[i as usize];
        for (key, consts, records) in &self.entries {
            let records = records.iter().map(|(installed, value)| {
                Record::from_value(&mut e.m.st.names, value).map(|record| {
                    if *installed { super::RealizationRecord::Installed(record) }
                    else { super::RealizationRecord::Pending(record) }
                })
            }).collect::<Result<Vec<_>, _>>()?;
            e.realized_by.insert(at(*key), super::Realization {
                consts: consts.iter().copied().map(at).collect(), records: records.into(),
            });
        }
        e.realized_consts.extend(self.realized.iter().copied().map(at));
        e.realizations_enabled.next = self.next_order;
        for (n, v) in self.enabled { e.realizations_enabled.install(at(n), v); }
        e.async_realized.extend(self.async_realized.iter().copied().map(at));
        e.branch_realized.extend(self.branch_realized.iter().copied().map(at));
        e.dropped_realized.extend(self.dropped.iter().copied().map(at));
        e.branch_only_realized.extend(self.branch_only.iter().copied().map(at));
        e.private_realizations.extend(self.private.iter().copied().map(at));
        e.branch_decls.extend(self.branch_decls.iter().copied().map(at));
        e.superseded.extend(self.superseded.iter().copied().map(at));
        e.unsafe_cliques.extend(self.unsafe_cliques.iter().copied().map(at));
        e.replayed.extend(self.replayed.iter().copied().map(at));
        for (n_idx, owners) in &self.realized_for {
            let n = at(*n_idx);
            let mapped = owners.iter().map(|o| {
                let name = at(o.owner);
                let inst = o.installed.then(|| e.m.env.index_of(n)).flatten();
                let installation = o.owner_installed.then(|| e.m.branch_installation(name)).flatten();
                (inst, super::RealizationOwner { name, installation, key: o.key.map(at) })
            }).collect();
            e.realized_for.insert(n, mapped);
        }
        e.realization_owners_generation += 1;
        for (owner_idx, owned) in &self.realizations_of {
            e.realizations_of.insert(at(*owner_idx), owned.iter().copied().map(at).collect());
        }
        for (decl_idx, off) in &self.realizations_off {
            e.realizations_off.insert(at(*decl_idx), std::rc::Rc::new(off.iter().copied().map(at).collect()));
        }
        for bar in &self.realization_barriers {
            e.realization_barriers.push(std::rc::Rc::new(bar.iter().copied().map(at).collect()));
        }
        Ok(())
    }
}

enum BranchBlock {
    Alone,
    Mutual(Vec<u32>),
}

#[derive(Debug)]
struct BranchWfEqn {
    key: u32,
    lparams: Vec<u32>,
    ty: u32,
    value: u32,
    decl_names: Vec<u32>,
    non_rec: u32,
    num_fixed: u32,
    perms: Vec<Vec<Option<u32>>>,
    rev_deps: Vec<Vec<Vec<u32>>>,
    module: u32,
}

#[derive(Debug)]
struct BranchStructuralEqn {
    key: u32,
    lparams: Vec<u32>,
    ty: u32,
    value: u32,
    decl_names: Vec<u32>,
    rec_arg_pos: u32,
    num_fixed: u32,
    perms: Vec<Vec<Option<u32>>>,
    rev_deps: Vec<Vec<Vec<u32>>>,
    module: u32,
}

enum BranchMatcherKind {
    Matcher(bool),
    SparseCasesOn(bool),
    Replay,
}

/// The histories kept by the elaborator outside a frozen native environment.
/// Keep just their endpoints until a proof actually needs this prefix.
pub(super) struct ModulePrefix {
    constants: usize,
    records: usize,
    docs: usize,
    matchers: usize,
    lemmas: usize,
    equation_views: usize,
    equation_names: usize,
    owners: im::HashMap<Name, Name>,
    rec_eqns: usize,
}

impl ModulePrefix {
    pub(super) fn at<C: Core>(e: &Elab<C>) -> Self {
        Self {
            constants: e.m.env().len(),
            records: e.module_records.len(),
            docs: e.proof_docs.len(),
            matchers: e.module_matchers.len(),
            lemmas: e.module_aux_lemmas.len(),
            equation_views: e.equation_views.views.len(),
            equation_names: e.equation_views.enabled.len(),
            owners: e.eqn_thm_owner.clone(),
            rec_eqns: e.rec_eqn_infos.len(),
        }
    }
}

/// Command-thread watermarks for O(delta) permanent module step capture.
#[derive(Default)]
pub(super) struct BranchModuleWatermark {
    pub(super) proofs: crate::env::proof::ProofArchive,
    next_env_idx: usize,
    module_records: usize,
    proof_docs: usize,
    simp_len: usize,
    equation_views: usize,
    equation_names: usize,
    module_matchers: usize,
    module_aux_lemmas: usize,
    adoption_version: Option<crate::modules::AdoptionVersion>,
    adoptions: rustc_hash::FxHashMap<usize, (Exported, Option<crate::expr::Expr>)>,
    seen_eqn_owners: rustc_hash::FxHashSet<Name>,
    seen_wf: rustc_hash::FxHashSet<Name>,
    seen_structural: rustc_hash::FxHashSet<Name>,
    seen_thms: rustc_hash::FxHashMap<Name, (crate::expr::Expr, Exported, bool, usize)>,
    wf_id: Option<(crate::shared::Identity<rustc_hash::FxHashMap<Name, crate::env::WfEqnInfo>>, usize)>,
    structural_id: Option<(crate::shared::Identity<rustc_hash::FxHashMap<Name, crate::env::StructuralEqnInfo>>, usize)>,
    rec_eqn_infos_len: usize,
    recursion_json: Option<serde_json::Value>,
}

/// Pending watermark updates committed only after the full step capture succeeds.
pub(super) struct BranchModuleWatermarkUpdate {
    next_env_idx: usize,
    module_records: usize,
    proof_docs: usize,
    simp_len: usize,
    equation_views: usize,
    equation_names: usize,
    module_matchers: usize,
    module_aux_lemmas: usize,
    adoption_version: crate::modules::AdoptionVersion,
    adoptions: Vec<(usize, (Exported, Option<crate::expr::Expr>))>,
    new_eqn_owners: Vec<Name>,
    new_wf: Vec<Name>,
    new_structural: Vec<Name>,
    new_thms: Vec<(Name, (crate::expr::Expr, Exported, bool, usize))>,
    wf_id: Option<(crate::shared::Identity<rustc_hash::FxHashMap<Name, crate::env::WfEqnInfo>>, usize)>,
    structural_id: Option<(crate::shared::Identity<rustc_hash::FxHashMap<Name, crate::env::StructuralEqnInfo>>, usize)>,
    rec_eqn_infos_len: usize,
    new_recursion: Option<serde_json::Value>,
}

impl BranchModuleWatermark {
    pub(super) fn apply(&mut self, u: BranchModuleWatermarkUpdate) {
        self.next_env_idx = u.next_env_idx;
        self.module_records = u.module_records;
        self.proof_docs = u.proof_docs;
        self.simp_len = u.simp_len;
        self.equation_views = u.equation_views;
        self.equation_names = u.equation_names;
        self.module_matchers = u.module_matchers;
        self.module_aux_lemmas = u.module_aux_lemmas;
        self.adoption_version = Some(u.adoption_version);
        self.adoptions.extend(u.adoptions);
        self.seen_eqn_owners.extend(u.new_eqn_owners);
        self.seen_wf.extend(u.new_wf);
        self.seen_structural.extend(u.new_structural);
        self.seen_thms.extend(u.new_thms);
        self.wf_id = u.wf_id;
        self.structural_id = u.structural_id;
        self.rec_eqn_infos_len = u.rec_eqn_infos_len;
        if let Some(rec) = u.new_recursion {
            self.recursion_json = Some(rec);
        }
    }
}


enum BranchConstBlock {
    Alone,
    Mutual(Vec<u32>),
}

enum BranchProof {
    Transient(u32),
    Local(crate::env::proof::ProofValue),
}

enum BranchConstKind {
    Axiom,
    Def { value: u32, hints: crate::env::Hints, all: BranchConstBlock, partial: bool },
    Thm { value: BranchProof, all: BranchConstBlock },
    Opaque { value: u32, all: BranchConstBlock },
    Quot(u8),
    Induct { nparams: u32, nindices: u32, all: Vec<u32>, ctors: Vec<u32>, is_rec: bool, reflexive: bool, nnested: u32 },
    Ctor { induct: u32, cidx: u32, nparams: u32, nfields: u32 },
    Rec { all: Vec<u32>, nparams: u32, nindices: u32, nmotives: u32, nminors: u32, rules: Vec<(u32, u32, u32)>, k: bool },
}

struct BranchConstEntry {
    name: u32,
    lparams: Vec<u32>,
    ty: u32,
    kind: BranchConstKind,
    unsafe_: bool,
}

/// Zero-bincode `Send + Sync` constant batch sharing `Arc<SyntaxValue>` across workers.
struct BranchConsts {
    terms: BranchTerms,
    entries: Vec<BranchConstEntry>,
}

impl BranchConsts {
    fn empty() -> Self {
        Self {
            terms: BranchTerms::capture(&Store::empty(), &TermRoots { names: Vec::new(), levels: Vec::new(), exprs: Vec::new() }),
            entries: Vec::new(),
        }
    }

    fn capture(st: &Store, cs: &[crate::env::Const]) -> Self {
        if cs.is_empty() {
            return Self::empty();
        }
        let mut roots = TermRoots { names: Vec::new(), levels: Vec::new(), exprs: Vec::new() };
        let mut add_name = |n: Name| { let i = roots.names.len() as u32; roots.names.push(n); i };
        let mut add_expr = |e: crate::expr::Expr| { let i = roots.exprs.len() as u32; roots.exprs.push(e); i };
        let add_block = |b: &crate::env::Block, add_n: &mut dyn FnMut(Name) -> u32| match b {
            crate::env::Block::Alone => BranchConstBlock::Alone,
            crate::env::Block::Mutual(ns) => BranchConstBlock::Mutual(ns.iter().copied().map(add_n).collect()),
        };
        let mut entries = Vec::with_capacity(cs.len());
        for c in cs {
            let name = add_name(c.name);
            let lparams = c.lparams.iter().copied().map(&mut add_name).collect();
            let ty = add_expr(c.ty);
            let kind = match &c.kind {
                crate::env::Kind::Axiom => BranchConstKind::Axiom,
                crate::env::Kind::Def { value, hints, all, partial } => BranchConstKind::Def {
                    value: add_expr(*value),
                    hints: *hints,
                    all: add_block(all, &mut add_name),
                    partial: *partial,
                },
                crate::env::Kind::Thm { value, all } => BranchConstKind::Thm {
                    value: match value.local_proof() {
                        Some(body) => BranchProof::Local(body.clone()),
                        None => BranchProof::Transient(add_expr(value.expect_ready())),
                    },
                    all: add_block(all, &mut add_name),
                },
                crate::env::Kind::Opaque { value, all } => BranchConstKind::Opaque {
                    value: add_expr(*value),
                    all: add_block(all, &mut add_name),
                },
                crate::env::Kind::Quot(q) => BranchConstKind::Quot(*q),
                crate::env::Kind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested } => BranchConstKind::Induct {
                    nparams: *nparams,
                    nindices: *nindices,
                    all: all.iter().copied().map(&mut add_name).collect(),
                    ctors: ctors.iter().copied().map(&mut add_name).collect(),
                    is_rec: *is_rec,
                    reflexive: *reflexive,
                    nnested: *nnested,
                },
                crate::env::Kind::Ctor { induct, cidx, nparams, nfields } => BranchConstKind::Ctor {
                    induct: add_name(*induct),
                    cidx: *cidx,
                    nparams: *nparams,
                    nfields: *nfields,
                },
                crate::env::Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => BranchConstKind::Rec {
                    all: all.iter().copied().map(&mut add_name).collect(),
                    nparams: *nparams,
                    nindices: *nindices,
                    nmotives: *nmotives,
                    nminors: *nminors,
                    rules: rules.iter().map(|r| (add_name(r.ctor), r.nfields, add_expr(r.rhs))).collect(),
                    k: *k,
                },
            };
            entries.push(BranchConstEntry { name, lparams, ty, kind, unsafe_: c.unsafe_ });
        }
        Self { terms: BranchTerms::capture(st, &roots), entries }
    }

    fn replay_ref(&self, st: &mut Store) -> Vec<crate::env::Const> {
        if self.entries.is_empty() {
            return Vec::new();
        }
        let roots = self.terms.replay_ref(st);
        let nm = |i: u32| roots.names[i as usize];
        let ex = |i: u32| roots.exprs[i as usize];
        let blk = |b: &BranchConstBlock| match b {
            BranchConstBlock::Alone => crate::env::Block::Alone,
            BranchConstBlock::Mutual(ns) => crate::env::Block::Mutual(ns.iter().copied().map(nm).collect()),
        };
        self.entries.iter().map(|e| {
            let kind = match &e.kind {
                BranchConstKind::Axiom => crate::env::Kind::Axiom,
                BranchConstKind::Def { value, hints, all, partial } => crate::env::Kind::Def {
                    value: ex(*value),
                    hints: *hints,
                    all: blk(all),
                    partial: *partial,
                },
                BranchConstKind::Thm { value, all } => crate::env::Kind::Thm {
                    value: match value {
                        BranchProof::Transient(v) => ex(*v).into(),
                        BranchProof::Local(proof) => crate::env::LazyExpr::local(proof.clone()),
                    },
                    all: blk(all),
                },
                BranchConstKind::Opaque { value, all } => crate::env::Kind::Opaque {
                    value: ex(*value),
                    all: blk(all),
                },
                BranchConstKind::Quot(q) => crate::env::Kind::Quot(*q),
                BranchConstKind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested } => crate::env::Kind::Induct {
                    nparams: *nparams,
                    nindices: *nindices,
                    all: all.iter().copied().map(nm).collect(),
                    ctors: ctors.iter().copied().map(nm).collect(),
                    is_rec: *is_rec,
                    reflexive: *reflexive,
                    nnested: *nnested,
                },
                BranchConstKind::Ctor { induct, cidx, nparams, nfields } => crate::env::Kind::Ctor {
                    induct: nm(*induct),
                    cidx: *cidx,
                    nparams: *nparams,
                    nfields: *nfields,
                },
                BranchConstKind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => crate::env::Kind::Rec {
                    all: all.iter().copied().map(nm).collect(),
                    nparams: *nparams,
                    nindices: *nindices,
                    nmotives: *nmotives,
                    nminors: *nminors,
                    rules: rules.iter().map(|&(ctor, nfields, rhs)| crate::env::RecRule {
                        ctor: nm(ctor),
                        nfields,
                        rhs: ex(rhs),
                    }).collect(),
                    k: *k,
                },
            };
            crate::env::Const {
                name: nm(e.name),
                lparams: e.lparams.iter().copied().map(nm).collect(),
                ty: ex(e.ty),
                kind,
                unsafe_: e.unsafe_,
            }
        }).collect()
    }
}

/// The entire clique shares its unfolding equation and fixed parameter permutation.
#[derive(Debug)]
struct BranchPartialFixpoint {
    decl_names: Vec<u32>,
    non_rec: u32,
    perms: super::predef::fixed_params::FixedParamPerms,
    types: Vec<super::predef::partial_fixpoint::FixpointType>,
    fun_types: Vec<u32>,
    values: Vec<u32>,
    lparams: Vec<u32>,
    fix_eq: Option<u32>,
}

/// Recursion records refer to cleaned pre-definitions held outside the
/// constant table. Both directions of a proof transfer use the same roots.
#[derive(Debug)]
struct EquationEntries {
    wf_eqns: Vec<BranchWfEqn>,
    structural_eqns: Vec<BranchStructuralEqn>,
    partial_eqns: Vec<BranchPartialFixpoint>,
}

impl EquationEntries {
    fn capture(
        e: &Elab<crate::meta::Meta>, eqn_roots: &mut TermRoots,
        wf: &[Name], structural: &[Name], partial: impl Iterator<Item = Name>,
    ) -> Self {
        let mut add_name = |n: Name| { let i = eqn_roots.names.len() as u32; eqn_roots.names.push(n); i };
        let mut add_expr = |x: crate::expr::Expr| { let i = eqn_roots.exprs.len() as u32; eqn_roots.exprs.push(x); i };
        let mut wf_eqns = Vec::with_capacity(wf.len());
        for &k in wf {
            let Some(info) = e.m.env.wf.get(&k) else { continue };
            wf_eqns.push(BranchWfEqn {
                key: add_name(k),
                lparams: info.lparams.iter().copied().map(&mut add_name).collect(),
                ty: add_expr(info.ty),
                value: add_expr(info.value),
                decl_names: info.decl_names.iter().copied().map(&mut add_name).collect(),
                non_rec: add_name(info.non_rec),
                num_fixed: info.num_fixed,
                perms: info.perms.clone(),
                rev_deps: info.rev_deps.clone(),
                module: info.module,
            });
        }
        let mut structural_eqns = Vec::with_capacity(structural.len());
        for &k in structural {
            let Some(info) = e.m.env.structural.get(&k) else { continue };
            structural_eqns.push(BranchStructuralEqn {
                key: add_name(k),
                lparams: info.lparams.iter().copied().map(&mut add_name).collect(),
                ty: add_expr(info.ty),
                value: add_expr(info.value),
                decl_names: info.decl_names.iter().copied().map(&mut add_name).collect(),
                rec_arg_pos: info.rec_arg_pos,
                num_fixed: info.num_fixed,
                perms: info.perms.clone(),
                rev_deps: info.rev_deps.clone(),
                module: info.module,
            });
        }
        let mut partial_eqns = Vec::new();
        for n in partial {
            if let Some(info) = e.pf_eqn_infos.get(&n)
                && info.decl_names.first() == Some(&n)
            {
                partial_eqns.push(BranchPartialFixpoint {
                    decl_names: info.decl_names.iter().copied().map(&mut add_name).collect(),
                    non_rec: add_name(info.non_rec),
                    perms: info.perms.clone(),
                    types: info.types.clone(),
                    fun_types: info.fun_types.iter().copied().map(&mut add_expr).collect(),
                    values: info.values.iter().copied().map(&mut add_expr).collect(),
                    lparams: info.lparams.iter().copied().map(&mut add_name).collect(),
                    fix_eq: info.fix_eq.map(&mut add_name),
                });
            }
        }
        Self { wf_eqns, structural_eqns, partial_eqns }
    }

    fn is_empty(&self) -> bool {
        self.wf_eqns.is_empty() && self.structural_eqns.is_empty() && self.partial_eqns.is_empty()
    }

    fn install(&self, e: &mut Elab<crate::meta::Meta>, eq: &TermRoots) {
        self.restore(eq, &mut e.m.env.wf, &mut e.m.env.structural, &mut e.pf_eqn_infos);
    }

    fn restore(
        &self, eq: &TermRoots,
        wf: &mut crate::shared::Shared<rustc_hash::FxHashMap<Name, crate::env::WfEqnInfo>>,
        structural: &mut crate::shared::Shared<rustc_hash::FxHashMap<Name, crate::env::StructuralEqnInfo>>,
        partial: &mut im::HashMap<Name, std::rc::Rc<super::predef::partial_fixpoint::EqnInfo>>,
    ) {
        let nm = |i: u32| eq.names[i as usize];
        let ex = |i: u32| eq.exprs[i as usize];
        if !self.wf_eqns.is_empty() {
            let wf = &mut **wf;
            for w in &self.wf_eqns {
                wf.insert(nm(w.key), crate::env::WfEqnInfo {
                    lparams: w.lparams.iter().copied().map(nm).collect(),
                    ty: ex(w.ty),
                    value: ex(w.value),
                    decl_names: w.decl_names.iter().copied().map(nm).collect(),
                    non_rec: nm(w.non_rec),
                    num_fixed: w.num_fixed,
                    perms: w.perms.clone(),
                    rev_deps: w.rev_deps.clone(),
                    module: w.module,
                });
            }
        }
        if !self.structural_eqns.is_empty() {
            let st_map = &mut **structural;
            for s_eq in &self.structural_eqns {
                st_map.insert(nm(s_eq.key), crate::env::StructuralEqnInfo {
                    lparams: s_eq.lparams.iter().copied().map(nm).collect(),
                    ty: ex(s_eq.ty),
                    value: ex(s_eq.value),
                    decl_names: s_eq.decl_names.iter().copied().map(nm).collect(),
                    rec_arg_pos: s_eq.rec_arg_pos,
                    num_fixed: s_eq.num_fixed,
                    perms: s_eq.perms.clone(),
                    rev_deps: s_eq.rev_deps.clone(),
                    module: s_eq.module,
                });
            }
        }
        for pf in &self.partial_eqns {
            let info = std::rc::Rc::new(super::predef::partial_fixpoint::EqnInfo {
                decl_names: pf.decl_names.iter().copied().map(nm).collect(),
                non_rec: nm(pf.non_rec),
                perms: pf.perms.clone(),
                types: pf.types.clone(),
                fun_types: pf.fun_types.iter().copied().map(ex).collect(),
                values: pf.values.iter().copied().map(ex).collect(),
                lparams: pf.lparams.iter().copied().map(nm).collect(),
                fix_eq: pf.fix_eq.map(nm),
            });
            for &name in &info.decl_names {
                partial.insert(name, info.clone());
            }
        }
    }
}

/// A proof returns only the equation entries named by its own extension
/// records. Its lifted definitions can still be in the auxiliary overlay.
#[derive(Debug)]
pub(crate) struct ProofEquations {
    entries: EquationEntries,
    terms: BranchTerms,
    recursion: serde_json::Value,
}

/// Local handles for a read of a published branch. A query may run in a
/// saved environment and must not install a sibling's declarations in it.
#[derive(Default)]
pub(super) struct EquationView {
    pub wf: crate::shared::Shared<rustc_hash::FxHashMap<Name, crate::env::WfEqnInfo>>,
    pub structural: crate::shared::Shared<rustc_hash::FxHashMap<Name, crate::env::StructuralEqnInfo>>,
    pub partial: im::HashMap<Name, std::rc::Rc<super::predef::partial_fixpoint::EqnInfo>>,
    pub recursion: im::HashMap<Name, std::sync::Arc<super::predef::fun_ind::RecEqnInfo>>,
}

impl ProofEquations {
    pub(super) fn capture(e: &Elab<crate::meta::Meta>, records: &[Record]) -> Option<std::sync::Arc<Self>> {
        use crate::record::Tag;
        let (mut wf, mut structural, mut partial) = (Vec::new(), Vec::new(), Vec::new());
        for record in records {
            match *record {
                Record::Tag(Tag::WfRec, n) => wf.push(n),
                Record::StructuralRec { name, .. } => structural.push(name),
                Record::Tag(Tag::PartialFixpoint, n) => partial.push(n),
                _ => {}
            }
        }
        if wf.is_empty() && structural.is_empty() && partial.is_empty() { return None; }
        let mut eqn_roots = TermRoots { names: Vec::new(), levels: Vec::new(), exprs: Vec::new() };
        let entries = EquationEntries::capture(e, &mut eqn_roots, &wf, &structural, partial.into_iter());
        let terms = BranchTerms::capture(&e.m.st, &eqn_roots);
        let recursion = e.recursion_json_names(wf.into_iter().chain(structural));
        Some(std::sync::Arc::new(Self { entries, terms, recursion }))
    }

    pub(super) fn view(&self, st: &mut Store) -> EquationView {
        let mut v = EquationView::default();
        self.entries.restore(&self.terms.replay_ref(st), &mut v.wf, &mut v.structural, &mut v.partial);
        super::predef::fun_ind::restore_cliques(&mut st.names, &self.recursion, &mut v.recursion);
        v
    }

    pub(super) fn install(&self, e: &mut Elab<crate::meta::Meta>) {
        let eq = permanent_roots(&self.terms, &mut e.m.st);
        self.entries.install(e, &eq);
        e.restore_recursion(&self.recursion);
    }
}

/// Replay an environment extension whose roots outlive the next declaration reset.
fn permanent_roots(terms: &BranchTerms, st: &mut Store) -> TermRoots {
    let mut roots = terms.replay_ref(st);
    for expr in &mut roots.exprs {
        *expr = st.persist(*expr).expect("the persistent segment is full");
    }
    roots
}

enum BranchSimp {
    Add(serde_json::Value, Option<usize>),
    Erase { set: u32, origins: Vec<(u32, bool)>, depth: usize },
    Leave(usize),
}

/// Strictly monotonic permanent module additions between two checkpoints.
pub(super) struct BranchModuleStep {
    adoptions: Vec<(usize, Exported, Option<u32>)>,
    constants: Option<crate::env::proof::PublishedDeclarations>,
    exports: Vec<(Exported, crate::kernel::worker::CheckLimit)>,
    records: Vec<u8>,
    proof_docs: Vec<std::sync::Arc<crate::elab::lean_meta::Documentation>>,
    native_terms: BranchTerms,
    matcher_kinds: Vec<BranchMatcherKind>,
    aux_flags: Vec<(bool, bool)>,
    eqn_owners: usize,
    recursion: Option<serde_json::Value>,
    eqn_terms: BranchTerms,
    equations: EquationEntries,
    simp: Vec<BranchSimp>,
    equation_views: Vec<crate::info::EquationRedDelta>,
    equation_names: Vec<(u32, usize)>,
}

impl BranchModuleStep {
    pub(super) fn capture_incremental(
        e: &mut Elab<crate::meta::Meta>,
        wm: &BranchModuleWatermark,
    ) -> Result<(Self, BranchModuleWatermarkUpdate), String> {
        Self::capture_prefix(e, wm, &ModulePrefix::at(e))
    }

    pub(super) fn capture_prefix(
        e: &Elab<crate::meta::Meta>,
        wm: &BranchModuleWatermark,
        end: &ModulePrefix,
    ) -> Result<(Self, BranchModuleWatermarkUpdate), String> {
        let m = &e.m;
        let modules = m.modules.as_ref().expect("proof branch outside a module");
        let current = modules.current.expect("proof branch outside a module");
        let env_len = end.constants;
        let imported = m.env().imported_len();
        let start_idx = wm.next_env_idx.max(imported);
        if env_len > m.env().len()
            || end.records > e.module_records.len()
            || end.docs > e.proof_docs.len()
            || end.matchers > e.module_matchers.len()
            || end.lemmas > e.module_aux_lemmas.len()
            || end.equation_views > e.equation_views.views.len()
            || end.equation_names > e.equation_views.enabled.len()
            || env_len < wm.next_env_idx
            || end.records < wm.module_records
            || end.docs < wm.proof_docs
            || end.matchers < wm.module_matchers
            || end.lemmas < wm.module_aux_lemmas
        {
            return Err("proof module state shrank since previous checkpoint".into());
        }
        let mut consts = Vec::new();
        let mut exports = Vec::new();
        // Adopting a realization changes visibility without appending a constant.
        // Its index is in the shared module-entry snapshot on every worker.
        let adoptions = if wm.adoption_version.as_ref().is_some_and(|v| v.matches(modules)) {
            Vec::new()
        } else {
            modules.adopted_by(current).into_iter()
                .map(|(i, form)| (i, (form, modules.adopted_exact_ty(current, i))))
                .filter(|(i, view)| wm.adoptions.get(i) != Some(view))
                .collect()
        };
        let mut new_thms = Vec::new();
        for i in modules.constants_from(current, start_idx) {
            if i < env_len {
                let c = m.env().at(m.st_ref(), i);
                if m.branch_installation(c.name) == Some(i as u32) && m.sees_name_in_view(c.name) {
                    let export = modules.exported_form(current, i).expect("module constant export");
                    // Every later branch observes the same proof through the
                    // header. Inline proofs have an immediately ready source.
                    if let crate::env::Kind::Thm { .. } = &c.kind {
                        let sig = (c.ty, export, c.unsafe_, c.lparams.len());
                        if wm.seen_thms.get(&c.name) == Some(&sig) {
                            continue;
                        }
                        new_thms.push((c.name, sig));
                    }
                    consts.push(c);
                    let limit = m.kernel.as_ref().map(|k| k.pending_limit(i)).unwrap_or_default();
                    exports.push((export, limit));
                }
            }
        }
        let constants = wm.proofs.capture_declarations(&m.st, m.env(), &consts)?;
        // The checked and local dependencies travel with the extension
        // roots, including updates from inline proofs and compiler tasks.
        let mut visible = e.module_records[wm.module_records..end.records].iter()
            .filter(|r| !matches!(r, Record::ExtraModUse { .. }))
            .peekable();
        let records = if visible.peek().is_some() {
            crate::record_bin::encode(&m.st.names, visible)
        } else {
            Vec::new()
        };

        use super::matcher::ModuleMatcherKind;
        let new_matchers = &e.module_matchers[wm.module_matchers..end.matchers];
        let new_aux = &e.module_aux_lemmas[wm.module_aux_lemmas..end.lemmas];
        let mut new_eqn_owner_pairs = Vec::new();
        let mut new_eqn_owners = Vec::new();
        if end.owners.len() != wm.seen_eqn_owners.len() {
            for (&thm, &owner) in &end.owners {
                if !wm.seen_eqn_owners.contains(&thm) {
                    new_eqn_owner_pairs.push((thm, owner));
                    new_eqn_owners.push(thm);
                }
            }
        }
        let native_roots = TermRoots {
            names: new_matchers.iter().map(|entry| entry.name)
                .chain(new_aux.iter().map(|entry| entry.name))
                .chain(new_eqn_owner_pairs.iter().flat_map(|&(t, o)| [t, o]))
                .collect(),
            levels: Vec::new(),
            exprs: new_matchers.iter().filter_map(|entry| match entry.kind {
                ModuleMatcherKind::Matcher(key, _) => Some(key),
                ModuleMatcherKind::SparseCasesOn { .. } | ModuleMatcherKind::Replay => None,
            }).chain(new_aux.iter().map(|entry| entry.ty)).collect(),
        };
        let native_terms = BranchTerms::capture(&m.st, &native_roots);
        let matcher_kinds = new_matchers.iter().map(|entry| match entry.kind {
            ModuleMatcherKind::Matcher(_, compile) => BranchMatcherKind::Matcher(compile),
            ModuleMatcherKind::SparseCasesOn { private } => BranchMatcherKind::SparseCasesOn(private),
            ModuleMatcherKind::Replay => BranchMatcherKind::Replay,
        }).collect();
        let aux_flags = new_aux.iter().map(|entry| (entry.private, entry.defeq)).collect();

        let rec_now = if wm.recursion_json.is_none() || end.rec_eqns != wm.rec_eqn_infos_len {
            let r = e.recursion_json_indices(modules.constants(current));
            if wm.recursion_json.as_ref() == Some(&r) { None } else { Some(r) }
        } else {
            None
        };

        let mut new_wf = Vec::new();
        let wf_same = wm.wf_id.as_ref().is_some_and(|(id, len)| *len == m.env().wf.len() && id.is(&m.env().wf));
        if !wf_same {
            for (&k, info) in m.env().wf.iter() {
                if info.module == current && !wm.seen_wf.contains(&k) {
                    new_wf.push(k);
                }
            }
        }
        let mut new_structural = Vec::new();
        let structural_same = wm.structural_id.as_ref().is_some_and(|(id, len)| *len == m.env().structural.len() && id.is(&m.env().structural));
        if !structural_same {
            for (&k, info) in m.env().structural.iter() {
                if info.module == current && !wm.seen_structural.contains(&k) {
                    new_structural.push(k);
                }
            }
        }
        let mut eqn_roots = TermRoots { names: Vec::new(), levels: Vec::new(), exprs: Vec::new() };
        let equations = EquationEntries::capture(e, &mut eqn_roots, &new_wf, &new_structural, consts.iter().map(|c| c.name));
        let mut add_name = |n: Name| { let i = eqn_roots.names.len() as u32; eqn_roots.names.push(n); i };
        // Global and local operations must be replayed together. An erasure
        // changes precisely the set as it stood at that point in the scope.
        let mut simp = Vec::new();
        let mut simp_len = 0;
        if let Some(log) = &m.info.proof_simp {
            use crate::meta::layers::Take;
            simp_len = log.len();
            if simp_len < wm.simp_len {
                return Err("simp scope history shrank since previous checkpoint".into());
            }
            for i in wm.simp_len..simp_len {
                simp.push(match &log[i] {
                    Take::Entry(r) => BranchSimp::Add(r.to_json(&m.st.names), None),
                    Take::LocalSimp(r, depth) => BranchSimp::Add(r.to_json(&m.st.names), Some(*depth)),
                    Take::EraseSimp { set, origins, depth } => BranchSimp::Erase {
                        set: add_name(*set),
                        origins: origins.iter().map(|&(n, inv)| (add_name(n), inv)).collect(),
                        depth: *depth,
                    },
                    Take::LeaveSimpScope(depth) => BranchSimp::Leave(*depth),
                });
            }
        }
        // The import view is installed by new_file. Each definition uses the
        // reducibility at enableRealizationsForConst, even after scope changes.
        let views = &e.equation_views.views;
        let enabled = &e.equation_views.enabled;
        if end.equation_views < wm.equation_views || end.equation_names < wm.equation_names {
            return Err("equation contexts shrank since previous checkpoint".into());
        }
        let equation_views = (wm.equation_views.max(1)..end.equation_views)
            .map(|i| views[i-1].equation_delta(&views[i], &mut add_name)).collect();
        let equation_names = (wm.equation_names..end.equation_names)
            .filter_map(|i| enabled[i].map(|(n, v)| (add_name(n), v))).collect();
        // An adoption can refer to an imported slot but have an exact
        // type created in the command's own expression arena.
        let adopted = adoptions.iter().map(|&(i, (form, ty))| {
            let root = ty.map(|ty| {
                let j = eqn_roots.exprs.len() as u32;
                eqn_roots.exprs.push(ty);
                j
            });
            (i, form, root)
        }).collect();
        let eqn_terms = BranchTerms::capture(&m.st, &eqn_roots);
        let update = BranchModuleWatermarkUpdate {
            adoption_version: modules.adoption_version(),
            adoptions,
            next_env_idx: env_len,
            module_records: end.records,
            proof_docs: end.docs,
            simp_len,
            equation_views: end.equation_views,
            equation_names: end.equation_names,
            module_matchers: end.matchers,
            module_aux_lemmas: end.lemmas,
            new_eqn_owners,
            new_wf,
            new_structural,
            new_thms,
            wf_id: Some((crate::shared::Shared::identity(&m.env().wf), m.env().wf.len())),
            structural_id: Some((crate::shared::Shared::identity(&m.env().structural), m.env().structural.len())),
            rec_eqn_infos_len: end.rec_eqns,
            new_recursion: rec_now.clone(),
        };
        Ok((Self {
            adoptions: adopted,
            constants,
            exports,
            records,
            proof_docs: e.proof_docs[wm.proof_docs..end.docs].to_vec(),
            native_terms,
            matcher_kinds,
            aux_flags,
            eqn_owners: new_eqn_owner_pairs.len(),
            recursion: rec_now,
            eqn_terms,
            equations,
            simp,
            equation_views,
            equation_names,
        }, update))
    }

    pub(super) fn install_permanent(&self, e: &mut Elab<crate::meta::Meta>) -> Result<(), String> {
        e.proof_docs.extend(self.proof_docs.iter().cloned());
        let has_entries = !self.equations.is_empty() || !self.simp.is_empty()
            || !self.equation_names.is_empty() || !self.equation_views.is_empty();
        let eq = (has_entries || self.adoptions.iter().any(|a| a.2.is_some()))
            .then(|| permanent_roots(&self.eqn_terms, &mut e.m.st));
        if !self.adoptions.is_empty() {
            let modules = e.m.modules.as_mut().expect("proof worker module");
            let current = modules.current.expect("proof worker current module");
            for &(i, export, root) in &self.adoptions {
                let exact = root.map(|j| eq.as_ref().expect("adoption roots").exprs[j as usize]);
                modules.install_proof_adoption(current, i, export, exact);
                e.m.env.point(i);
                e.m.environment_generation += 1;
            }
        }
        if let Some(constants) = &self.constants {
            constants.install(&mut e.m, &self.exports);
        }
        if let Some(eq) = eq {
            let nm = |i: u32| eq.names[i as usize];
            for delta in &self.equation_views {
                let views = &mut e.equation_views.views;
                let next = views.last().expect("module import view").next_equation_view(delta, nm);
                views.push(next);
            }
            for &(n, index) in &self.equation_names {
                e.equation_views.bind(nm(n), index);
            }
            self.equations.install(e, &eq);
            for op in &self.simp {
                match op {
                    BranchSimp::Add(value, depth) => {
                        let record = Record::from_value(&mut e.m.st.names, value)?;
                        if let Some(depth) = depth {
                            e.m.add_local_simp_entry(&record, *depth);
                        } else {
                            e.m.add_held_entry(&record);
                        }
                    }
                    BranchSimp::Erase { set, origins, depth } => {
                        let origins = origins.iter().map(|&(i, inv)| (nm(i), inv)).collect();
                        e.m.erase_simp(nm(*set), origins, *depth);
                    }
                    BranchSimp::Leave(depth) => e.m.leave_local_simp_scope(*depth),
                }
            }
        }
        crate::record_bin::decode_each(e, |e| &mut e.m.st.names, &self.records, |e, record| {
            if record.is_simp_entry() {
                e.m.log_entry(&record);
            } else if matches!(record, Record::GrindEmatch { .. } | Record::Simproc { .. }) {
                e.m.add_held_entry(&record);
            } else {
                e.m.add_entry(&record);
            }
            e.module_records.push(record);
        })?;
        if !self.matcher_kinds.is_empty() || !self.aux_flags.is_empty() || self.eqn_owners > 0 {
            use super::matcher::ModuleMatcherKind;
            let roots = permanent_roots(&self.native_terms, &mut e.m.st);
            let mut names = roots.names.into_iter();
            let mut keys = roots.exprs.into_iter();
            for kind in &self.matcher_kinds {
                let kind = match *kind {
                    BranchMatcherKind::Matcher(compile) => ModuleMatcherKind::Matcher(keys.next().expect("matcher key"), compile),
                    BranchMatcherKind::SparseCasesOn(private) => ModuleMatcherKind::SparseCasesOn { private },
                    BranchMatcherKind::Replay => ModuleMatcherKind::Replay,
                };
                e.module_matchers.push(super::matcher::ModuleMatcher {
                    name: names.next().expect("matcher name"),
                    kind,
                });
            }
            for &(private, defeq) in &self.aux_flags {
                e.module_aux_lemmas.push(super::AuxLemma {
                    name: names.next().expect("auxiliary lemma name"),
                    ty: keys.next().expect("auxiliary lemma type"),
                    private,
                    defeq,
                });
            }
            for _ in 0..self.eqn_owners {
                let thm = names.next().expect("equation theorem name");
                let owner = names.next().expect("equation owner name");
                e.eqn_thm_owner.insert(thm, owner);
            }
        }
        if let Some(recursion) = &self.recursion {
            e.restore_recursion(recursion);
        }
        Ok(())
    }
}

/// Auxiliary registrations are logged as soon as the header creates them, before
/// commit_aux_info moves them to new_entries. A worker needs both sets of records.
fn header_records(e: &Elab<crate::meta::Meta>) -> impl Iterator<Item = (crate::record::RecordLayer, Record)> + '_ {
    e.effects.entries.visible_tagged()
        .chain(e.new_entries.visible_tagged())
        .map(|(layer, record)| (layer, record.clone()))
        .chain(e.aux_restore.iter().filter(|reg| reg.suspended.is_none())
            .filter_map(|reg| e.aux_record(&reg.restore).map(|record| (reg.layer, record))))
}

/// Intra-command unmerged header additions installed transiently inside `with_discarded_environment`.
pub(super) struct BranchTransientHeader {
    realizations: BranchRealizationMemo,
    proof_branches: Vec<crate::expr::syntax_value::SyntaxName>,
    exporting: bool,
    command_exporting: bool,
    in_example: bool,
    suppress_elab_errors: bool,
    command_pos: u32,
    command_scope: u64,
    command_aux_name_idx: usize,
    quotation: super::hygiene::BranchQuotation,
    overlay: BranchConsts,
    overlay_flags: Vec<(Exported, crate::meta::aux::Check)>,
    queued: Vec<BranchAuxDecl>,
    pending_records: Vec<u8>,
}

impl BranchTransientHeader {
    pub(super) fn capture(e: &Elab<crate::meta::Meta>) -> Self {
        let m = &e.m;
        // The overlay is for lookup. The queue also reserves names and supplies
        // the dependencies of synchronous checks before publication. A queued
        // declaration can have a different preliminary form in the overlay.
        let (constants, overlay_flags): (Vec<_>, Vec<_>) = m.aux.entries()
            .map(|(c, export, check)| (c.clone(), (export, check))).unzip();
        let overlay = BranchConsts::capture(&m.st, &constants);
        let queued = e.aux_decls.iter().map(|d| BranchAuxDecl::capture(d, &m.st, d.exported, false, false)).collect();
        let records = header_records(e).map(|(_, record)| record).collect::<Vec<_>>();
        let pending_records = crate::record_bin::encode(&m.st.names, &records);
        Self {
            realizations: BranchRealizationMemo::capture(e),
            proof_branches: m.env.proof_branches.names().map(|n| crate::expr::syntax_value::SyntaxName::capture(&m.st.names, n)).collect(),
            exporting: e.exporting(), command_exporting: e.command_exporting,
            in_example: e.in_example, suppress_elab_errors: e.suppress_elab_errors,
            command_pos: e.command_pos, command_scope: e.command_scope,
            command_aux_name_idx: e.command_aux_name_idx, quotation: super::hygiene::BranchQuotation::capture(),
            overlay, overlay_flags, queued, pending_records,
        }
    }

    pub(super) fn install_transient(self, e: &mut Elab<crate::meta::Meta>) -> Result<(), String> {
        // Permanent replay belongs to prior commands. The transient header and
        // the work it spawns share a fresh command-local record boundary.
        for name in self.proof_branches {
            let n = name.intern(&mut e.m.st.names);
            let value = e.m.env.index_of(n).and_then(|i| e.m.env.proof_at(i))
                .ok_or("missing proof branch header")?.clone();
            e.open_proof_branch(n, value);
        }
        e.begin_command_records();
        // A fresh realization has its own visibility. Both proofs and linters
        // run with the view of the command at the point that forked them.
        e.set_exporting(self.exporting);
        e.command_exporting = self.command_exporting;
        e.in_example = self.in_example;
        e.suppress_elab_errors = self.suppress_elab_errors;
        e.command_pos = self.command_pos;
        e.command_scope = self.command_scope;
        e.command_aux_name_idx = self.command_aux_name_idx;
        self.quotation.install(e.module);
        for (c, (export, check)) in self.overlay.replay_ref(&mut e.m.st).into_iter().zip(self.overlay_flags) {
            e.m.aux.push_checked(c, export, check);
        }
        for d in self.queued {
            e.aux_decls.push(d.replay(&mut e.m.st).0);
        }
        for record in crate::record_bin::decode(&mut e.m.st.names, &self.pending_records)? {
            if matches!(record, Record::GrindEmatch { .. } | Record::Simproc { .. }) {
                e.m.add_held_entry(&record);
            } else {
                e.m.add_entry(&record);
            }
            e.module_records.push(record);
        }
        self.realizations.install(e)
    }
}


/// Auxiliary declaration produced inside an async proof body, transported back to the command thread.
pub(super) struct BranchAuxDecl {
    terms: BranchTerms,
    lparam_count: usize,
    all: BranchBlock,
    kind: super::decl::AuxKind,
    pub(super) exported: Exported,
    unsafe_: bool,
    partial: bool,
    check_limit: Option<crate::kernel::worker::CheckLimit>,
    kernel_replacement: Option<Vec<u8>>,
    pub(super) in_branch_decls: bool,
    pub(super) in_branch_realized: bool,
}

impl BranchAuxDecl {
    pub(super) fn capture(
        aux: &super::decl::AuxDecl,
        st: &Store,
        exported: Exported,
        in_branch_decls: bool,
        in_branch_realized: bool,
    ) -> Self {
        let mut names = Vec::with_capacity(1 + aux.lparams.len() + 2);
        names.push(aux.name);
        names.extend(aux.lparams.iter().copied());
        let lparam_count = aux.lparams.len();
        let all = match &aux.all {
            Block::Alone => BranchBlock::Alone,
            Block::Mutual(ms) => {
                let idxs = ms.iter().map(|&n| {
                    let i = names.len() as u32;
                    names.push(n);
                    i
                }).collect();
                BranchBlock::Mutual(idxs)
            }
        };
        let terms = BranchTerms::capture(st, &TermRoots {
            names,
            levels: Vec::new(),
            exprs: vec![aux.ty, aux.value],
        });
        let kernel_replacement = aux.kernel_replacement.as_deref().map(|c| {
            crate::build::write::Writer::transport(st, &[c])
        });
        Self {
            terms,
            lparam_count,
            all,
            kind: aux.kind,
            exported,
            unsafe_: aux.unsafe_,
            partial: aux.partial,
            check_limit: aux.check_limit,
            kernel_replacement,
            in_branch_decls,
            in_branch_realized,
        }
    }

    pub(super) fn replay(&self, st: &mut Store) -> (super::decl::AuxDecl, bool, bool) {
        let roots = self.terms.replay_ref(st);
        let name = roots.names[0];
        let lparams = roots.names[1..1 + self.lparam_count].to_vec();
        let all = match &self.all {
            BranchBlock::Alone => Block::Alone,
            BranchBlock::Mutual(idxs) => Block::Mutual(idxs.iter().map(|&i| roots.names[i as usize]).collect()),
        };
        let ty = roots.exprs[0];
        let value = roots.exprs[1];
        let kernel_replacement = self.kernel_replacement.as_ref().map(|bytes| {
            let current = std::mem::replace(st, Store::empty());
            let (next, mut cs) = crate::ingest::read_module(current, bytes);
            *st = next;
            Box::new(cs.pop().expect("aux kernel replacement const"))
        });
        (
            super::decl::AuxDecl {
                name,
                lparams,
                ty,
                value,
                kind: self.kind,
                exported: self.exported,
                unsafe_: self.unsafe_,
                partial: self.partial,
                check_limit: self.check_limit,
                kernel_replacement,
                all,
            },
            self.in_branch_decls,
            self.in_branch_realized,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Const, Env, Kind};
    use crate::meta::Meta;
    use crate::modules::Modules;

    #[test]
    fn realization_memo_crosses_a_worker_store() {
        use crate::elab::proof_worker::ProofWorker;
        use crate::info::Info;
        use crate::record::Tag;
        fn assert_send<T: Send>() {}
        assert_send::<BranchRealizationMemo>();
        let mut main = Elab::new(crate::meta::Meta::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let key = main.m.st.names.of("Proof.memo");
        let made = main.m.st.names.of("Proof.memo.eq_1");
        main.realized_by.insert(key, super::super::Realization {
            consts: vec![made].into(),
            records: vec![super::super::RealizationRecord::Installed(Record::Tag(Tag::Protected, made)),
                super::super::RealizationRecord::Pending(Record::Tag(Tag::Defeq, made))].into(),
        });
        main.realized_consts.insert(made);
        main.async_realized.insert(made);
        let site = crate::elab::RealizationSite { position: 3, private_in_public: true };
        main.realizations_enabled.install(key, site);
        main.realizations_enabled.next = 8;
        let packet = BranchRealizationMemo::capture(&main);
        let worker = ProofWorker::start(|| Ok((Elab::new(crate::meta::Meta::new(
            Store::empty(), Env::new(Vec::new()), Info::default())), ()))).unwrap();
        worker.submit(move |e| {
            e.m.st.names.of("Unrelated");
            packet.install(e).unwrap();
            let key = e.m.st.names.of("Proof.memo");
            let made = e.m.st.names.of("Proof.memo.eq_1");
            assert_eq!(e.realizations_enabled.positions.get(&key), Some(&site));
            assert_eq!(e.realizations_enabled.next, 8);
            let memo = &e.realized_by[&key];
            assert_eq!(&*memo.consts, &[made]);
            assert_eq!(memo.records.len(), 2);
            assert!(matches!(&memo.records[0], super::super::RealizationRecord::Installed(Record::Tag(Tag::Protected, n)) if *n == made));
            assert!(matches!(&memo.records[1], super::super::RealizationRecord::Pending(Record::Tag(Tag::Defeq, n)) if *n == made));
            assert!(e.realized_consts.contains(&made) && e.async_realized.contains(&made));
        }).unwrap().recv().unwrap();
    }

    #[test]
    fn theorem_deltas_follow_replacement_and_restore_even_at_equal_sizes() {
        use super::super::TheoremBranches;
        use std::rc::Rc;
        let mut st = Store::empty();
        let a = st.names.of("a");
        let b = st.names.of("b");
        let shared = st.names.of("origin.eq_1");
        let old = st.names.of("a.old");
        let new = st.names.of("a.new");
        let mut first = TheoremBranches::default();
        first.insert(b, Rc::from([b, shared]));
        first.insert(a, Rc::from([a, old, shared]));
        let mut second = first.clone();
        second.insert(a, Rc::from([a, new, shared]));
        second.insert(b, Rc::from([b, shared]));
        let mut reader = Store::empty();
        reader.names.of("Unrelated");
        let mut branches = TheoremBranches::default();
        let empty = TheoremBranches::default();
        for (from, to, expected) in [
            (&empty, &first, Some(("a", "a.old"))),
            (&first, &second, Some(("b", "a.new"))),
            (&second, &first, Some(("a", "a.old"))),
            (&first, &empty, None),
        ] {
            BranchTheorems::capture(&st, from, to).install(&mut reader, &mut branches);
            assert_eq!(branches.next, to.next);
            if let Some((owner, helper)) = expected {
                let key = reader.names.of("a");
                let helper = reader.names.of(helper);
                let common = reader.names.of("origin.eq_1");
                assert_eq!(branches.owner(common), Some(reader.names.of(owner)));
                assert_eq!(branches.owner(helper), Some(key));
                assert_eq!(&*branches.members[&key].members, &[key, helper, common]);
                assert_eq!(branches.owners.len(), 2);
            } else {
                assert!(branches.members.is_empty() && branches.owners.is_empty());
            }
        }
    }

    #[test]
    fn worker_remaps_exact_types_of_adopted_reference_declarations() {
        use crate::expr::E;
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let origin = m.st.names.of("Origin");
        let here = m.st.names.of("Here");
        let mut modules = Modules::empty();
        let base = modules.add_module(origin, &[], true);
        modules.mark_lossy(base);
        modules.add_module(here, &[(base, true, false, false)], true);
        m.modules = Some(modules);
        let name = m.st.names.of("Origin.f.eq_1");
        let x = m.st.names.of("x");
        let prop = m.st.prop();
        let var = m.st.bvar(0);
        let ty = m.st.mk(E::Let(x, prop, prop, var, false));
        let ty = m.st.persist(ty).unwrap();
        m.enter_module(origin);
        let decl = Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false };
        m.add_const(decl.clone(), Exported::Absent);
        m.enter_module(here);
        m.st.ex.rewind();
        let mut worker = Elab::new(m.snapshot_for_proof_worker().install());
        let mut owner = Elab::new(m);
        let var = owner.m.st.bvar(0);
        let ty = owner.m.st.mk(E::Let(x, prop, prop, var, true));
        let ty = owner.m.st.persist(ty).unwrap();
        assert!(owner.m.adopt_const(&Const { ty, ..decl }, Exported::AsIs));
        let unrelated = worker.m.st.bvar(4);
        worker.m.st.persist(unrelated).unwrap();
        let (step, _) = BranchModuleStep::capture_incremental(&mut owner, &BranchModuleWatermark::default()).unwrap();
        step.install_permanent(&mut worker).unwrap();
        worker.m.st.ex.rewind();
        let made = worker.m.current_adopted_exact_ty(name).unwrap();
        assert_ne!(made, ty);
        assert!(matches!(worker.m.st.ex.get(made), E::Let(_, _, _, _, true)));
        assert!(worker.m.set_const_export(name, Exported::Axiom));
        assert_eq!(worker.m.current_adopted_exact_ty(name), Some(made));
        owner.m.st.ex.rewind();
        let mut later = owner.m.snapshot_for_proof_worker().install();
        assert_eq!(later.current_adopted_exact_ty(name), Some(ty));
        assert!(later.set_const_export(name, Exported::Axiom));
    }

    #[test]
    fn worker_sees_adoptions_but_not_unimported_siblings() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let origin = m.st.names.of("Origin");
        let sibling = m.st.names.of("Sibling");
        let here = m.st.names.of("Here");
        let mut modules = Modules::empty();
        let base = modules.add_module(origin, &[], true);
        modules.add_module(sibling, &[], true);
        modules.add_module(here, &[(base, true, false, false)], true);
        m.modules = Some(modules);
        let name = m.st.names.of("Origin.f.eq_1");
        let other = m.st.names.of("Sibling.g.eq_1");
        let decl = Const { name, lparams: vec![], ty: m.st.prop(), kind: Kind::Axiom, unsafe_: false };
        m.enter_module(origin);
        m.add_const(decl.clone(), Exported::Absent);
        m.enter_module(sibling);
        m.add_const(Const { name: other, ..decl.clone() }, Exported::AsIs);
        m.enter_module(here);
        let mut worker = Elab::new(m.snapshot_for_proof_worker().install());
        let mut owner = Elab::new(m);
        let mut watermark = BranchModuleWatermark::default();
        let mut advance = |owner: &mut Elab<Meta>, worker: &mut Elab<Meta>| {
            let (step, update) = BranchModuleStep::capture_incremental(owner, &watermark).unwrap();
            watermark.apply(update);
            step.install_permanent(worker).unwrap();
        };
        advance(&mut owner, &mut worker);
        assert!(worker.m.find(name).is_none());
        assert!(worker.m.env.index_of(other).is_some());
        assert!(!worker.m.contains_kernel(other));
        let len = owner.m.env.len();
        let before = owner.m.modules.as_ref().unwrap().proof_adoptions();
        let index = owner.m.env.index_of(name).unwrap();
        assert!(owner.m.adopt_const(&decl, Exported::AsIs));
        assert_eq!(owner.m.env.len(), len);
        let modules = owner.m.modules.as_ref().unwrap();
        assert_eq!(before.additions(modules, modules.current.unwrap()), [(index, Exported::AsIs)]);
        assert!(modules.proof_adoptions().additions(modules, modules.current.unwrap()).is_empty());
        advance(&mut owner, &mut worker);
        assert!(worker.m.find(name).is_some());
        assert!(!worker.m.contains_kernel(other));
    }
}
