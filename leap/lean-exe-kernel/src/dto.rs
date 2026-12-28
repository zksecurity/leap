//! Owned, Lean-runtime-independent Rust data transfer objects between the caller thread (which
//! owns Lean objects and calls `libLean.a` `@[export]`s) and the dedicated 1 GiB-stack kernel
//! worker thread (which owns `leap_kernel::parse::Input` and never touches Lean objects or tasks).

use leap_kernel::declaration::{
    Constructor as KConstructor, Declaration as KDeclaration, Inductive as KInductive,
    InductiveBlock as KInductiveBlock, MutualDefinition as KMutualDefinition,
    QuotientKind as KQuotientKind, Safety as KSafety, Signature as KSignature,
};
use leap_kernel::env::{Decl as KDecl, Hints as KHints, Kind as KKind, NameKey as KNameKey};
use leap_kernel::error::{KernelException as KException, LocalContext as KLocalContext};
use leap_kernel::parse::Input;
use leap_kernel::term::{
    Expr as KExpr, Level as KLevel, Name as KName, Node as KNode, Univ as KUniv, universe_args,
};
use num_bigint::BigUint;
use rustc_hash::FxHashMap;
use std::sync::Arc;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum DName {
    Anon,
    Str(Arc<DName>, Arc<str>),
    Num(Arc<DName>, BigUint),
}

impl DName {
    pub(crate) fn str(prefix: Arc<DName>, s: &str) -> Arc<Self> {
        Arc::new(Self::Str(prefix, Arc::from(s)))
    }
    pub(crate) fn root() -> Arc<Self> {
        Arc::new(Self::Anon)
    }
    /// Whether any component of this name is the kernel's reserved `_leap_copy` view marker.
    /// Client names with this component must never be allowed to alias private root copies.
    pub(crate) fn has_copy_component(&self) -> bool {
        let mut cur = self;
        loop {
            match cur {
                Self::Anon => return false,
                Self::Str(p, s) => {
                    if s.as_ref() == "_leap_copy" {
                        return true;
                    }
                    cur = p;
                }
                Self::Num(p, _) => cur = p,
            }
        }
    }

    pub(crate) fn display_dotted(&self) -> String {
        fn rec(n: &DName, out: &mut String) {
            match n {
                DName::Anon => {}
                DName::Str(p, s) => {
                    if !matches!(p.as_ref(), DName::Anon) {
                        rec(p, out);
                        out.push('.');
                    }
                    out.push_str(s);
                }
                DName::Num(p, num) => {
                    if !matches!(p.as_ref(), DName::Anon) {
                        rec(p, out);
                        out.push('.');
                    }
                    out.push_str(&num.to_string());
                }
            }
        }
        let mut out = String::new();
        rec(self, &mut out);
        out
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum DLevel {
    Zero,
    Succ(Arc<DLevel>),
    Max(Arc<DLevel>, Arc<DLevel>),
    IMax(Arc<DLevel>, Arc<DLevel>),
    Param(Arc<DName>),
}

#[derive(Clone, Debug)]
pub(crate) enum DExpr {
    BVar(u32),
    Free(u32),
    Sort(Arc<DLevel>),
    Const(Arc<DName>, Vec<Arc<DLevel>>),
    App(Arc<DExpr>, Arc<DExpr>),
    Lam(Arc<DName>, u8, Arc<DExpr>, Arc<DExpr>),
    Pi(Arc<DName>, u8, Arc<DExpr>, Arc<DExpr>),
    Let(Arc<DName>, Arc<DExpr>, Arc<DExpr>, Arc<DExpr>, bool),
    Nat(BigUint),
    Str(Arc<str>),
    Proj(Arc<DName>, u32, Arc<DExpr>),
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum DHints {
    Opaque,
    Abbrev,
    Regular(u32),
}

impl DHints {
    pub(crate) fn to_kernel(self) -> KHints {
        match self {
            Self::Opaque => KHints::Opaque,
            Self::Abbrev => KHints::Abbrev,
            Self::Regular(h) => KHints::Regular(h),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DSafety {
    Unsafe,
    Safe,
    Partial,
}

impl DSafety {
    pub(crate) fn to_kernel(self) -> KSafety {
        match self {
            Self::Unsafe => KSafety::Unsafe,
            Self::Safe => KSafety::Safe,
            Self::Partial => KSafety::Partial,
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct DSignature {
    pub(crate) name: Arc<DName>,
    pub(crate) params: Vec<Arc<DName>>,
    pub(crate) ty: Arc<DExpr>,
}

#[derive(Clone, Debug)]
pub(crate) struct DMutualDef {
    pub(crate) sig: DSignature,
    pub(crate) value: Arc<DExpr>,
    pub(crate) hints: DHints,
}

#[derive(Clone, Debug)]
pub(crate) struct DCtor {
    pub(crate) name: Arc<DName>,
    pub(crate) ty: Arc<DExpr>,
    pub(crate) fields: u32,
}

#[derive(Clone, Debug)]
pub(crate) struct DInductive {
    pub(crate) name: Arc<DName>,
    pub(crate) ty: Arc<DExpr>,
    pub(crate) indices: u32,
    pub(crate) ctors: Vec<DCtor>,
}

#[derive(Clone, Debug)]
pub(crate) enum DDecl {
    Axiom {
        sig: DSignature,
        unsafe_: bool,
    },
    Definition {
        sig: DSignature,
        value: Arc<DExpr>,
        hints: DHints,
        safety: DSafety,
    },
    Theorem {
        sig: DSignature,
        value: Arc<DExpr>,
    },
    Opaque {
        sig: DSignature,
        value: Arc<DExpr>,
        unsafe_: bool,
    },
    Quot,
    MutualDefinitions {
        defs: Vec<DMutualDef>,
        safety: DSafety,
    },
    Inductive {
        lparams: Vec<Arc<DName>>,
        nparams: u32,
        types: Vec<DInductive>,
        unsafe_: bool,
    },
}

/// Generated inductive/constructor/recursor constants read back from `Input` after checking an
/// inductive block.
#[derive(Clone, Debug)]
pub(crate) struct DRecRule {
    pub(crate) ctor: Arc<DName>,
    pub(crate) nfields: usize,
    pub(crate) rhs: Arc<DExpr>,
}

#[derive(Clone, Debug)]
pub(crate) struct DInductResult {
    pub(crate) inductives: Vec<DInductInfo>,
    pub(crate) constructors: Vec<DCtorInfo>,
    pub(crate) recursors: Vec<DRecInfo>,
}

#[derive(Clone, Debug)]
pub(crate) struct DInductInfo {
    pub(crate) name: Arc<DName>,
    pub(crate) lparams: Vec<Arc<DName>>,
    pub(crate) ty: Arc<DExpr>,
    pub(crate) nparams: usize,
    pub(crate) nindices: usize,
    pub(crate) all: Vec<Arc<DName>>,
    pub(crate) ctors: Vec<Arc<DName>>,
    pub(crate) num_nested: usize,
    pub(crate) is_rec: bool,
    pub(crate) is_unsafe: bool,
    pub(crate) is_reflexive: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct DCtorInfo {
    pub(crate) name: Arc<DName>,
    pub(crate) lparams: Vec<Arc<DName>>,
    pub(crate) ty: Arc<DExpr>,
    pub(crate) induct: Arc<DName>,
    pub(crate) cidx: usize,
    pub(crate) nparams: usize,
    pub(crate) nfields: usize,
    pub(crate) is_unsafe: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct DRecInfo {
    pub(crate) name: Arc<DName>,
    pub(crate) lparams: Vec<Arc<DName>>,
    pub(crate) ty: Arc<DExpr>,
    pub(crate) all: Vec<Arc<DName>>,
    pub(crate) nparams: usize,
    pub(crate) nindices: usize,
    pub(crate) nmotives: usize,
    pub(crate) nminors: usize,
    pub(crate) rules: Vec<DRecRule>,
    pub(crate) k: bool,
    pub(crate) is_unsafe: bool,
}

/// Owned local declaration extracted from a kernel `LocalContext` before rollback.
#[derive(Clone, Debug)]
pub(crate) struct DLocalDecl {
    pub(crate) index: u32,
    pub(crate) name: Arc<DName>,
    pub(crate) ty: Arc<DExpr>,
    pub(crate) value: Option<Arc<DExpr>>,
}

/// Owned kernel error copied out of `Input` before any rollback/discard.
#[derive(Clone, Debug)]
pub(crate) enum DKernelError {
    UnknownConstant(Arc<DName>),
    AlreadyDeclared(Arc<DName>),
    DeclTypeMismatch { given_type: Arc<DExpr> },
    DeclHasMVars { name: Arc<DName>, expr: Arc<DExpr> },
    DeclHasFVars { name: Arc<DName>, expr: Arc<DExpr> },
    FunExpected { locals: Vec<DLocalDecl>, expr: Arc<DExpr> },
    TypeExpected { locals: Vec<DLocalDecl>, expr: Arc<DExpr> },
    LetTypeMismatch { locals: Vec<DLocalDecl>, name: Arc<DName>, given_type: Arc<DExpr>, expected_type: Arc<DExpr> },
    ExprTypeMismatch { locals: Vec<DLocalDecl>, expr: Arc<DExpr>, expected_type: Arc<DExpr> },
    AppTypeMismatch { locals: Vec<DLocalDecl>, app: Arc<DExpr>, fn_type: Arc<DExpr>, arg_type: Arc<DExpr> },
    InvalidProj { locals: Vec<DLocalDecl>, proj: Arc<DExpr> },
    ThmTypeIsNotProp { name: Arc<DName>, ty: Arc<DExpr> },
    Other(String),
    DeterministicTimeout,
    ExcessiveMemory,
    DeepRecursion,
    Interrupted,
}

// ============================================================================
// Translation: DTO -> `leap_kernel::parse::Input`
// ============================================================================

/// Either a client-side validation error (e.g. a `_leap_copy` name reference) or a kernel error
/// that must be read out of `Input` before rolling back the checkpoint.
pub(crate) enum DeclareErr {
    Client(DKernelError),
    Kernel(leap_kernel::error::Error),
}

impl From<DKernelError> for DeclareErr {
    fn from(e: DKernelError) -> Self {
        Self::Client(e)
    }
}

impl From<leap_kernel::error::Error> for DeclareErr {
    fn from(e: leap_kernel::error::Error) -> Self {
        Self::Kernel(e)
    }
}

#[derive(Default)]
pub(crate) struct ToKernelMemo {
    /// Structural interned name handles (`k.str_name` / `k.num_name`) — view-independent.
    names: FxHashMap<Arc<DName>, KName>,
    /// Structural universe level handles — view-independent.
    levels: FxHashMap<Arc<DLevel>, KLevel>,
    /// Binder display hints keyed by `KExpr`; cleared whenever `k.view_generation()` changes.
    pub(crate) binder_names: FxHashMap<KExpr, Arc<DName>>,
    /// Last observed `Input::view_generation()`; no cross-call `KExpr` memo is kept.
    view_gen: u64,
}

impl ToKernelMemo {
    pub(crate) fn clear(&mut self) {
        self.names.clear();
        self.levels.clear();
        self.binder_names.clear();
        self.view_gen = 0;
    }

    fn sync_view_gen(&mut self, k: &Input) {
        let g = k.view_generation();
        if g != self.view_gen {
            self.binder_names.clear();
            self.view_gen = g;
        }
    }

    pub(crate) fn name(&mut self, k: &mut Input, n: &Arc<DName>) -> KName {
        if let Some(&id) = self.names.get(n) {
            return id;
        }
        let id = match n.as_ref() {
            DName::Anon => 0,
            DName::Str(p, s) => {
                let pid = self.name(k, p);
                k.str_name(pid, s)
            }
            DName::Num(p, num) => {
                let pid = self.name(k, p);
                k.num_name(pid, num.clone())
            }
        };
        self.names.insert(Arc::clone(n), id);
        id
    }

    pub(crate) fn level(&mut self, k: &mut Input, l: &Arc<DLevel>) -> KLevel {
        if let Some(&id) = self.levels.get(l) {
            return id;
        }
        let id = match l.as_ref() {
            DLevel::Zero => k.level(KUniv::Zero),
            DLevel::Succ(u) => {
                let uid = self.level(k, u);
                k.level(KUniv::Succ(uid))
            }
            DLevel::Max(a, b) => {
                let aid = self.level(k, a);
                let bid = self.level(k, b);
                k.level(KUniv::Max(aid, bid))
            }
            DLevel::IMax(a, b) => {
                let aid = self.level(k, a);
                let bid = self.level(k, b);
                k.level(KUniv::IMax(aid, bid))
            }
            DLevel::Param(p) => {
                let pid = self.name(k, p);
                k.level(KUniv::Param(pid))
            }
        };
        self.levels.insert(Arc::clone(l), id);
        id
    }

    pub(crate) fn expr(&mut self, k: &mut Input, e: &Arc<DExpr>) -> Result<KExpr, DKernelError> {
        self.sync_view_gen(k);
        let mut visited = FxHashMap::default();
        self.expr_rec(k, e, &mut visited)
    }

    fn expr_rec(
        &mut self,
        k: &mut Input,
        e: &Arc<DExpr>,
        visited: &mut FxHashMap<usize, KExpr>,
    ) -> Result<KExpr, DKernelError> {
        let ptr = Arc::as_ptr(e) as usize;
        if let Some(&id) = visited.get(&ptr) {
            return Ok(id);
        }
        let id = match e.as_ref() {
            DExpr::BVar(i) => k.node(KNode::Bound(*i)),
            DExpr::Free(i) => k.node(KNode::Free(*i)),
            DExpr::Sort(u) => {
                let uid = self.level(k, u);
                k.node(KNode::Sort(uid))
            }
            DExpr::Const(n, us) => {
                if n.has_copy_component() {
                    return Err(DKernelError::UnknownConstant(Arc::clone(n)));
                }
                let raw = self.name(k, n);
                let nid = k.visible_constant(raw);
                let kids: Vec<u32> = us.iter().map(|u| self.level(k, u)).collect();
                k.node(KNode::Const(nid, universe_args(&kids)))
            }
            DExpr::App(f, a) => {
                let fid = self.expr_rec(k, f, visited)?;
                let aid = self.expr_rec(k, a, visited)?;
                k.node(KNode::App(fid, aid))
            }
            DExpr::Lam(bn, _, d, b) => {
                let did = self.expr_rec(k, d, visited)?;
                let bid = self.expr_rec(k, b, visited)?;
                let id = k.node(KNode::Lam(did, bid));
                self.binder_names.entry(id).or_insert_with(|| Arc::clone(bn));
                id
            }
            DExpr::Pi(bn, _, d, b) => {
                let did = self.expr_rec(k, d, visited)?;
                let bid = self.expr_rec(k, b, visited)?;
                let id = k.node(KNode::Pi(did, bid));
                self.binder_names.entry(id).or_insert_with(|| Arc::clone(bn));
                id
            }
            DExpr::Let(bn, t, v, b, _) => {
                let tid = self.expr_rec(k, t, visited)?;
                let vid = self.expr_rec(k, v, visited)?;
                let bid = self.expr_rec(k, b, visited)?;
                let id = k.node(KNode::Let(tid, vid, bid));
                self.binder_names.entry(id).or_insert_with(|| Arc::clone(bn));
                id
            }
            DExpr::Nat(n) => k.node(KNode::Nat(Arc::new(n.clone()))),
            DExpr::Str(s) => k.node(KNode::Str(Arc::new(s.to_string()))),
            DExpr::Proj(sn, idx, inner) => {
                if sn.has_copy_component() {
                    return Err(DKernelError::UnknownConstant(Arc::clone(sn)));
                }
                let raw = self.name(k, sn);
                let sid = k.visible_constant(raw);
                let eid = self.expr_rec(k, inner, visited)?;
                k.node(KNode::Proj(sid, *idx, eid))
            }
        };
        visited.insert(ptr, id);
        Ok(id)
    }

    fn decl_name(&mut self, k: &mut Input, n: &Arc<DName>) -> Result<KName, DKernelError> {
        if n.has_copy_component() {
            return Err(DKernelError::Other(format!(
                "invalid declaration '{}', it uses the reserved component '_leap_copy'",
                n.display_dotted(),
            )));
        }
        let raw = self.name(k, n);
        Ok(k.declaration_name(raw))
    }

    pub(crate) fn signature(&mut self, k: &mut Input, sig: &DSignature) -> Result<KSignature, DKernelError> {
        let name = self.decl_name(k, &sig.name)?;
        let params = sig.params.iter().map(|p| self.name(k, p)).collect();
        let ty = self.expr(k, &sig.ty)?;
        Ok(KSignature { name, params, ty })
    }

    pub(crate) fn declare_dto(&mut self, k: &mut Input, d: &DDecl) -> Result<(), DeclareErr> {
        match d {
            DDecl::Axiom { sig, unsafe_ } => {
                let signature = self.signature(k, sig)?;
                k.declare(KDeclaration::Axiom { signature, unsafe_: *unsafe_ })?;
                Ok(())
            }
            DDecl::Definition { sig, value, hints, safety, .. } => {
                let signature = self.signature(k, sig)?;
                let value = self.expr(k, value)?;
                k.declare(KDeclaration::Definition {
                    signature,
                    value,
                    hints: hints.to_kernel(),
                    safety: safety.to_kernel(),
                })?;
                Ok(())
            }
            DDecl::Theorem { sig, value, .. } => {
                let signature = self.signature(k, sig)?;
                let value = self.expr(k, value)?;
                k.declare(KDeclaration::Theorem { signature, value })?;
                Ok(())
            }
            DDecl::Opaque { sig, value, unsafe_, .. } => {
                let signature = self.signature(k, sig)?;
                let value = self.expr(k, value)?;
                k.declare(KDeclaration::Opaque { signature, value, unsafe_: *unsafe_ })?;
                Ok(())
            }
            DDecl::MutualDefinitions { defs, safety } => {
                // Register all group declaration keys before translating any terms so recursive
                // references across the mutual clique resolve through `visible_constant`.
                let mut decl_names = Vec::with_capacity(defs.len());
                for m in defs {
                    decl_names.push(self.decl_name(k, &m.sig.name)?);
                }
                let mut kdefs = Vec::with_capacity(defs.len());
                for (m, name) in defs.iter().zip(decl_names) {
                    let params = m.sig.params.iter().map(|p| self.name(k, p)).collect();
                    let ty = self.expr(k, &m.sig.ty)?;
                    let value = self.expr(k, &m.value)?;
                    kdefs.push(KMutualDefinition {
                        signature: KSignature { name, params, ty },
                        value,
                        hints: m.hints.to_kernel(),
                    });
                }
                k.declare(KDeclaration::MutualDefinitions {
                    defs: kdefs,
                    safety: safety.to_kernel(),
                })?;
                Ok(())
            }
            DDecl::Inductive { lparams, nparams, types, unsafe_ } => {
                // Register all inductive type and constructor keys before translating any types so
                // mutual and nested inductive references resolve through `visible_constant`.
                let kparams: Vec<KName> = lparams.iter().map(|p| self.name(k, p)).collect();
                let mut reg_types: Vec<(KName, Vec<KName>)> = Vec::with_capacity(types.len());
                for t in types {
                    let tname = self.decl_name(k, &t.name)?;
                    let mut cnames = Vec::with_capacity(t.ctors.len());
                    for c in &t.ctors {
                        cnames.push(self.decl_name(k, &c.name)?);
                    }
                    reg_types.push((tname, cnames));
                }
                let mut ktypes = Vec::with_capacity(types.len());
                for (t, (tname, cnames)) in types.iter().zip(reg_types) {
                    let tty = self.expr(k, &t.ty)?;
                    let mut kctors = Vec::with_capacity(t.ctors.len());
                    for (c, cname) in t.ctors.iter().zip(cnames) {
                        let cty = self.expr(k, &c.ty)?;
                        kctors.push(KConstructor {
                            signature: KSignature { name: cname, params: kparams.clone(), ty: cty },
                            fields: c.fields,
                            unsafe_: *unsafe_,
                        });
                    }
                    ktypes.push(KInductive {
                        signature: KSignature { name: tname, params: kparams.clone(), ty: tty },
                        indices: t.indices,
                        constructors: kctors,
                        unsafe_: *unsafe_,
                    });
                }
                k.declare(KDeclaration::Inductive(KInductiveBlock {
                    params: *nparams,
                    types: ktypes,
                }))?;
                Ok(())
            }
            DDecl::Quot => declare_quot_primitives(self, k),
        }
    }
}

/// Submit the four Lean quotient primitives (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`) under one
/// checkpoint, matching stock `src/kernel/quot.cpp` verbatim.
fn declare_quot_primitives(memo: &mut ToKernelMemo, k: &mut Input) -> Result<(), DeclareErr> {
    let root = DName::root();
    let u_name = DName::str(Arc::clone(&root), "u");
    let v_name = DName::str(Arc::clone(&root), "v");
    let eq_name = DName::str(Arc::clone(&root), "Eq");
    let quot_name = DName::str(Arc::clone(&root), "Quot");
    let quot_mk = DName::str(Arc::clone(&quot_name), "mk");
    let quot_lift = DName::str(Arc::clone(&quot_name), "lift");
    let quot_ind = DName::str(Arc::clone(&quot_name), "ind");

    let u = Arc::new(DLevel::Param(Arc::clone(&u_name)));
    let v = Arc::new(DLevel::Param(Arc::clone(&v_name)));
    let sort_u = Arc::new(DExpr::Sort(Arc::clone(&u)));
    let sort_v = Arc::new(DExpr::Sort(Arc::clone(&v)));
    let prop = Arc::new(DExpr::Sort(Arc::new(DLevel::Zero)));
    let a_nm = DName::str(Arc::clone(&root), "α");
    let b_nm = DName::str(Arc::clone(&root), "β");
    let r_nm = DName::str(Arc::clone(&root), "r");
    let x_nm = DName::str(Arc::clone(&root), "a");
    let y_nm = DName::str(Arc::clone(&root), "b");
    let f_nm = DName::str(Arc::clone(&root), "f");
    let q_nm = DName::str(Arc::clone(&root), "q");
    let mk_nm = DName::str(Arc::clone(&root), "mk");
    let anon = Arc::clone(&root);

    let bvar = |i: u32| Arc::new(DExpr::BVar(i));
    let app = |f: Arc<DExpr>, a: Arc<DExpr>| Arc::new(DExpr::App(f, a));
    let pi = |n: &Arc<DName>, bi: u8, d: Arc<DExpr>, b: Arc<DExpr>| {
        Arc::new(DExpr::Pi(Arc::clone(n), bi, d, b))
    };
    let arrow = |d: Arc<DExpr>, b: Arc<DExpr>| pi(&anon, 0, d, b);

    // r_ty under [α]: α -> α -> Prop (α is bvar 0, then bvar 1)
    let r_ty = arrow(bvar(0), arrow(bvar(1), Arc::clone(&prop)));

    // 1. Quot.{u} : {α : Sort u} -> (r : α -> α -> Prop) -> Sort u
    let ty_quot = pi(&a_nm, 1, Arc::clone(&sort_u), pi(&r_nm, 0, Arc::clone(&r_ty), Arc::clone(&sort_u)));
    let sig_quot = memo.signature(k, &DSignature { name: Arc::clone(&quot_name), params: vec![Arc::clone(&u_name)], ty: ty_quot })?;
    k.declare(KDeclaration::Quotient { signature: sig_quot, kind: KQuotientKind::Type })?;

    // 2. Quot.mk.{u} : {α : Sort u} -> (r : α -> α -> Prop) -> (a : α) -> Quot.{u} α r
    let quot_u = Arc::new(DExpr::Const(Arc::clone(&quot_name), vec![Arc::clone(&u)]));
    // under [α(2), r(1), a(0)]: Quot.{u} #2 #1
    let ty_mk = pi(
        &a_nm,
        1,
        Arc::clone(&sort_u),
        pi(&r_nm, 0, Arc::clone(&r_ty), pi(&x_nm, 0, bvar(1), app(app(Arc::clone(&quot_u), bvar(2)), bvar(1)))),
    );
    let sig_mk = memo.signature(k, &DSignature { name: Arc::clone(&quot_mk), params: vec![Arc::clone(&u_name)], ty: ty_mk })?;
    k.declare(KDeclaration::Quotient { signature: sig_mk, kind: KQuotientKind::Constructor })?;

    // 3. Quot.lift.{u, v} : {α : Sort u} -> {r : α -> α -> Prop} -> {β : Sort v} -> (f : α -> β)
    //      -> (∀ a b : α, r a b -> Eq.{v} β (f a) (f b)) -> Quot.{u} α r -> β
    // under [α(3), r(2), β(1), f(0)]:
    //   sanity under [α(5), r(4), β(3), f(2), a(1), b(0)]:
    //     r a b -> Eq.{v} β (f a) (f b)  (under arrow shift +1: α(6), r(5), β(4), f(3), a(2), b(1))
    let eq_v = Arc::new(DExpr::Const(eq_name, vec![Arc::clone(&v)]));
    let sanity = pi(
        &x_nm,
        0,
        bvar(3),
        pi(
            &y_nm,
            0,
            bvar(4),
            arrow(
                app(app(bvar(4), bvar(1)), bvar(0)),
                app(app(app(eq_v, bvar(4)), app(bvar(3), bvar(2))), app(bvar(3), bvar(1))),
            ),
        ),
    );
    // under [α(3), r(2), β(1), f(0)]: sanity -> Quot.{u} α r -> β
    // after sanity arrow: α(4), r(3), β(2), f(1)
    // after Quot arrow: α(5), r(4), β(3), f(2)
    let ty_lift = pi(
        &a_nm,
        1,
        Arc::clone(&sort_u),
        pi(
            &r_nm,
            1,
            Arc::clone(&r_ty),
            pi(
                &b_nm,
                1,
                Arc::clone(&sort_v),
                pi(
                    &f_nm,
                    0,
                    arrow(bvar(2), bvar(1)),
                    arrow(sanity, arrow(app(app(Arc::clone(&quot_u), bvar(4)), bvar(3)), bvar(3))),
                ),
            ),
        ),
    );
    let sig_lift = memo.signature(k, &DSignature { name: quot_lift, params: vec![Arc::clone(&u_name), v_name], ty: ty_lift })?;
    k.declare(KDeclaration::Quotient { signature: sig_lift, kind: KQuotientKind::Lift })?;

    // 4. Quot.ind.{u} : {α : Sort u} -> {r : α -> α -> Prop} -> {β : Quot.{u} α r -> Prop}
    //      -> (mk : ∀ a : α, β (Quot.mk.{u} α r a)) -> ∀ q : Quot.{u} α r, β q
    let quot_mk_u = Arc::new(DExpr::Const(quot_mk, vec![Arc::clone(&u)]));
    // under [α(2), r(1), β(0)]:
    //   mk_ty: ∀ a : α(#2), β(#1) (Quot.mk #3 #2 #0)
    let mk_ty = pi(&x_nm, 0, bvar(2), app(bvar(1), app(app(app(quot_mk_u, bvar(3)), bvar(2)), bvar(0))));
    //   after mk: [α(3), r(2), β(1), mk(0)] -> ∀ q : Quot #3 #2, β(#2) #0
    let body_ind = pi(&q_nm, 0, app(app(Arc::clone(&quot_u), bvar(3)), bvar(2)), app(bvar(2), bvar(0)));
    let ty_ind = pi(
        &a_nm,
        1,
        sort_u,
        pi(
            &r_nm,
            1,
            r_ty,
            pi(&b_nm, 1, arrow(app(app(quot_u, bvar(1)), bvar(0)), prop), pi(&mk_nm, 0, mk_ty, body_ind)),
        ),
    );
    let sig_ind = memo.signature(k, &DSignature { name: quot_ind, params: vec![u_name], ty: ty_ind })?;
    k.declare(KDeclaration::Quotient { signature: sig_ind, kind: KQuotientKind::Induction })?;
    Ok(())
}

// ============================================================================
// Translation: `leap_kernel::parse::Input` -> DTO
// ============================================================================

#[derive(Default)]
pub(crate) struct FromKernelMemo {
    names: FxHashMap<KName, Arc<DName>>,
    levels: FxHashMap<KLevel, Arc<DLevel>>,
    exprs: FxHashMap<KExpr, Arc<DExpr>>,
}

impl FromKernelMemo {
    /// Structural name read-back (for universe parameter names and binders — no view copy unmapping).
    pub(crate) fn name(&mut self, k: &Input, id: KName) -> Arc<DName> {
        if let Some(hit) = self.names.get(&id) {
            return Arc::clone(hit);
        }
        let d = match k.name_key(id).clone() {
            KNameKey::Root => DName::root(),
            KNameKey::Str(p, s) => Arc::new(DName::Str(self.name(k, p), s)),
            KNameKey::Num(p, n) => Arc::new(DName::Num(self.name(k, p), n)),
        };
        self.names.insert(id, Arc::clone(&d));
        d
    }

    /// Constant / declaration / projection name read-back through `Input::display_name`, mapping
    /// root-view copies (and recursors generated from them) back to their client display names.
    pub(crate) fn const_name(&mut self, k: &mut Input, id: KName) -> Arc<DName> {
        let disp = k.display_name(id);
        self.name(k, disp)
    }

    pub(crate) fn level(&mut self, k: &Input, id: KLevel) -> Arc<DLevel> {
        if let Some(hit) = self.levels.get(&id) {
            return Arc::clone(hit);
        }
        let d = match k.get_level(id) {
            KUniv::Zero => Arc::new(DLevel::Zero),
            KUniv::Succ(u) => Arc::new(DLevel::Succ(self.level(k, u))),
            KUniv::Max(a, b) => Arc::new(DLevel::Max(self.level(k, a), self.level(k, b))),
            KUniv::IMax(a, b) => Arc::new(DLevel::IMax(self.level(k, a), self.level(k, b))),
            KUniv::Param(p) => Arc::new(DLevel::Param(self.name(k, p))),
        };
        self.levels.insert(id, Arc::clone(&d));
        d
    }

    pub(crate) fn expr(&mut self, k: &mut Input, id: KExpr, binder_names: &FxHashMap<KExpr, Arc<DName>>) -> Arc<DExpr> {
        if let Some(hit) = self.exprs.get(&id) {
            return Arc::clone(hit);
        }
        let bn = || {
            binder_names
                .get(&id)
                .cloned()
                .unwrap_or_else(|| DName::str(DName::root(), "x"))
        };
        let d = match k.get_node(id) {
            KNode::Bound(i) => Arc::new(DExpr::BVar(i)),
            KNode::Free(i) => Arc::new(DExpr::Free(i)),
            KNode::Sort(u) => Arc::new(DExpr::Sort(self.level(k, u))),
            KNode::Const(n, us) => {
                let dn = self.const_name(k, n);
                let dus = us.as_slice().iter().map(|&u| self.level(k, u)).collect();
                Arc::new(DExpr::Const(dn, dus))
            }
            KNode::App(f, a) => {
                let df = self.expr(k, f, binder_names);
                let da = self.expr(k, a, binder_names);
                Arc::new(DExpr::App(df, da))
            }
            KNode::Lam(dom, body) => {
                let dd = self.expr(k, dom, binder_names);
                let db = self.expr(k, body, binder_names);
                Arc::new(DExpr::Lam(bn(), 0, dd, db))
            }
            KNode::Pi(dom, body) => {
                let dd = self.expr(k, dom, binder_names);
                let db = self.expr(k, body, binder_names);
                Arc::new(DExpr::Pi(bn(), 0, dd, db))
            }
            KNode::Let(ty, val, body) => {
                let dt = self.expr(k, ty, binder_names);
                let dv = self.expr(k, val, binder_names);
                let db = self.expr(k, body, binder_names);
                Arc::new(DExpr::Let(bn(), dt, dv, db, false))
            }
            KNode::Proj(sn, idx, inner) => {
                let ds = self.const_name(k, sn);
                let de = self.expr(k, inner, binder_names);
                Arc::new(DExpr::Proj(ds, idx, de))
            }
            KNode::Nat(n) => Arc::new(DExpr::Nat((*n).clone())),
            KNode::Str(s) => Arc::new(DExpr::Str(Arc::from(s.as_str()))),
        };
        self.exprs.insert(id, Arc::clone(&d));
        d
    }

    pub(crate) fn lctx(&mut self, k: &mut Input, lc: &KLocalContext, binder_names: &FxHashMap<KExpr, Arc<DName>>) -> Vec<DLocalDecl> {
        let mut out = Vec::with_capacity(lc.locals.len() + lc.bound.len());
        for d in lc.locals.iter().chain(lc.bound.iter()) {
            let name = d
                .binder
                .and_then(|b| binder_names.get(&b).cloned())
                .unwrap_or_else(|| DName::str(DName::root(), &format!("_x{}", d.index)));
            let ty = self.expr(k, d.ty, binder_names);
            let value = d.value.map(|v| self.expr(k, v, binder_names));
            out.push(DLocalDecl { index: d.index, name, ty, value });
        }
        out
    }

    pub(crate) fn error(
        &mut self,
        k: &mut Input,
        err: &leap_kernel::error::Error,
        binder_names: &FxHashMap<KExpr, Arc<DName>>,
    ) -> DKernelError {
        match err.exception() {
            KException::UnknownConstant { name } => DKernelError::UnknownConstant(self.const_name(k, *name)),
            KException::AlreadyDeclared { name } => DKernelError::AlreadyDeclared(self.const_name(k, *name)),
            KException::DeclTypeMismatch { given_type, .. } => {
                DKernelError::DeclTypeMismatch { given_type: self.expr(k, *given_type, binder_names) }
            }
            KException::DeclHasMVars { name, expr } => DKernelError::DeclHasMVars {
                name: self.const_name(k, *name),
                expr: self.expr(k, *expr, binder_names),
            },
            KException::DeclHasFVars { name, expr } => DKernelError::DeclHasFVars {
                name: self.const_name(k, *name),
                expr: self.expr(k, *expr, binder_names),
            },
            KException::FunExpected { lctx, expr } => DKernelError::FunExpected {
                locals: self.lctx(k, lctx, binder_names),
                expr: self.expr(k, *expr, binder_names),
            },
            KException::TypeExpected { lctx, expr } => DKernelError::TypeExpected {
                locals: self.lctx(k, lctx, binder_names),
                expr: self.expr(k, *expr, binder_names),
            },
            KException::LetTypeMismatch { lctx, binder, given_type, expected_type } => {
                let name = binder_names
                    .get(binder)
                    .cloned()
                    .unwrap_or_else(|| DName::str(DName::root(), "x"));
                DKernelError::LetTypeMismatch {
                    locals: self.lctx(k, lctx, binder_names),
                    name,
                    given_type: self.expr(k, *given_type, binder_names),
                    expected_type: self.expr(k, *expected_type, binder_names),
                }
            }
            KException::ExprTypeMismatch { lctx, expr, expected_type } => DKernelError::ExprTypeMismatch {
                locals: self.lctx(k, lctx, binder_names),
                expr: self.expr(k, *expr, binder_names),
                expected_type: self.expr(k, *expected_type, binder_names),
            },
            KException::AppTypeMismatch { lctx, app, fn_type, arg_type } => DKernelError::AppTypeMismatch {
                locals: self.lctx(k, lctx, binder_names),
                app: self.expr(k, *app, binder_names),
                fn_type: self.expr(k, *fn_type, binder_names),
                arg_type: self.expr(k, *arg_type, binder_names),
            },
            KException::InvalidProj { lctx, proj } => DKernelError::InvalidProj {
                locals: self.lctx(k, lctx, binder_names),
                proj: self.expr(k, *proj, binder_names),
            },
            KException::ThmTypeIsNotProp { name, ty } => DKernelError::ThmTypeIsNotProp {
                name: self.const_name(k, *name),
                ty: self.expr(k, *ty, binder_names),
            },
            KException::Other(msg) => DKernelError::Other(msg.clone()),
            KException::DeterministicTimeout => DKernelError::DeterministicTimeout,
            KException::ExcessiveMemory => DKernelError::ExcessiveMemory,
            KException::DeepRecursion => DKernelError::DeepRecursion,
            KException::Interrupted => DKernelError::Interrupted,
        }
    }

    /// Read back an entire checked inductive block (all types, constructors, and kernel-generated
    /// recursors, including any nested auxiliary recursors `I.rec_1`, `I.rec_2`, ...).
    pub(crate) fn read_inductive_block(
        &mut self,
        k: &mut Input,
        to_memo: &mut ToKernelMemo,
        types: &[DInductive],
    ) -> Result<DInductResult, DKernelError> {
        let mut inductives = Vec::new();
        let mut constructors = Vec::new();
        let mut recursors = Vec::new();
        let read_recursor = |memo: &mut Self, k: &mut Input, rname_id: KName| -> Option<DRecInfo> {
            let decl: KDecl = k.get_decl(rname_id).ok()?.clone();
            let KKind::Recursor { params, indices, motives, minors, rules, k: is_k, .. } = decl.kind else {
                return None;
            };
            let name = memo.const_name(k, decl.name);
            let lparams = decl.params.iter().map(|&p| memo.name(k, p)).collect();
            let ty = memo.expr(k, decl.ty, &FxHashMap::default());
            let all = types.iter().map(|t| Arc::clone(&t.name)).collect();
            let drules = rules
                .iter()
                .map(|r| DRecRule {
                    ctor: memo.const_name(k, r.ctor),
                    nfields: r.nfields,
                    rhs: memo.expr(k, r.rhs, &FxHashMap::default()),
                })
                .collect();
            Some(DRecInfo {
                name,
                lparams,
                ty,
                all,
                nparams: params,
                nindices: indices,
                nmotives: motives,
                nminors: minors,
                rules: drules,
                k: is_k,
                is_unsafe: decl.unsafe_,
            })
        };

        for t in types {
            let raw_tid = to_memo.name(k, &t.name);
            let tid = k.visible_constant(raw_tid);
            let decl = k
                .get_decl(tid)
                .map_err(|e| DKernelError::Other(e.to_string()))?
                .clone();
            let KKind::Inductive { params, indices, ctors, recursive, reflexive, nested, all, .. } = decl.kind else {
                return Err(DKernelError::Other("expected checked inductive in kernel".into()));
            };
            let name = self.const_name(k, decl.name);
            let lparams: Vec<Arc<DName>> = decl.params.iter().map(|&p| self.name(k, p)).collect();
            let ty = self.expr(k, decl.ty, &FxHashMap::default());
            let all_d: Vec<Arc<DName>> = all.iter().map(|&a| self.const_name(k, a)).collect();
            let ctors_d: Vec<Arc<DName>> = ctors.iter().map(|&c| self.const_name(k, c)).collect();
            inductives.push(DInductInfo {
                name: Arc::clone(&name),
                lparams,
                ty,
                nparams: params,
                nindices: indices,
                all: all_d,
                ctors: ctors_d,
                num_nested: nested,
                is_rec: recursive,
                is_unsafe: decl.unsafe_,
                is_reflexive: reflexive,
            });

            for (cidx, c) in t.ctors.iter().enumerate() {
                let raw_cid = to_memo.name(k, &c.name);
                let cid = k.visible_constant(raw_cid);
                let cdecl = k
                    .get_decl(cid)
                    .map_err(|e| DKernelError::Other(e.to_string()))?
                    .clone();
                let KKind::Constructor { induct, params: cparams, fields } = cdecl.kind else {
                    return Err(DKernelError::Other("expected checked constructor in kernel".into()));
                };
                constructors.push(DCtorInfo {
                    name: self.const_name(k, cdecl.name),
                    lparams: cdecl.params.iter().map(|&p| self.name(k, p)).collect(),
                    ty: self.expr(k, cdecl.ty, &FxHashMap::default()),
                    induct: self.const_name(k, induct),
                    cidx,
                    nparams: cparams,
                    nfields: fields,
                    is_unsafe: cdecl.unsafe_,
                });
            }

            // Primary recursor `<I>.rec` (derived from the visible copy `tid` when `I` was copied)
            let rec_id = k.str_name(tid, "rec");
            if let Some(ri) = read_recursor(self, k, rec_id) {
                recursors.push(ri);
            }
            // Any nested auxiliary recursors `<I>.rec_1`, `<I>.rec_2`, ...
            for aux_i in 1..=nested {
                let aux_id = k.str_name(tid, &format!("rec_{aux_i}"));
                if let Some(ri) = read_recursor(self, k, aux_id) {
                    recursors.push(ri);
                }
            }
        }
        Ok(DInductResult { inductives, constructors, recursors })
    }
}
