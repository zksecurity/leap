//! Dedicated 1 GiB-stack kernel worker thread owning `leap_kernel::parse::Input`.
//!
//! Invariants:
//! - Runs `leap_kernel::limits::configure(Rules {})` before checking.
//! - Uses one owning thread with a 1 GiB virtual stack, processing one synchronous request at a
//!   time with matched entry/exit and zero Lean objects, callbacks, or tasks on the kernel thread.
//! - Maintains persistent immutable environment branch histories (`EnvBranch`) and replays exact
//!   checked prefixes into a fresh `Input` on sibling switches or provisional unchecked extensions.
//! - Always requires `commit_checkpoint(&cp)` to succeed before returning a new checked branch,
//!   copies structured diagnostics before rollback, and discards `Input` on failed rollback.
//! - Runs in-process inside a standalone executable; no soundness proof claim applies.

use crate::dto::{
    DDecl, DExpr, DInductResult, DKernelError, DName, DeclareErr, FromKernelMemo, ToKernelMemo,
};
use leap_kernel::limits::{self, Rules};
use leap_kernel::parse::Input;
use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock, mpsc};

/// Immutable history step for one `Lean.Kernel.Environment` branch.
#[derive(Clone, Debug)]
pub(crate) struct EnvBranch {
    pub(crate) id: u64,
    pub(crate) parent: Option<Arc<EnvBranch>>,
    pub(crate) decl: Option<DDecl>,
}

static NEXT_BRANCH_ID: AtomicU64 = AtomicU64::new(1);

impl EnvBranch {
    pub(crate) fn empty() -> Arc<Self> {
        static EMPTY: OnceLock<Arc<EnvBranch>> = OnceLock::new();
        Arc::clone(EMPTY.get_or_init(|| {
            Arc::new(EnvBranch { id: 0, parent: None, decl: None })
        }))
    }

    pub(crate) fn extend(parent: Arc<Self>, decl: DDecl, _checked: bool) -> Arc<Self> {
        let id = NEXT_BRANCH_ID.fetch_add(1, Ordering::Relaxed);
        Arc::new(EnvBranch { id, parent: Some(parent), decl: Some(decl) })
    }

    /// Collect all declarations along the path from the empty root (exclusive) to `self` (inclusive).
    fn path_from_root(&self) -> Vec<(u64, DDecl)> {
        let mut steps = Vec::new();
        let mut cur = Some(self);
        while let Some(node) = cur {
            if let Some(d) = &node.decl {
                steps.push((node.id, d.clone()));
            }
            cur = node.parent.as_deref();
        }
        steps.reverse();
        steps
    }

    /// If `ancestor_id` is an ancestor of `self`, return the suffix of declarations after it.
    fn suffix_after(&self, ancestor_id: u64) -> Option<Vec<(u64, DDecl)>> {
        let mut steps = Vec::new();
        let mut cur = Some(self);
        while let Some(node) = cur {
            if node.id == ancestor_id {
                steps.reverse();
                return Some(steps);
            }
            if let Some(d) = &node.decl {
                steps.push((node.id, d.clone()));
            }
            cur = node.parent.as_deref();
        }
        None
    }
}

#[derive(Clone, Copy)]
pub(crate) struct LimitsSpec {
    pub(crate) heartbeats: u64,
    pub(crate) max_rec_depth: u32,
}

impl LimitsSpec {
    pub(crate) const fn unlimited() -> Self {
        Self { heartbeats: 0, max_rec_depth: 0 }
    }
}

pub(crate) enum Request {
    AddDecl {
        branch: Arc<EnvBranch>,
        decl: DDecl,
        limits: LimitsSpec,
        req_id: u64,
        cancel: Arc<AtomicBool>,
    },
    Check {
        branch: Arc<EnvBranch>,
        params: Vec<Arc<DName>>,
        expr: Arc<DExpr>,
        num_binders: usize,
    },
    Whnf {
        branch: Arc<EnvBranch>,
        params: Vec<Arc<DName>>,
        expr: Arc<DExpr>,
        num_binders: usize,
    },
    IsDefEq {
        branch: Arc<EnvBranch>,
        params: Vec<Arc<DName>>,
        a: Arc<DExpr>,
        b: Arc<DExpr>,
        num_binders: usize,
    },
}

pub(crate) enum Reply {
    Added {
        new_branch: Arc<EnvBranch>,
        induct: Option<DInductResult>,
    },
    Term(Arc<DExpr>),
    Bool(bool),
    Err(DKernelError),
}

struct SessionState {
    input: Option<Input>,
    /// Outer import-root checkpoint kept open for the root session's lifetime (never committed).
    _root_cp: Option<leap_kernel::parse::Checkpoint>,
    memo: ToKernelMemo,
    current_branch_id: u64,
    checker_threads: NonZeroUsize,
}

static NEVER_CANCELLED: AtomicBool = AtomicBool::new(false);
/// Worker-thread-owned cancellation bridge for `leap_kernel::limits::with_limits`, which requires
/// `&'static AtomicBool`. Only written inside `SessionState::handle` (serialized on the single
/// worker thread) and signaled by `signal_worker_cancel(req_id)` when `ACTIVE_WORKER_REQ_ID == req_id`.
static WORKER_CANCEL: AtomicBool = AtomicBool::new(false);
static ACTIVE_WORKER_REQ_ID: AtomicU64 = AtomicU64::new(0);

pub(crate) fn signal_worker_cancel(req_id: u64) {
    if req_id != 0 && ACTIVE_WORKER_REQ_ID.load(Ordering::Acquire) == req_id {
        WORKER_CANCEL.store(true, Ordering::Release);
    }
}

struct WorkerCancelGuard;

impl WorkerCancelGuard {
    fn enter(req_id: u64, cancel: &AtomicBool) -> Self {
        WORKER_CANCEL.store(false, Ordering::Release);
        ACTIVE_WORKER_REQ_ID.store(req_id, Ordering::Release);
        if cancel.load(Ordering::Acquire) {
            WORKER_CANCEL.store(true, Ordering::Release);
        }
        Self
    }
}

impl Drop for WorkerCancelGuard {
    fn drop(&mut self) {
        ACTIVE_WORKER_REQ_ID.store(0, Ordering::Release);
        WORKER_CANCEL.store(false, Ordering::Release);
    }
}

impl SessionState {
    fn new() -> Self {
        let n = std::thread::available_parallelism()
            .map_or(1, |n| n.get().clamp(1, 4));
        Self {
            input: None,
            _root_cp: None,
            memo: ToKernelMemo::default(),
            current_branch_id: 0,
            checker_threads: NonZeroUsize::new(n).unwrap(),
        }
    }

    fn discard(&mut self) {
        self._root_cp = None;
        self.input = None;
        self.memo.clear();
        self.current_branch_id = 0;
    }

    /// Build a fresh no-import root session using `Input::new_root` + `enter_root_view`, keeping
    /// the outer checkpoint open for the root's lifetime (never committed or published).
    fn reset(&mut self) -> Result<(), DKernelError> {
        self.discard();
        let mut k = Input::new_root(self.checker_threads);
        let root_cp = k.checkpoint().map_err(|e| DKernelError::Other(e.to_string()))?;
        if let Err(e) = k.enter_root_view(0, "Root", &[], &[], true, &[]) {
            let _ = k.rollback(root_cp);
            return Err(DKernelError::Other(e.to_string()));
        }
        self._root_cp = Some(root_cp);
        self.input = Some(k);
        self.current_branch_id = 0;
        Ok(())
    }

    /// Synchronize the live `Input` to `target`, replaying any missing steps (including provisional
    /// unchecked declarations) through the checked route (`declare` + `commit_checkpoint`) under
    /// the request's limits and cancellation flag.
    fn sync_to(
        &mut self,
        target: &EnvBranch,
        lim: LimitsSpec,
        cancel: &'static AtomicBool,
    ) -> Result<(), DKernelError> {
        if cancel.load(Ordering::Acquire) {
            return Err(DKernelError::Interrupted);
        }
        if self.input.is_some() && self.current_branch_id == target.id {
            return Ok(());
        }
        let steps = if self.input.is_some() {
            if let Some(suffix) = target.suffix_after(self.current_branch_id) {
                suffix
            } else {
                self.reset()?;
                target.path_from_root()
            }
        } else {
            self.reset()?;
            target.path_from_root()
        };

        for (step_id, decl) in steps {
            if cancel.load(Ordering::Acquire) {
                return Err(DKernelError::Interrupted);
            }
            let Some(k) = self.input.as_mut() else {
                unreachable!();
            };
            let cp = match k.checkpoint() {
                Ok(cp) => cp,
                Err(e) => {
                    let msg = e.to_string();
                    self.discard();
                    return Err(DKernelError::Other(msg));
                }
            };
            let r = limits::with_limits(lim.heartbeats, lim.max_rec_depth, cancel, || {
                self.memo
                    .declare_dto(k, &decl)
                    .and_then(|()| k.commit_checkpoint(&cp).map_err(DeclareErr::from))
            });
            if cancel.load(Ordering::Acquire) && r.is_ok() {
                // `commit_checkpoint` closed `cp` and advanced `input`; discard before reporting
                // cancellation so `current_branch_id` and `input` stay consistent.
                self.discard();
                return Err(DKernelError::Interrupted);
            }
            if let Err(err) = r {
                let ke = match err {
                    DeclareErr::Client(ke) => ke,
                    DeclareErr::Kernel(err) => {
                        let mut fk = FromKernelMemo::default();
                        fk.error(k, &err, &self.memo.binder_names)
                    }
                };
                if k.rollback(cp).is_err() {
                    self.discard();
                } else {
                    self.memo.clear();
                }
                return Err(ke);
            }
            self.current_branch_id = step_id;
        }
        Ok(())
    }

    /// Run a read-only kernel query inside a nested checkpoint and roll back afterwards so
    /// query terms are never permanently interned in `Input`.
    fn with_query_checkpoint<F>(&mut self, branch: &EnvBranch, f: F) -> Reply
    where
        F: FnOnce(&mut Input, &mut ToKernelMemo) -> Reply,
    {
        if let Err(e) = self.sync_to(branch, LimitsSpec::unlimited(), &NEVER_CANCELLED) {
            return Reply::Err(e);
        }
        let Some(k) = self.input.as_mut() else {
            return Reply::Err(DKernelError::Other("kernel session unavailable".into()));
        };
        let cp = match k.checkpoint() {
            Ok(cp) => cp,
            Err(e) => {
                let msg = e.to_string();
                self.discard();
                return Reply::Err(DKernelError::Other(msg));
            }
        };
        let reply = f(k, &mut self.memo);
        if k.rollback(cp).is_err() {
            self.discard();
        } else {
            self.memo.clear();
        }
        reply
    }

    fn handle(&mut self, req: Request) -> Reply {
        match req {
            Request::AddDecl { branch, decl, limits: lim, req_id, cancel } => {
                let _wguard = WorkerCancelGuard::enter(req_id, &cancel);
                if WORKER_CANCEL.load(Ordering::Acquire) {
                    return Reply::Err(DKernelError::Interrupted);
                }
                if let Err(e) = self.sync_to(&branch, lim, &WORKER_CANCEL) {
                    return Reply::Err(e);
                }
                if WORKER_CANCEL.load(Ordering::Acquire) {
                    return Reply::Err(DKernelError::Interrupted);
                }
                let Some(k) = self.input.as_mut() else {
                    return Reply::Err(DKernelError::Other("kernel session unavailable".into()));
                };
                let cp = match k.checkpoint() {
                    Ok(cp) => cp,
                    Err(e) => {
                        let msg = e.to_string();
                        self.discard();
                        return Reply::Err(DKernelError::Other(msg));
                    }
                };
                let res = limits::with_limits(lim.heartbeats, lim.max_rec_depth, &WORKER_CANCEL, || {
                    self.memo
                        .declare_dto(k, &decl)
                        .and_then(|()| k.commit_checkpoint(&cp).map_err(DeclareErr::from))
                });
                if WORKER_CANCEL.load(Ordering::Acquire) && res.is_ok() {
                    // `commit_checkpoint` already closed `cp` and advanced `input`; discard so
                    // the next request rebuilds cleanly from the last reported branch.
                    self.discard();
                    return Reply::Err(DKernelError::Interrupted);
                }
                if let Err(err) = res {
                    let ke = match err {
                        DeclareErr::Client(ke) => ke,
                        DeclareErr::Kernel(err) => {
                            let mut fk = FromKernelMemo::default();
                            fk.error(k, &err, &self.memo.binder_names)
                        }
                    };
                    if k.rollback(cp).is_err() {
                        self.discard();
                    } else {
                        self.memo.clear();
                    }
                    return Reply::Err(ke);
                }
                let induct = if let DDecl::Inductive { ref types, .. } = decl {
                    let mut fk = FromKernelMemo::default();
                    match fk.read_inductive_block(k, &mut self.memo, types) {
                        Ok(res) => Some(res),
                        Err(e) => {
                            // `input` already committed past `current_branch_id`; discard before returning.
                            self.discard();
                            return Reply::Err(e);
                        }
                    }
                } else {
                    None
                };
                let new_branch = EnvBranch::extend(branch, decl, true);
                self.current_branch_id = new_branch.id;
                Reply::Added { new_branch, induct }
            }
            Request::Check { branch, params, expr, num_binders } => {
                self.with_query_checkpoint(&branch, |k, memo| {
                    let kparams: Vec<u32> = params.iter().map(|p| memo.name(k, p)).collect();
                    let ke = match memo.expr(k, &expr) {
                        Ok(ke) => ke,
                        Err(e) => return Reply::Err(e),
                    };
                    match k.infer_under(kparams, ke, num_binders) {
                        Ok(ty) => {
                            let mut fk = FromKernelMemo::default();
                            let dty = fk.expr(k, ty, &memo.binder_names);
                            Reply::Term(dty)
                        }
                        Err(err) => {
                            let mut fk = FromKernelMemo::default();
                            let ke = fk.error(k, &err, &memo.binder_names);
                            Reply::Err(ke)
                        }
                    }
                })
            }
            Request::Whnf { branch, params, expr, num_binders } => {
                self.with_query_checkpoint(&branch, |k, memo| {
                    let kparams: Vec<u32> = params.iter().map(|p| memo.name(k, p)).collect();
                    let ke = match memo.expr(k, &expr) {
                        Ok(ke) => ke,
                        Err(e) => return Reply::Err(e),
                    };
                    match k.whnf_under(kparams, ke, num_binders) {
                        Ok(w) => {
                            let mut fk = FromKernelMemo::default();
                            let dw = fk.expr(k, w, &memo.binder_names);
                            Reply::Term(dw)
                        }
                        Err(err) => {
                            let mut fk = FromKernelMemo::default();
                            let ke = fk.error(k, &err, &memo.binder_names);
                            Reply::Err(ke)
                        }
                    }
                })
            }
            Request::IsDefEq { branch, params, a, b, num_binders } => {
                self.with_query_checkpoint(&branch, |k, memo| {
                    let kparams: Vec<u32> = params.iter().map(|p| memo.name(k, p)).collect();
                    let ka = match memo.expr(k, &a) {
                        Ok(ka) => ka,
                        Err(e) => return Reply::Err(e),
                    };
                    let kb = match memo.expr(k, &b) {
                        Ok(kb) => kb,
                        Err(e) => return Reply::Err(e),
                    };
                    match k.is_def_eq_under(kparams, ka, kb, num_binders) {
                        Ok(eq) => Reply::Bool(eq),
                        Err(err) => {
                            let mut fk = FromKernelMemo::default();
                            let ke = fk.error(k, &err, &memo.binder_names);
                            Reply::Err(ke)
                        }
                    }
                })
            }
        }
    }
}

struct KernelWorker {
    tx: mpsc::SyncSender<(Request, mpsc::SyncSender<Reply>)>,
}

static KERNEL_WORKER: OnceLock<Mutex<KernelWorker>> = OnceLock::new();

fn worker() -> &'static Mutex<KernelWorker> {
    KERNEL_WORKER.get_or_init(|| {
        let _ = limits::configure(Rules {});
        let (tx, rx) = mpsc::sync_channel::<(Request, mpsc::SyncSender<Reply>)>(1);
        std::thread::Builder::new()
            .name("leap-exe-kernel".to_owned())
            .stack_size(1024 * 1024 * 1024)
            .spawn(move || {
                let _ = limits::configure(Rules {});
                let mut state = SessionState::new();
                while let Ok((req, reply_tx)) = rx.recv() {
                    let reply = state.handle(req);
                    let _ = reply_tx.send(reply);
                }
            })
            .expect("spawn 1 GiB-stack kernel worker thread");
        Mutex::new(KernelWorker { tx })
    })
}

/// Submit one synchronous request to the dedicated kernel worker thread.
pub(crate) fn run_request(req: Request) -> Reply {
    let guard = worker().lock().unwrap();
    let (rtx, rrx) = mpsc::sync_channel(1);
    guard.tx.send((req, rtx)).expect("send request to kernel worker");
    rrx.recv().expect("receive reply from kernel worker")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dto::{DCtor, DInductive, DLevel, DSignature};
    use num_bigint::BigUint;

    fn run_on_big_stack<F: FnOnce() + Send + 'static>(f: F) {
        std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn(f)
            .unwrap()
            .join()
            .unwrap();
    }

    fn dname(parts: &[&str]) -> Arc<DName> {
        let mut n = DName::root();
        for p in parts {
            n = DName::str(n, p);
        }
        n
    }

    #[test]
    fn root_view_branches_copied_inductive_literals_and_copy_guard() {
        run_on_big_stack(|| {
            let mut st = SessionState::new();
            let empty = EnvBranch::empty();
            let prop = Arc::new(DExpr::Sort(Arc::new(DLevel::Zero)));
            let type0 = Arc::new(DExpr::Sort(Arc::new(DLevel::Succ(Arc::new(DLevel::Zero)))));
            let type1 = Arc::new(DExpr::Sort(Arc::new(DLevel::Succ(Arc::new(DLevel::Succ(Arc::new(DLevel::Zero)))))));
            let lim = || LimitsSpec::unlimited();
            let nocancel = || Arc::new(AtomicBool::new(false));

            // 1. Sibling branches: `axiom Nat : Type`, `Prop`, `Type 1`.
            let Reply::Added { new_branch: b_type, .. } = st.handle(Request::AddDecl {
                branch: Arc::clone(&empty),
                decl: DDecl::Axiom { sig: DSignature { name: dname(&["Nat"]), params: vec![], ty: Arc::clone(&type0) }, unsafe_: false },
                limits: lim(),
                req_id: 0,
                cancel: nocancel(),
            }) else { panic!("axiom Nat : Type failed") };

            let Reply::Added { new_branch: b_prop, .. } = st.handle(Request::AddDecl {
                branch: Arc::clone(&empty),
                decl: DDecl::Axiom { sig: DSignature { name: dname(&["Nat"]), params: vec![], ty: Arc::clone(&prop) }, unsafe_: false },
                limits: lim(),
                req_id: 0,
                cancel: nocancel(),
            }) else { panic!("axiom Nat : Prop failed") };

            let Reply::Added { new_branch: b_type1, .. } = st.handle(Request::AddDecl {
                branch: Arc::clone(&empty),
                decl: DDecl::Axiom { sig: DSignature { name: dname(&["Nat"]), params: vec![], ty: Arc::clone(&type1) }, unsafe_: false },
                limits: lim(),
                req_id: 0,
                cancel: nocancel(),
            }) else { panic!("axiom Nat : Type 1 failed") };

            assert!(matches!(st.handle(Request::Check {
                branch: Arc::clone(&b_type), params: vec![], expr: Arc::new(DExpr::Const(dname(&["Nat"]), vec![])), num_binders: 0
            }), Reply::Term(t) if matches!(*t, DExpr::Sort(_))));
            assert!(matches!(st.handle(Request::Check {
                branch: Arc::clone(&b_prop), params: vec![], expr: Arc::new(DExpr::Const(dname(&["Nat"]), vec![])), num_binders: 0
            }), Reply::Term(t) if matches!(*t, DExpr::Sort(_))));
            assert!(matches!(st.handle(Request::Check {
                branch: Arc::clone(&b_type1), params: vec![], expr: Arc::new(DExpr::Const(dname(&["Nat"]), vec![])), num_binders: 0
            }), Reply::Term(t) if matches!(*t, DExpr::Sort(_))));

            // 2. Copied canonical inductive `Nat` + recursor read-back with display names.
            let nat_c = Arc::new(DExpr::Const(dname(&["Nat"]), vec![]));
            let Reply::Added { new_branch: b_ind, induct: Some(ind) } = st.handle(Request::AddDecl {
                branch: Arc::clone(&empty),
                decl: DDecl::Inductive {
                    lparams: vec![],
                    nparams: 0,
                    unsafe_: false,
                    types: vec![DInductive {
                        name: dname(&["Nat"]),
                        ty: Arc::clone(&type0),
                        indices: 0,
                        ctors: vec![
                            DCtor { name: dname(&["Nat", "zero"]), ty: Arc::clone(&nat_c), fields: 0 },
                            DCtor {
                                name: dname(&["Nat", "succ"]),
                                ty: Arc::new(DExpr::Pi(dname(&["n"]), 0, Arc::clone(&nat_c), Arc::clone(&nat_c))),
                                fields: 1,
                            },
                        ],
                    }],
                },
                limits: lim(),
                req_id: 0,
                cancel: nocancel(),
            }) else { panic!("copied inductive Nat failed") };
            assert_eq!(ind.inductives[0].name, dname(&["Nat"]));
            assert_eq!(ind.recursors.len(), 1);
            assert_eq!(ind.recursors[0].name, dname(&["Nat", "rec"]));
            assert!(!ind.recursors[0].name.has_copy_component());

            // 3. Literals are refused over root's `Nat` (both axiom and canonical inductive).
            assert!(matches!(
                st.handle(Request::Check { branch: Arc::clone(&b_type), params: vec![], expr: Arc::new(DExpr::Nat(BigUint::from(0u32))), num_binders: 0 }),
                Reply::Err(_)
            ));
            assert!(matches!(
                st.handle(Request::Check { branch: Arc::clone(&b_ind), params: vec![], expr: Arc::new(DExpr::Nat(BigUint::from(0u32))), num_binders: 0 }),
                Reply::Err(_)
            ));

            // 4. Client `_leap_copy` names cannot alias private copies or be declared, and parent stays usable.
            let fake_copy = Arc::new(DName::Num(DName::str(dname(&["Nat"]), "_leap_copy"), BigUint::from(1u32)));
            assert!(matches!(
                st.handle(Request::Check { branch: Arc::clone(&b_type), params: vec![], expr: Arc::new(DExpr::Const(Arc::clone(&fake_copy), vec![])), num_binders: 0 }),
                Reply::Err(DKernelError::UnknownConstant(n)) if n == fake_copy
            ));
            let Reply::Err(DKernelError::Other(msg)) = st.handle(Request::AddDecl {
                branch: Arc::clone(&b_type),
                decl: DDecl::Axiom { sig: DSignature { name: Arc::clone(&fake_copy), params: vec![], ty: Arc::clone(&type0) }, unsafe_: false },
                limits: lim(),
                req_id: 0,
                cancel: nocancel(),
            }) else { panic!("declaring existing _leap_copy copy name should return Other error") };
            assert!(msg.contains("_leap_copy"), "free-text error must not be stripped: {msg}");

            let other_copy = Arc::new(DName::Num(DName::str(dname(&["Foo"]), "_leap_copy"), BigUint::from(1u32)));
            let Reply::Err(DKernelError::Other(msg2)) = st.handle(Request::AddDecl {
                branch: Arc::clone(&b_type),
                decl: DDecl::Axiom { sig: DSignature { name: Arc::clone(&other_copy), params: vec![], ty: Arc::clone(&type0) }, unsafe_: false },
                limits: lim(),
                req_id: 0,
                cancel: nocancel(),
            }) else { panic!("declaring fresh _leap_copy name should return Other error") };
            assert!(msg2.contains("_leap_copy"), "free-text error must not be stripped: {msg2}");

            // Next valid operation on parent `b_type` succeeds cleanly.
            assert!(matches!(
                st.handle(Request::AddDecl {
                    branch: Arc::clone(&b_type),
                    decl: DDecl::Axiom { sig: DSignature { name: dname(&["afterGuard"]), params: vec![], ty: Arc::clone(&nat_c) }, unsafe_: false },
                    limits: lim(),
                    req_id: 0,
                    cancel: nocancel(),
                }),
                Reply::Added { .. }
            ));

            // 5. Per-request cancellation isolation: a cancelled request never affects an uncancelled sibling.
            let cancelled = Arc::new(AtomicBool::new(true));
            let uncancelled = Arc::new(AtomicBool::new(false));
            assert!(matches!(
                st.handle(Request::AddDecl {
                    branch: Arc::clone(&b_type),
                    decl: DDecl::Axiom { sig: DSignature { name: dname(&["canceledDecl"]), params: vec![], ty: Arc::clone(&nat_c) }, unsafe_: false },
                    limits: lim(),
                    req_id: 1,
                    cancel: Arc::clone(&cancelled),
                }),
                Reply::Err(DKernelError::Interrupted)
            ));
            assert!(matches!(
                st.handle(Request::AddDecl {
                    branch: Arc::clone(&b_type),
                    decl: DDecl::Axiom { sig: DSignature { name: dname(&["uncanceledDecl"]), params: vec![], ty: Arc::clone(&nat_c) }, unsafe_: false },
                    limits: lim(),
                    req_id: 2,
                    cancel: Arc::clone(&uncancelled),
                }),
                Reply::Added { .. }
            ));
            // `sync_to` also honors cancellation before replaying a provisional unchecked extension.
            let provisional = EnvBranch::extend(
                Arc::clone(&b_type),
                DDecl::Axiom { sig: DSignature { name: dname(&["provA"]), params: vec![], ty: Arc::clone(&type0) }, unsafe_: false },
                false,
            );
            assert!(matches!(
                st.handle(Request::AddDecl {
                    branch: Arc::clone(&provisional),
                    decl: DDecl::Axiom { sig: DSignature { name: dname(&["provB"]), params: vec![], ty: Arc::clone(&type0) }, unsafe_: false },
                    limits: lim(),
                    req_id: 3,
                    cancel: Arc::clone(&cancelled),
                }),
                Reply::Err(DKernelError::Interrupted)
            ));
        });
    }
}
