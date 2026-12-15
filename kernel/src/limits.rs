//! Lean's limits on a declaration check: the heartbeat budget, recursion depth and cancellation token `addDecl` passes.
//! As stock's kernel calls `check_system` when it infers a type, takes a weak head step or compares
//! two terms, the engine takes a heartbeat at each type inference, head reduction step and conversion step, from the
//! [`Budget`] it checks the declaration with. Once the budget is spent or the check is cancelled, every heartbeat fails,
//! and the check of the declaration fails with `deterministicTimeout` or `interrupted` whatever the engine made of the
//! failures: a limit only rejects.
use crate::error::{Diagnostic, Error, KernelException};
use std::cell::Cell;
use std::sync::atomic::{AtomicBool, Ordering};

static NEVER: AtomicBool = AtomicBool::new(false);

thread_local! {
    /// The limits of the declarations this thread declares.
    static DECLARING: Cell<Limits> = const { Cell::new(Limits::none()) };
}

#[derive(Clone, Copy)]
enum Exceeded { Heartbeats, Cancelled }

/// Declare with a budget of `heartbeats` and `max_rec_depth` for each declaration's check, none with 0,
/// cancelled once `cancel` is set (an async-signal-safe store, so a signal handler can set it): the checks of the
/// definitions, theorems, opaque constants and axioms `f` declares, on whichever thread checks them.
pub fn with_limits<T>(heartbeats: u64, max_rec_depth: u32, cancel: &'static AtomicBool, f: impl FnOnce() -> T) -> T {
    struct Restore(Limits);
    impl Drop for Restore {
        fn drop(&mut self) { DECLARING.set(self.0) }
    }
    let limits = Limits { heartbeats: if heartbeats == 0 { u64::MAX } else { heartbeats }, max_rec_depth, cancel: CancelToken(cancel) };
    let _restore = Restore(DECLARING.replace(limits));
    f()
}

/// A check's cancellation flag, which a signal handler can set while the check runs.
#[derive(Clone, Copy)]
pub(crate) struct CancelToken(&'static AtomicBool);

impl CancelToken {
    /// The flag no one sets.
    pub(crate) const fn never() -> Self {
        CancelToken(&NEVER)
    }

    /// Whether the flag is set at this poll: each poll reads it afresh, since a signal handler can set it between two.
    pub(crate) fn poll(&mut self) -> bool {
        self.0.load(Ordering::Relaxed)
    }
}

/// The limits of a declaration's check.
#[derive(Clone, Copy)]
pub(crate) struct Limits {
    heartbeats: u64,
    max_rec_depth: u32,
    cancel: CancelToken,
}

impl Limits {
    /// No limit and no cancellation.
    pub(crate) const fn none() -> Self {
        Limits { heartbeats: u64::MAX, max_rec_depth: 0, cancel: CancelToken::never() }
    }

    /// Those of the declarations this thread declares now.
    pub(crate) fn declaring() -> Self {
        DECLARING.get()
    }

    pub(crate) fn max_rec_depth(self) -> u32 {
        self.max_rec_depth
    }

    /// None left, for tests of a check that reaches its limit.
    #[cfg(test)]
    pub(crate) const fn spent() -> Self {
        Limits { heartbeats: 0, max_rec_depth: 0, cancel: CancelToken::never() }
    }
}

/// What is left of a check's limits: the heartbeats left, its cancellation flag, and the limit it reached.
pub(crate) struct Budget {
    left: u64,
    cancel: CancelToken,
    reached: Option<Exceeded>,
}

impl Budget {
    /// No limit: what an engine checks with outside a declaration's check.
    pub(crate) const fn unlimited() -> Self {
        Budget { left: u64::MAX, cancel: CancelToken::never(), reached: None }
    }

    /// `heartbeats` heartbeats, never cancelled.
    pub(crate) const fn fixed(heartbeats: u64) -> Self {
        Budget { left: heartbeats, cancel: CancelToken::never(), reached: None }
    }

    /// Finite allowance left when returning a declaration failure.
    pub(crate) fn remaining(&self) -> Option<u64> {
        (self.left != u64::MAX).then_some(self.left)
    }

    /// Spend what is left: every later heartbeat fails.
    pub(crate) fn stop(&mut self) {
        self.left = 0;
    }

    /// Whether every heartbeat fails from now on: the budget is spent, stopped or cancelled.
    pub(crate) fn spent(&self) -> bool {
        self.left == 0 || self.reached.is_some()
    }

    /// A declaration check's budget within `limits`.
    pub(crate) fn from(limits: Limits) -> Self {
        Budget { left: limits.heartbeats, cancel: limits.cancel, reached: None }
    }

    /// Take a heartbeat: the error that stops the check, if it is cancelled or its budget is spent.
    #[inline]
    pub(crate) fn beat(&mut self) -> Result<(), Error> {
        let limit = if self.cancel.poll() {
            Exceeded::Cancelled
        } else {
            match self.left {
                0 => Exceeded::Heartbeats,
                u64::MAX => return Ok(()),
                left => {
                    self.left = left - 1;
                    return Ok(());
                }
            }
        };
        self.reached = Some(limit);
        Err(exceeded(limit))
    }

    /// The check's verdict `r`, or the limit it reached, which overrides the verdict.
    pub(crate) fn finish<T>(&self, r: crate::check::Result<T>) -> crate::check::Result<T> {
        match self.reached {
            None => r,
            Some(limit) => Err(exceeded(limit)),
        }
    }
}

/// The NBE engine's nesting limit for a check. Lean permits sixteen kernel frames per configured
/// elaborator recursion level; the engine's physical ceiling still bounds its stack use.
pub(crate) fn recursion_limit(configured: u32, physical: u32) -> u32 {
    if configured == 0 { physical } else { physical.min(configured.saturating_mul(16)) }
}

fn exceeded(limit: Exceeded) -> Error {
    let (exception, message) = match limit {
        Exceeded::Heartbeats => (KernelException::DeterministicTimeout, "deterministic timeout"),
        Exceeded::Cancelled => (KernelException::Interrupted, "interrupted"),
    };
    Error::Unsupported(Diagnostic::resource(exception, message))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature};
    use crate::env::Hints;
    use crate::term::Node;

    /// A cancellation flag no test sets.
    static UNSET: AtomicBool = AtomicBool::new(false);

    /// `q : P (Nat.succ (Nat.succ Nat.zero)) := p` for `p : P two`, `two := Nat.succ (Nat.succ Nat.zero)`: a check that
    /// unfolds `two`, within `heartbeats`, cancelled with `cancel` set.
    fn declare_unfolding(heartbeats: u64, cancel: &'static AtomicBool) -> Result<(), crate::error::Error> {
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        let one = input.t.succ(0);
        let ty = input.t.node(Node::Sort(one));
        let [nat, zero, succ, two, pn, p, q] = ["Nat", "Nat.zero", "Nat.succ", "two", "P", "p", "q"].map(|n| input.env.name(n));
        let nt = input.t.constant(nat, &[]);
        let st = input.t.node(Node::Pi(nt, nt));
        let signature = |name, ty| Signature { name, params: vec![], ty };
        input.declare(Declaration::Inductive(InductiveBlock { params: 0, types: vec![Inductive {
            signature: signature(nat, ty), indices: 0, unsafe_: false,
            constructors: vec![Constructor { signature: signature(zero, nt), fields: 0, unsafe_: false },
                Constructor { signature: signature(succ, st), fields: 1, unsafe_: false }],
        }] })).unwrap();
        let (z, s) = (input.t.constant(zero, &[]), input.t.constant(succ, &[]));
        let literal = input.t.app(s, z);
        let literal = input.t.app(s, literal);
        input.declare(Declaration::Definition { signature: signature(two, nt), value: literal, hints: Hints::Regular(1), safety: Safety::Safe }).unwrap();
        let family = input.t.node(Node::Pi(nt, ty));
        input.declare(Declaration::Axiom { signature: signature(pn, family), unsafe_: false }).unwrap();
        let (pf, tf) = (input.t.constant(pn, &[]), input.t.constant(two, &[]));
        let pt = input.t.app(pf, tf);
        input.declare(Declaration::Axiom { signature: signature(p, pt), unsafe_: false }).unwrap();
        let qt = input.t.app(pf, literal);
        let value = input.t.constant(p, &[]);
        input.flush().unwrap();
        with_limits(heartbeats, 0, cancel, || input.declare(Declaration::Definition {
            signature: signature(q, qt), value, hints: Hints::Abbrev, safety: Safety::Safe,
        }))?;
        input.flush()
    }

    /// The limit decides a check's verdict even when the check continues past the failed heartbeat.
    #[test]
    fn a_reached_limit_overrides_the_verdict() {
        let mut budget = Budget::from(Limits::spent());
        assert!(budget.beat().is_err());
        let ignored = budget.finish(Ok(()));
        assert!(matches!(ignored.unwrap_err().exception(), KernelException::DeterministicTimeout));
        let mut budget = Budget::from(Limits::none());
        let r = budget.beat();
        assert!(budget.finish(r).is_ok());
    }

    #[test]
    fn a_declaration_refusal_returns_only_its_finite_remainder() {
        fn mismatch(limit: u64) -> Error {
            let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
            let name = input.env.name("bad");
            let one = input.t.succ(0);
            let ty = input.t.node(Node::Sort(one));
            let signature = Signature { name, params: vec![], ty };
            with_limits(limit, 0, &UNSET, || input.declare(Declaration::Definition {
                signature, value: ty, hints: Hints::Abbrev, safety: Safety::Safe,
            })).and_then(|()| input.flush()).unwrap_err()
        }
        let unlimited = mismatch(0);
        assert!(matches!(unlimited.exception(), KernelException::DeclTypeMismatch { .. }));
        assert_eq!(unlimited.remaining_heartbeats(), None);
        let charge = 1000 - mismatch(1000).remaining_heartbeats().unwrap();
        assert!(charge > 0);
        let last = mismatch(charge);
        assert!(matches!(last.exception(), KernelException::DeclTypeMismatch { .. }));
        assert_eq!(last.remaining_heartbeats(), Some(0));
        assert_eq!(mismatch(charge + 1).remaining_heartbeats(), Some(1));
    }

    #[test]
    fn a_check_stops_at_its_limits() {
        static CANCELLED: AtomicBool = AtomicBool::new(true);
        assert!(declare_unfolding(0, &UNSET).is_ok());
        assert!(declare_unfolding(1000, &UNSET).is_ok());
        let timeout = declare_unfolding(1, &UNSET).unwrap_err();
        assert_eq!(timeout.remaining_heartbeats(), Some(0));
        let cancelled = declare_unfolding(1000, &CANCELLED).unwrap_err();
        assert!(matches!(cancelled.exception(), KernelException::Interrupted));
        assert_eq!(cancelled.remaining_heartbeats(), Some(1000));
        assert!(matches!(timeout.exception(), KernelException::DeterministicTimeout), "{timeout:?}");
        let interrupted = declare_unfolding(0, &CANCELLED).unwrap_err();
        assert!(matches!(interrupted.exception(), KernelException::Interrupted), "{interrupted:?}");
    }

    /// A declaration check uses the recursion limit captured when it was submitted, including
    /// when the check runs on a different thread from the declaration call.
    fn declare_deep_value(max_rec_depth: u32, wide_spine: bool) -> Result<(), crate::error::Error> {
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        let one = input.t.succ(0);
        let ty = input.t.node(Node::Sort(one));
        let [nat, zero, succ, f, result] = ["Nat", "Nat.zero", "Nat.succ", "f", "result"].map(|n| input.env.name(n));
        let nt = input.t.constant(nat, &[]);
        let st = input.t.node(Node::Pi(nt, nt));
        let signature = |name, ty| Signature { name, params: vec![], ty };
        input.declare(Declaration::Inductive(InductiveBlock { params: 0, types: vec![Inductive {
            signature: signature(nat, ty), indices: 0, unsafe_: false,
            constructors: vec![Constructor { signature: signature(zero, nt), fields: 0, unsafe_: false },
                Constructor { signature: signature(succ, st), fields: 1, unsafe_: false }],
        }] }))?;
        let z = input.t.constant(zero, &[]);
        let value = if wide_spine {
            let mut ft = nt;
            for _ in 0..32 { ft = input.t.node(Node::Pi(nt, ft)); }
            input.declare(Declaration::Axiom { signature: signature(f, ft), unsafe_: false })?;
            let mut value = input.t.constant(f, &[]);
            for _ in 0..32 { value = input.t.app(value, z); }
            value
        } else {
            let s = input.t.constant(succ, &[]);
            let mut value = z;
            for _ in 0..32 { value = input.t.app(s, value); }
            value
        };
        input.flush()?;
        with_limits(0, max_rec_depth, &UNSET, || input.declare(Declaration::Definition {
            signature: signature(result, nt), value, hints: Hints::Opaque, safety: Safety::Safe,
        }))?;
        input.flush()
    }

    #[test]
    fn recursion_limit_bounds_nested_arguments_and_application_spines() {
        for wide_spine in [false, true] {
            assert!(declare_deep_value(0, wide_spine).is_ok());
            let error = declare_deep_value(1, wide_spine).unwrap_err();
            assert!(matches!(error.exception(), KernelException::DeepRecursion), "{error:?}");
        }
    }
}
