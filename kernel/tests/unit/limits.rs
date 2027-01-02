impl Limits {
    /// None left, for tests of a check that reaches its limit.
    pub(crate) const fn spent() -> Self {
        Limits { heartbeats: 0, ..Limits::none() }
    }
}

mod tests {
    use super::*;
    use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature};
    use crate::env::Hints;
    use crate::term::Node;

    #[test]
    fn replay_is_once_and_only_for_eligible_failures() {
        let hard = exceeded(Exceeded::FrameStore);
        let mut unchanged = Config::DEFAULT.scoped();
        assert!(!unchanged.replay(&hard, false));
        assert!(!unchanged.replay(&hard, true));
        let mut timed = Config::DEFAULT.scoped();
        assert!(timed.replay(&exceeded(Exceeded::Heartbeats), true));
        assert!(!timed.replay(&hard, true));
        let mut config = Config::DEFAULT.scoped();
        assert!(config.replay(&hard, true));
        assert!(!config.replay(&hard, true));
        let internal = Error::Internal(Diagnostic::resource(KernelException::ExcessiveMemory, "internal"));
        for error in [exceeded(Exceeded::Cancelled), internal] {
            let mut config = Config::DEFAULT.scoped();
            assert!(!config.replay(&error, true));
            assert!(!config.replay(&hard, true));
        }
    }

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
    fn cancellation_still_interrupts_a_spent_frame_budget() {
        static CANCELLED: AtomicBool = AtomicBool::new(true);
        let mut budget = Budget::from(Limits { cancel: CancelToken(&CANCELLED), ..Limits::none() });
        let error = budget.exhaust_frames();
        assert!(matches!(error.exception(), KernelException::ExcessiveMemory));
        assert!(matches!(budget.beat().unwrap_err().exception(), KernelException::Interrupted));
        assert!(matches!(budget.finish(Ok(())).unwrap_err().exception(), KernelException::Interrupted));
    }

    #[test]
    fn a_check_stops_at_its_limits() {
        static CANCELLED: AtomicBool = AtomicBool::new(true);
        assert!(declare_unfolding(0, &UNSET).is_ok());
        assert!(declare_unfolding(1000, &UNSET).is_ok());
        let timeout = declare_unfolding(1, &UNSET).unwrap_err();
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

    #[test]
    fn nested_package_replay_preserves_the_parent_transaction() {
        let export = crate::fixtures::text!("tests/NestedFresh");
        std::thread::Builder::new().stack_size(crate::parse::STACK_BYTES).spawn(move || {
            let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
            let before = input.name_count();
            let checkpoint = input.checkpoint().unwrap();
            input.read(export.as_bytes(), None).unwrap();
            input.flush().unwrap();
            let name = input.env.name_map()["NestedFresh"];
            assert!(input.declared(name));
            input.rollback(checkpoint).unwrap();
            assert_eq!(input.name_count(), before);
            assert!(!input.env.name_map().contains_key("NestedFresh"));
            input.read(export.as_bytes(), None).unwrap();
            input.flush().unwrap();
            assert_eq!(input.env.name_map()["NestedFresh"], name);
            assert!(input.declared(name));
        }).unwrap().join().unwrap();
    }

    #[test]
    fn optional_native_range_failures_leave_the_head_free_to_unfold() {
        std::thread::Builder::new().stack_size(crate::parse::STACK_BYTES).spawn(|| {
            for export in [
                crate::fixtures::text!("tests/probe-box"),
                crate::fixtures::text!("tests/Box"),
                crate::fixtures::text!("tests/ShortBox"),
                crate::fixtures::text!("tests/checkDiscard"),
                crate::fixtures::text!("tests/shortDiscard"),
                crate::fixtures::text!("tests/shortShift"),
                crate::fixtures::text!("tests/FreshBox"),
                crate::fixtures::text!("tests/fresh"),
                crate::fixtures::text!("tests/queued"),
                crate::fixtures::text!("tests/queuedEq"),
                crate::fixtures::text!("tests/seedWarm-warmOnly"),
                crate::fixtures::text!("tests/seedAnd-combo2"),
                crate::fixtures::text!("tests/firstWarm-queuedEq"),
            ] {
                let input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
                input.read_and_check(export.as_bytes(), None).0.unwrap();
            }
            // The nested probe in checkDiscard times out during its retry. The
            // original order can finish with the same heartbeat limit.
            let export = crate::fixtures::text!("tests/checkDiscard");
            let input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
            with_limits(2100, 0, &UNSET, || input.read_and_check(export.as_bytes(), None).0).unwrap();
            let export = crate::fixtures::text!("tests/checkBeats");
            let input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
            with_limits(2100, 0, &UNSET, || input.read_and_check(export.as_bytes(), None).0).unwrap();
        }).unwrap().join().unwrap();
    }

    #[test]
    fn discarded_fields_do_not_force_the_surrounding_arithmetic() {
        std::thread::Builder::new().stack_size(crate::parse::STACK_BYTES).spawn(|| {
            let check = |export: &str| {
                let input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
                with_limits(1_000_000, 6300, &UNSET, || input.read_and_check(export.as_bytes(), None).0)
            };
            check(crate::fixtures::text!("tests/slices/discard")).unwrap();

            // Change the selected scale in the conclusion, preserving the proof.
            let export = crate::fixtures::text!("tests/changed-field");
            let constant = |name| format!(r#""const":{{"name":{},"us":[]}}"#, crate::fixtures::name_id(export, name));
            let original = constant("second");
            assert_eq!(export.matches(&original).count(), 1);
            let changed = export.replace(&original, &constant("changed"));
            let error = check(&changed).unwrap_err();
            assert!(matches!(error.exception(), KernelException::DeclTypeMismatch { .. }), "{error:?}");
        }).unwrap().join().unwrap();
    }

    #[test]
    fn compare_arguments_before_reducing_deep_subtraction() {
        static CANCELLED: AtomicBool = AtomicBool::new(true);
        let export = crate::fixtures::text!("tests/limits/probe-depth");
        std::thread::Builder::new().stack_size(crate::parse::STACK_BYTES).spawn(move || {
            let check = |beats, cancel| {
                let input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
                with_limits(beats, 6300, cancel, || input.read_and_check(export.as_bytes(), None).0)
            };
            // Unfolding hits the depth limit with the larger allowance and
            // the heartbeat limit with the smaller one.
            check(1_000_000_000, &UNSET).unwrap();
            check(75_000, &UNSET).unwrap();
            let timeout = check(1_000, &UNSET).unwrap_err();
            assert!(matches!(timeout.exception(), KernelException::DeterministicTimeout), "{timeout:?}");
            let interrupted = check(75_000, &CANCELLED).unwrap_err();
            assert!(matches!(interrupted.exception(), KernelException::Interrupted), "{interrupted:?}");
        }).unwrap().join().unwrap();
    }
}

#[test]
fn configure_is_idempotent_and_preserved_across_threads_and_with_limits() {
    static FLAG: AtomicBool = AtomicBool::new(false);
    configure(Rules {}).unwrap();
    configure(Rules {}).unwrap();
    let main_cfg = Limits::declaring().config;
    std::thread::spawn(move || {
        let thread_cfg = Limits::declaring().config;
        assert_eq!(thread_cfg.nat_max_size, main_cfg.nat_max_size);
        assert!(thread_cfg.rules == main_cfg.rules);
        with_limits(10, 5, &FLAG, || {
            let scoped = Limits::declaring().config;
            assert_eq!(scoped.nat_max_size, main_cfg.nat_max_size);
            assert!(scoped.rules == main_cfg.rules);
        });
    }).join().unwrap();
}

#[test]
fn nat_size_matches_strtoull_with_end_check() {
    for text in [b"".as_slice(), b" ", b"+", b"-", b"16 ", b"0x10", b"16\xff", b"18446744073709551616x"] {
        assert_eq!(parse_nat_max_size(text), DEFAULT_NAT_MAX_SIZE, "{text:?}");
    }
    for (text, expected) in [
        ("0", 0), ("-0", 0), (" \t\n\x0b\x0c\r+016", 16), ("-1", u64::MAX),
        ("-18446744073709551615", 1), ("18446744073709551615", u64::MAX),
        ("18446744073709551616", u64::MAX), ("-18446744073709551616", u64::MAX),
    ] {
        assert_eq!(parse_nat_max_size(text.as_bytes()), expected, "{text}");
    }
}
