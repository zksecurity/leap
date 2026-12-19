include!("modules.rs");
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

/// The command-line checker. Its helpers are items of `main`, which the extraction takes as one opaque declaration.
fn main() {
    use std::io::{BufRead, Read, Write};

    /// The process status for a check or setup failure. The Arena reserves 0, 1 and 2 for checker verdicts.
    const FAILURE: i32 = 3;

    /// The rule set for each Lean release whose exports `leap-kernel` checks, by exact `meta.lean.version`: the
    /// releases' structure eta and `Nat.bitwise` recursion lemma, established from each release's source and
    /// elaboration. Any other version is declined.
    const VERSIONS: [(&str, limits::Rules); 6] = [
        ("4.29.1", limits::Rules::LEAN_4_36),
        ("4.33.0", limits::Rules::LEAN_4_36),
        ("4.34.1", limits::Rules::LEAN_4_36),
        ("4.35.0", limits::Rules::LEAN_4_36),
        ("4.36.0", limits::Rules::LEAN_4_36),
        ("4.37.0", limits::Rules::LEAN_4_37),
    ];

    /// Every rule set in `VERSIONS`, by the release it is named after. An export without `meta.lean.version` gets a
    /// verdict only when all of them give it.
    const PRESETS: [(&str, limits::Rules); 2] = [("4.36.0", limits::Rules::LEAN_4_36), ("4.37.0", limits::Rules::LEAN_4_37)];

    /// The argument that makes a process the consensus check under one rule set: the first and only argument
    /// `leap-kernel` takes. The child refuses versioned input and answers with `CHILD_STATUS` plus the verdict class.
    const CHILD_ARG: &str = "--consensus-child=";
    const CHILD_STATUS: i32 = 10;

    /// What the metadata record says about the rules to check an export with.
    enum Selection {
        /// `meta.lean` is absent, or has no `version`.
        Absent,
        /// A version in `VERSIONS`.
        Version(String, limits::Rules),
        /// A present `meta.lean` or `meta.lean.version` that selects no rule set, and why.
        Declined(String),
    }

    /// The library's check of the first line, which must be the metadata record, then the rules it selects.
    fn select(line: &[u8]) -> check::Result<Selection> {
        if line.is_empty() {
            return Err("missing metadata".into());
        }
        let line = line.strip_suffix(b"\n").unwrap_or(line);
        let mut doc = json::Document::default();
        let selection = (|| -> check::Result<Selection> {
            let text = std::str::from_utf8(line).map_err(|_| "input is not valid UTF-8")?;
            let record = ingest::decode(&mut doc, text)?;
            let ingest::Record::Other(value) = record else {
                return parse::metadata(record).map(|()| Selection::Absent);
            };
            parse::metadata(ingest::Record::Other(value))?;
            let Some(lean) = value.field("meta")?.get("lean") else {
                return Ok(Selection::Absent);
            };
            if !lean.is_object() {
                return Ok(Selection::Declined("meta.lean is not an object".into()));
            }
            let Some(version) = lean.get("version") else {
                return Ok(Selection::Absent);
            };
            let Ok(version) = version.as_str() else {
                return Ok(Selection::Declined("meta.lean.version is not a string".into()));
            };
            Ok(match VERSIONS.iter().find(|(v, _)| *v == version) {
                Some(&(_, rules)) => Selection::Version(version.into_owned(), rules),
                None => Selection::Declined(format!(
                    "Lean version {version:?} (meta.lean.version) has no kernel rule set; supported: {}",
                    VERSIONS.map(|(v, _)| v).join(", ")
                )),
            })
        })();
        selection.map_err(|e| e.context("line 1"))
    }

    fn preset_name(rules: limits::Rules) -> &'static str {
        PRESETS.iter().find(|(_, r)| *r == rules).map(|(name, _)| *name).unwrap()
    }

    /// The export as the library reads it, recording a failure to read it as a host failure (`ingest::HOST_FAILURE`).
    struct HostRead<R>(R);

    impl<R: Read> Read for HostRead<R> {
        fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
            loop {
                #[cfg(feature = "fault-injection")]
                let result = if ingest::injected("read") { Err(std::io::Error::other("injected read failure")) } else { self.0.read(buf) };
                #[cfg(not(feature = "fault-injection"))]
                let result = self.0.read(buf);
                match result {
                    // An interrupted read is retried, as the library's reader would otherwise take it for a failure.
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(e) => {
                        ingest::note_host_failure();
                        return Err(e);
                    }
                    Ok(n) => return Ok(n),
                }
            }
        }
    }

    /// Check the export `first` then `rest` under `rules` on a checker thread, reporting as the library does: its
    /// verdict status.
    fn check(threads: std::num::NonZeroUsize, rules: limits::Rules, first: Vec<u8>, rest: impl Read + Send + 'static) -> i32 {
        if let Err(error) = limits::configure(rules) {
            eprintln!("{error}");
            std::process::exit(FAILURE);
        }
        let worker = std::thread::Builder::new()
            .name("commit".into())
            .stack_size(parse::STACK_BYTES)
            .spawn(move || {
                let input = parse::Input::new(threads);
                // The export's size, when standard input is a file.
                let size = std::fs::metadata("/dev/stdin")
                    .ok()
                    .filter(|m| m.is_file())
                    .map(|m| m.len());
                let (r, count) = input.read_and_check(HostRead(std::io::Cursor::new(first).chain(rest)), size);
                let status = verified_driver::status(r.as_ref().err());
                match r {
                    Ok(()) => eprintln!("checked {count} declaration groups ({threads} threads configured)"),
                    Err(e) => eprintln!("{e}"),
                }
                status
            })
            .unwrap_or_else(|error| {
                eprintln!("cannot create checker thread: {error}");
                std::process::exit(FAILURE)
            });
        let status = worker.join().unwrap_or(FAILURE);
        // After the check's threads are joined: a host failure is not a verdict, whatever the check made of it.
        if ingest::HOST_FAILURE.load(std::sync::atomic::Ordering::SeqCst) {
            eprintln!("the host failed while checking the export, so it has no verdict");
            std::process::exit(FAILURE);
        }
        status
    }

    /// One rule set's verdict on the buffered export: its class (0, 1 or 2) and its report.
    fn consensus_child(rules: &str, export: &[u8]) -> Result<(i32, String), String> {
        let exe = std::env::current_exe().map_err(|e| format!("cannot locate leap-kernel: {e}"))?;
        let mut child = std::process::Command::new(exe)
            .arg(format!("{CHILD_ARG}{rules}"))
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .map_err(|e| format!("cannot start the check under Lean {rules}'s rules: {e}"))?;
        let mut stdin = child.stdin.take().unwrap();
        let output = std::thread::scope(|scope| {
            let writer = scope.spawn(move || stdin.write_all(export));
            let output = child.wait_with_output();
            (writer.join(), output)
        });
        let (written, output) = output;
        let output = output.map_err(|e| format!("the check under Lean {rules}'s rules failed: {e}"))?;
        let report = String::from_utf8_lossy(&output.stderr).trim_end().to_owned();
        match written {
            Ok(Ok(())) => {}
            Ok(Err(e)) => return Err(format!("cannot send the export to the check under Lean {rules}'s rules: {e}\n{report}")),
            Err(_) => return Err(format!("cannot send the export to the check under Lean {rules}'s rules\n{report}")),
        }
        match output.status.code() {
            Some(code) if (CHILD_STATUS..CHILD_STATUS + 3).contains(&code) => Ok((code - CHILD_STATUS, report)),
            _ => Err(format!("the check under Lean {rules}'s rules failed ({})\n{report}", output.status)),
        }
    }

    /// Check an export without `meta.lean.version` under every rule set, each in its own process on the same bytes: the
    /// verdict when they all give it, else a decline.
    fn consensus(export: Vec<u8>) -> i32 {
        let mut results = Vec::new();
        for (name, _) in PRESETS {
            match consensus_child(name, &export) {
                Ok(result) => results.push((name, result)),
                Err(error) => {
                    eprintln!("{error}");
                    return FAILURE;
                }
            }
        }
        let class = results[0].1.0;
        let agree = results.iter().all(|(_, (c, _))| *c == class);
        let names = PRESETS.map(|(name, _)| format!("Lean {name}")).join(" and ");
        if agree {
            eprintln!("meta.lean.version is absent; this is the verdict of the kernel rules of both {names}");
        } else {
            eprintln!("meta.lean.version is absent and the kernel rules of {names} disagree, so the export is declined");
        }
        let report = &results[0].1.1;
        if agree && results.iter().all(|(_, (_, r))| r == report) {
            eprintln!("{report}");
        } else {
            for (name, (c, report)) in &results {
                let verdict = ["accepted", "rejected", "declined"][*c as usize];
                eprintln!("Lean {name} rules ({verdict}): {report}");
            }
        }
        if agree { class } else { 2 }
    }

    fn usage() -> ! {
        eprintln!("usage: leap-kernel < export.ndjson");
        std::process::exit(FAILURE);
    }

    let report = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        report(info);
        std::process::exit(FAILURE);
    }));

    let mut args = std::env::args_os().skip(1);
    let child = match (args.next(), args.next()) {
        (None, _) => None,
        (Some(arg), None) => {
            let rules = arg.to_str().and_then(|a| a.strip_prefix(CHILD_ARG));
            match PRESETS.iter().find(|(name, _)| Some(*name) == rules) {
                Some(&(_, rules)) => Some(rules),
                None => usage(),
            }
        }
        _ => usage(),
    };
    let threads = match std::env::var("KERNEL_THREADS") {
        Ok(v) => v.parse::<std::num::NonZeroUsize>().unwrap_or_else(|_| {
            eprintln!("KERNEL_THREADS must be a positive integer");
            std::process::exit(FAILURE)
        }),
        Err(_) => std::thread::available_parallelism().unwrap_or(std::num::NonZeroUsize::MIN),
    };
    let mut stdin = std::io::BufReader::with_capacity(1 << 16, std::io::stdin());
    let mut first = Vec::new();
    if let Err(error) = stdin.read_until(b'\n', &mut first) {
        eprintln!("cannot read the export: {error}");
        std::process::exit(FAILURE);
    }
    let selection = match select(&first) {
        Ok(selection) => selection,
        Err(error) => {
            eprintln!("{error}");
            let status = verified_driver::status(Some(&error));
            std::process::exit(if child.is_some() { CHILD_STATUS + status } else { status });
        }
    };
    let status = match (child, selection) {
        (Some(rules), Selection::Absent) => {
            let status = check(threads, rules, first, stdin);
            // A check that stops early leaves the rest of the export unread; the parent sends all of it, so read it to
            // the end rather than close the pipe under the parent's write.
            if let Err(error) = std::io::copy(&mut std::io::stdin().lock(), &mut std::io::sink()) {
                eprintln!("cannot read the export: {error}");
                std::process::exit(FAILURE);
            }
            CHILD_STATUS + status
        }
        (Some(_), _) => {
            eprintln!("the consensus check takes only an export without meta.lean.version");
            FAILURE
        }
        (None, Selection::Declined(reason)) => {
            eprintln!("{reason}");
            2
        }
        (None, Selection::Version(version, rules)) => {
            eprintln!("kernel rules: Lean {} (meta.lean.version {version})", preset_name(rules));
            check(threads, rules, first, stdin)
        }
        (None, Selection::Absent) => {
            let mut export = first;
            if let Err(error) = stdin.read_to_end(&mut export) {
                eprintln!("cannot read the export: {error}");
                std::process::exit(FAILURE);
            }
            consensus(export)
        }
    };
    std::process::exit(status);
}
