#![forbid(unsafe_code)]
//! `leap check` / `lake check`: sandboxed build and full `--fresh` kernel verification of a Lean project
//! with Leap’s kernel.
//!
//! Pipeline:
//! 1. `resolve_dependencies`: runs workspace dependency resolution inside a Landlock + base-seccomp
//!    sandbox (`network = true`), with only `project/.lake`, in-tree path-dep `.lake` dirs, and a
//!    private `0700` temp dir writable.
//! 2. `build_report`: runs `leap build` of default targets inside a Landlock + seccomp sandbox
//!    (`network = false`), writing `.lake/leap/set`.
//! 3. `check_axioms` + `kernel_reports`: in the clean outer process, spawns the isolated
//!    `--leanchecker-decode-child` (confined with read-only Landlock and strict seccomp before
//!    opening any file) to decode `.oleap` `Section::Module` + `Section::Constants` (never
//!    `Section::Kernel`), checks `usedAxioms` against `[propext, Classical.choice, Quot.sound]`,
//!    and replays every declaration and proof from scratch through `leap_kernel::parse::Input`.
//!
//! Sandbox boundaries (Linux):
//! - Requires Landlock ABI >= 3 (Linux >= 6.2, covering `TRUNCATE`); fails closed below ABI 3.
//!   Landlock ABI >= 6 (Linux >= 6.12) additionally scopes signals and abstract Unix sockets.
//!   Metadata changes (`chmod`, `chown`, `utime`, xattrs) on reachable paths are outside Landlock.
//! - Every phase restricts `socketpair` to anonymous connected
//!   `(AF_UNIX, SOCK_STREAM | SOCK_SEQPACKET [| NONBLOCK | CLOEXEC], 0)` pairs and blocks `socket(AF_UNIX, ...)`
//!   (Phase 1 allow-lists only `AF_INET`, `AF_INET6`, and `AF_NETLINK`; Phases 2 and 3 additionally deny all
//!   `socket`/`connect`/`bind`/`listen`/`accept`/`accept4` calls), preventing connections to host pathname or
//!   abstract Unix sockets such as `/run/user/<uid>/bus`, user systemd, or ssh-agent.
//! - Multi-process build phases (Phases 1 and 2) keep `/proc` read-only so forked build workers
//!   and lanes can inspect their own `/proc/self/task` and `/proc/self/status`; world-readable
//!   `/proc/<pid>/{cmdline,status,stat}` remain readable there while Landlock's ptrace restriction
//!   denies ptrace-gated `/proc/<pid>/{environ,maps,mem}` of processes outside the sandbox domain.
//!   `/dev` is narrowed to safe device nodes (`/dev/null`, `/dev/zero`, `/dev/urandom`,
//!   `/dev/random`) in every phase. Phase 3 (`--leanchecker-decode-child`) additionally narrows
//!   `/proc` to `/proc/self` and fixed system pseudo-files with zero writable paths.
//!
//! With `--from-export FILE`, steps 1 and 2 are skipped and `FILE` (lean4export NDJSON) is checked directly.

use super::leanchecker::{self, ExportAxiomCheckResult};
use super::leanchecker_stream::{self, DecodeRequest};
use leap_sys::sandbox::{MAX_CAPTURE_BYTES, SandboxOutput, SandboxPolicy, read_bounded};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs::{self, OpenOptions};
use std::io::Read;
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};

const STANDARD_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];
const BUILTIN_KERNEL_NAME: &str = "Lean default";

const MAX_TARGETS_BYTES: u64 = 1024 * 1024;
const MAX_TARGET_COUNT: usize = 4096;
const MAX_TARGET_NAME_LEN: usize = 1024;
const MAX_MANIFEST_BYTES: u64 = 16 * 1024 * 1024;
const MAX_PATH_DEPS: usize = 512;

pub(crate) const CHECK_HELP: &str = "\
Check an untrusted project against Leap's kernel

USAGE:
  leap check [OPTIONS]
  lake check [OPTIONS]

OPTIONS:
  -d, --dir=DIR               Use DIR as the workspace directory
  --from-export=FILE          Check a pre-generated NDJSON export file instead of building
  --inadvisably-no-sandbox    Run without the sandbox (not trustworthy for untrusted code)
  -J, --json                  Print a machine-readable JSON report instead of progress lines
  -h, --help                  Print this help message

Normal `leap build` trusts the code of the project and its dependencies. To check a project
you do not trust, run `leap check` on Linux on a clean checkout (with `lake-manifest.json`)
before running any normal build on it.

A passing check means every exported declaration and proof of the listed default targets was
replayed from scratch by Leap's kernel using only [propext, Classical.choice, Quot.sound].
It does not guarantee that those declarations match the unexpanded source files if the project
uses hostile build scripts or macros; inspect the target statements or use `--from-export`
when source fidelity matters.";

#[derive(Clone, Debug, Default)]
pub(crate) struct CheckOpts {
    pub(crate) dir: Option<PathBuf>,
    pub(crate) from_export: Option<PathBuf>,
    pub(crate) inadvisably_no_sandbox: bool,
    pub(crate) json: bool,
    pub(crate) wants_help: bool,
}

#[derive(Clone, Copy, Serialize)]
#[serde(rename_all = "lowercase")]
enum StepJudgement {
    Success,
    Failure,
    Skipped,
}

#[derive(Clone, Copy, Serialize)]
#[serde(rename_all = "lowercase")]
enum Judgement {
    Accepted,
    Failure,
}

#[derive(Clone, Serialize)]
enum StepOutput {
    #[serde(rename = "str")]
    Str { string: String },
    #[serde(rename = "proc")]
    Proc { stdout: String, stderr: String },
}

#[derive(Clone, Serialize)]
struct StepReport {
    output: StepOutput,
    judgement: StepJudgement,
}

impl StepReport {
    fn skipped() -> Self {
        Self { output: StepOutput::Str { string: String::new() }, judgement: StepJudgement::Skipped }
    }
    fn str_ok(s: impl Into<String>) -> Self {
        Self { output: StepOutput::Str { string: s.into() }, judgement: StepJudgement::Success }
    }
    fn str_fail(s: impl Into<String>) -> Self {
        Self { output: StepOutput::Str { string: s.into() }, judgement: StepJudgement::Failure }
    }
    fn proc(ok: bool, stdout: String, stderr: String) -> Self {
        Self {
            output: StepOutput::Proc { stdout, stderr },
            judgement: if ok { StepJudgement::Success } else { StepJudgement::Failure },
        }
    }
}

#[derive(Serialize)]
struct CheckReport {
    resolve_dependencies: StepReport,
    build_report: StepReport,
    check_axioms: StepReport,
    kernel_reports: BTreeMap<String, StepReport>,
}

#[derive(Serialize)]
struct LakeCheckReport {
    version: &'static str,
    sandboxed: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    targets: Option<Vec<String>>,
    report: CheckReport,
    judgement: Judgement,
}

fn cannot_run(msg: &str) -> i32 {
    eprintln!("error: {msg}");
    2
}

/// Parse `leap check` / `lake check` arguments.
pub(crate) fn parse_check_args(args: &[String], initial_dir: Option<PathBuf>) -> Result<CheckOpts, String> {
    let mut opts = CheckOpts { dir: initial_dir, ..CheckOpts::default() };
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        match a {
            "-h" | "--help" => opts.wants_help = true,
            "--inadvisably-no-sandbox" => opts.inadvisably_no_sandbox = true,
            "-J" | "--json" => opts.json = true,
            "-d" | "--dir" => {
                let Some(next) = args.get(i + 1) else {
                    return Err(format!("option `{a}` expects a directory argument"));
                };
                opts.dir = Some(PathBuf::from(next));
                i += 1;
            }
            s if s.starts_with("--dir=") => {
                opts.dir = Some(PathBuf::from(&s["--dir=".len()..]));
            }
            "--from-export" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("option `--from-export` expects a file argument".into());
                };
                opts.from_export = Some(PathBuf::from(next));
                i += 1;
            }
            s if s.starts_with("--from-export=") => {
                opts.from_export = Some(PathBuf::from(&s["--from-export=".len()..]));
            }
            s if s.starts_with('-') => {
                return Err(format!("unknown option `{s}` (run `leap check --help` for usage)"));
            }
            other => {
                return Err(format!("unexpected argument `{other}` (`check` takes no positional arguments)"));
            }
        }
        i += 1;
    }
    Ok(opts)
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(prefix: &str) -> Result<Self, String> {
        use std::os::unix::fs::DirBuilderExt;
        static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let pid = std::process::id();
        let mut builder = fs::DirBuilder::new();
        builder.mode(0o700);
        for attempt in 0..64u64 {
            let n = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let nanos = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0);
            let dir = std::env::temp_dir().join(format!("{prefix}-{pid}-{n}-{nanos:x}-{attempt}"));
            match builder.create(&dir) {
                Ok(()) => return Ok(Self(dir)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(format!("{}: {e}", dir.display())),
            }
        }
        Err("failed to create exclusive private temp directory".into())
    }
    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Verify that `dir` (inside canonicalized `project_dir`) is not a symlink and canonicalizes inside
/// `project_dir`, creating it if missing. Prevents an untrusted repo from planting `.lake -> /outside`.
fn ensure_confined_dir(project_dir: &Path, dir: &Path) -> Result<PathBuf, String> {
    match fs::symlink_metadata(dir) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!("'{}' must not be a symlink", dir.display()));
            }
            if !meta.is_dir() {
                return Err(format!("'{}' exists and is not a directory", dir.display()));
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            fs::create_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        }
        Err(e) => return Err(format!("{}: {e}", dir.display())),
    }
    let canon = fs::canonicalize(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    if !canon.starts_with(project_dir) {
        return Err(format!("'{}' resolves outside project directory '{}'", dir.display(), project_dir.display()));
    }
    Ok(canon)
}

/// Open and read an untrusted regular file in the unsandboxed parent without ever following symlinks,
/// blocking on FIFOs/devices, or allocating unbounded memory.
///
/// When `expected_id` is `Some((dev, ino))`, additionally verifies that the open descriptor refers to
/// the exact regular-file inode pre-created by the parent with `nlink == 1` (preventing unlink/replace
/// or hardlink substitution even when the sandbox is disabled).
fn read_untrusted_regular_file(
    path: &Path,
    max_bytes: u64,
    expected_id: Option<(u64, u64)>,
) -> Result<String, String> {
    let file = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK | libc::O_CLOEXEC)
        .open(path)
        .map_err(|e| {
            if e.raw_os_error() == Some(libc::ELOOP) {
                format!("'{}' must not be a symlink", path.display())
            } else {
                format!("{}: {e}", path.display())
            }
        })?;
    let meta = file.metadata().map_err(|e| format!("{}: {e}", path.display()))?;
    if !meta.is_file() {
        return Err(format!("'{}' must be a regular file", path.display()));
    }
    if let Some((dev, ino)) = expected_id {
        if (meta.dev(), meta.ino()) != (dev, ino) {
            return Err(format!("'{}' was replaced by a different file", path.display()));
        }
        if meta.nlink() != 1 {
            return Err(format!("'{}' must not be hard-linked", path.display()));
        }
    }
    if meta.len() > max_bytes {
        return Err(format!(
            "'{}' exceeds maximum allowed size ({} > {max_bytes} bytes)",
            path.display(),
            meta.len()
        ));
    }
    let mut bytes = Vec::with_capacity(meta.len().min(65536) as usize);
    file.take(max_bytes.saturating_add(1))
        .read_to_end(&mut bytes)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    if bytes.len() as u64 > max_bytes {
        return Err(format!(
            "'{}' exceeds maximum allowed size ({max_bytes} bytes)",
            path.display()
        ));
    }
    String::from_utf8(bytes).map_err(|_| format!("'{}' is not valid UTF-8", path.display()))
}

/// Validate a resolved target module name from Phase 1 before printing or passing to Phase 3.
fn validate_target_name(name: &str) -> Result<(), String> {
    if name.len() > MAX_TARGET_NAME_LEN {
        return Err(format!("resolved target name exceeds {MAX_TARGET_NAME_LEN} bytes"));
    }
    if name.bytes().any(|b| b < 0x20 || b == 0x7f || b == b'/' || b == b'\\') {
        return Err("resolved target name contains disallowed control or path separator characters".into());
    }
    Ok(())
}

/// Parse and validate the newline-delimited default target list produced by Phase 1.
fn parse_targets_list(raw: &str) -> Result<Vec<String>, String> {
    let mut targets = Vec::new();
    for line in raw.lines() {
        let name = line.trim();
        if name.is_empty() {
            continue;
        }
        if targets.len() >= MAX_TARGET_COUNT {
            return Err(format!("resolved target list exceeds {MAX_TARGET_COUNT} targets"));
        }
        validate_target_name(name)?;
        targets.push(name.to_string());
    }
    Ok(targets)
}

/// Resolve a relative directory path under canonical `project_dir` component by component without
/// following any symlink or allowing `..` / root components.
fn resolve_confined_subpath(project_dir: &Path, rel: &Path) -> Option<PathBuf> {
    let mut cur = project_dir.to_path_buf();
    for comp in rel.components() {
        match comp {
            Component::CurDir => {}
            Component::Normal(part) => {
                cur.push(part);
                let meta = fs::symlink_metadata(&cur).ok()?;
                if meta.file_type().is_symlink() || !meta.is_dir() {
                    return None;
                }
            }
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => return None,
        }
    }
    (cur != project_dir && cur.starts_with(project_dir)).then_some(cur)
}

/// Verify that `lake-manifest.json` exists as a bounded regular non-symlink file and locate in-tree
/// `"type": "path"` dependencies whose every path component stays strictly inside `project_dir`
/// without traversing symlinks, so their `.lake` directories can be mounted writable safely.
fn read_manifest_in_tree_path_deps(project_dir: &Path, cmd_name: &str) -> Result<Vec<PathBuf>, String> {
    let manifest = project_dir.join("lake-manifest.json");
    match fs::symlink_metadata(&manifest) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!("'{}' must not be a symlink", manifest.display()));
            }
            if !meta.is_file() {
                return Err(format!("'{}' must be a regular file", manifest.display()));
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return Err(format!(
                "'{}' has no `lake-manifest.json`, and `{cmd_name}` resolves dependencies inside a sandbox that cannot write to the project directory. A project checked with `{cmd_name}` must already include `lake-manifest.json`.",
                project_dir.display()
            ));
        }
        Err(e) => return Err(format!("{}: {e}", manifest.display())),
    }
    let text = read_untrusted_regular_file(&manifest, MAX_MANIFEST_BYTES, None)?;
    let Ok(val) = serde_json::from_str::<serde_json::Value>(&text) else { return Ok(Vec::new()) };
    let Some(pkgs) = val.get("packages").and_then(|v| v.as_array()) else { return Ok(Vec::new()) };
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for pkg in pkgs {
        if pkg.get("type").and_then(|v| v.as_str()) != Some("path") {
            continue;
        }
        let Some(dir_str) = pkg.get("dir").and_then(|v| v.as_str()) else { continue };
        if let Some(sub) = resolve_confined_subpath(project_dir, Path::new(dir_str))
            && seen.insert(sub.clone())
        {
            if out.len() >= MAX_PATH_DEPS {
                return Err(format!(
                    "'{}' declares more than {MAX_PATH_DEPS} in-tree path dependencies",
                    manifest.display()
                ));
            }
            out.push(sub);
        }
    }
    Ok(out)
}

/// Create a fresh private `0700` sandbox home/temp directory with read-only cache/toolchain symlinks.
fn make_sandbox_home(
    prefix: &str,
    host_leap_cache: Option<&Path>,
    host_elan_toolchains: Option<&Path>,
) -> Result<TempDirGuard, String> {
    let dir = TempDirGuard::new(prefix)?;
    if let Some(host_cache) = host_leap_cache {
        let sb_cache_parent = dir.path().join(".cache");
        let _ = fs::create_dir_all(&sb_cache_parent);
        let _ = std::os::unix::fs::symlink(host_cache, sb_cache_parent.join("leap"));
    }
    if let Some(tc_dir) = host_elan_toolchains {
        let sb_elan = dir.path().join(".elan");
        let _ = fs::create_dir_all(&sb_elan);
        let _ = std::os::unix::fs::symlink(tc_dir, sb_elan.join("toolchains"));
    }
    Ok(dir)
}

fn run_maybe_sandboxed(
    program: &Path,
    args: &[OsString],
    envs: &[(OsString, OsString)],
    cwd: &Path,
    policy: &SandboxPolicy,
    sandboxed: bool,
) -> Result<SandboxOutput, String> {
    if sandboxed {
        leap_sys::sandbox::run_sandboxed(program, args, envs, cwd, policy)
    } else {
        let mut child = Command::new(program)
            .args(args)
            .current_dir(cwd)
            .env_clear()
            .envs(envs.iter().map(|(k, v)| (k, v)))
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("{}: {e}", program.display()))?;
        let out_pipe = child.stdout.take().expect("piped stdout");
        let err_pipe = child.stderr.take().expect("piped stderr");
        let err_thread = std::thread::spawn(move || read_bounded(err_pipe, MAX_CAPTURE_BYTES));
        let stdout = read_bounded(out_pipe, MAX_CAPTURE_BYTES);
        let stderr = err_thread.join().unwrap_or_default();
        let status = child.wait().map_err(|e| format!("{}: {e}", program.display()))?;
        Ok(SandboxOutput { exit_code: status.code().unwrap_or(1), stdout, stderr })
    }
}

/// Entry point for `leap check` and `lake check`.
pub(crate) fn main(args: &[String], initial_dir: Option<PathBuf>, as_lake: bool) -> i32 {
    let opts = match parse_check_args(args, initial_dir) {
        Ok(o) => o,
        Err(e) => return cannot_run(&e),
    };
    if opts.wants_help {
        println!("{CHECK_HELP}");
        return 0;
    }

    let cmd_name = if as_lake { "lake check" } else { "leap check" };

    // 1. Validate `--from-export` before anything else (exit 2 on bad path).
    let from_export: Option<PathBuf> = if let Some(ref p) = opts.from_export {
        if !p.exists() {
            return cannot_run(&format!("`{cmd_name} --from-export`: '{}' does not exist", p.display()));
        }
        if p.is_dir() {
            return cannot_run(&format!("`{cmd_name} --from-export`: '{}' is a directory", p.display()));
        }
        match fs::canonicalize(p) {
            Ok(c) => Some(c),
            Err(e) => return cannot_run(&format!("`{cmd_name} --from-export`: {}: {e}", p.display())),
        }
    } else {
        None
    };

    // 2. Sandbox availability probe (fail-closed unless `--inadvisably-no-sandbox`).
    let sandboxed = if opts.inadvisably_no_sandbox {
        if !opts.json {
            eprintln!("WARNING: Sandbox disabled, this run is not trustworthy.");
        }
        false
    } else {
        match leap_sys::sandbox::probe_available() {
            Ok(_) => true,
            Err(e) => return cannot_run(&format!("`{cmd_name}` requires a sandbox: {e}")),
        }
    };

    let raw_project_dir = opts.dir.clone().unwrap_or_else(|| PathBuf::from("."));
    let project_dir = match fs::canonicalize(&raw_project_dir) {
        Ok(p) if p.is_dir() => p,
        Ok(p) => return cannot_run(&format!("'{}' is not a directory", p.display())),
        Err(e) => return cannot_run(&format!("{}: {e}", raw_project_dir.display())),
    };

    // 3. Require `lake-manifest.json` as a bounded regular non-symlink file when building a project
    //    (matching stock `Check.lean:878-884`), and collect confined in-tree path dependencies.
    let path_deps = if from_export.is_none() {
        match read_manifest_in_tree_path_deps(&project_dir, cmd_name) {
            Ok(deps) => deps,
            Err(e) => return cannot_run(&e),
        }
    } else {
        Vec::new()
    };

    let toolchain_set = if from_export.is_none() {
        match crate::cli::try_toolchain_set() {
            Ok(s) => Some(s),
            Err(e) => return cannot_run(&e),
        }
    } else {
        None
    };

    if !opts.json {
        eprintln!("{cmd_name}: using leap's kernel");
    }

    let mut resolve_rep = StepReport::skipped();
    let mut build_rep = StepReport::skipped();
    let mut axioms_rep = StepReport::skipped();
    let progress = |msg: &str| {
        if !opts.json {
            println!("{msg}");
        }
    };

    let emit_final = |accepted: bool,
                      err_msg: Option<&str>,
                      targets: Option<Vec<String>>,
                      resolve_rep: StepReport,
                      build_rep: StepReport,
                      axioms_rep: StepReport,
                      kernel: StepReport|
     -> i32 {
        if opts.json {
            let report = LakeCheckReport {
                version: "0.1.0",
                sandboxed,
                targets,
                report: CheckReport {
                    resolve_dependencies: resolve_rep,
                    build_report: build_rep,
                    check_axioms: axioms_rep,
                    kernel_reports: BTreeMap::from([(BUILTIN_KERNEL_NAME.to_string(), kernel)]),
                },
                judgement: if accepted { Judgement::Accepted } else { Judgement::Failure },
            };
            println!("{}", serde_json::to_string_pretty(&report).unwrap());
        } else if let Some(msg) = err_msg {
            eprintln!("error: {msg}");
        }
        if accepted { 0 } else { 1 }
    };

    let finish = |kernel_error: Option<String>, targets, resolve_rep, build_rep, axioms_rep| {
        progress(&format!("Running {BUILTIN_KERNEL_NAME} kernel on solution"));
        let accepted = kernel_error.is_none();
        let verdict = if accepted { "accepts" } else { "rejected" };
        progress(&format!("{BUILTIN_KERNEL_NAME} kernel {verdict} the solution"));
        let kernel = StepReport::proc(accepted, String::new(), kernel_error.unwrap_or_default());
        let msg = (!accepted).then(|| format!("{BUILTIN_KERNEL_NAME} exited with 1"));
        emit_final(accepted, msg.as_deref(), targets, resolve_rep, build_rep, axioms_rep, kernel)
    };

    let current_exe = match std::env::current_exe().and_then(fs::canonicalize) {
        Ok(p) => p,
        Err(e) => return cannot_run(&format!("cannot locate leap binary: {e}")),
    };

    // Mount read-only host `~/.cache/leap` (if present) via a symlink inside each phase's private home
    // directory when sandboxed so builds can reuse cached dependencies read-only without exposing any
    // other path in `$HOME`. When `$HOME/.cache/leap` is read-only, `leap` automatically caches in
    // `<project>/.lake/leap/run-cache`.
    let host_leap_cache = if sandboxed {
        std::env::var_os("HOME")
            .map(|h| PathBuf::from(h).join(".cache/leap"))
            .and_then(|p| fs::canonicalize(&p).ok())
            .filter(|p| p.is_dir())
    } else {
        None
    };

    // Expose only the host's elan `toolchains/` directory read-only inside each phase's private home
    // directory so `leap` finds the Lean toolchain sysroot without exposing any other path in `$HOME`.
    let host_elan_toolchains = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")))
        .map(|e| e.join("toolchains"))
        .and_then(|p| fs::canonicalize(&p).ok())
        .filter(|p| p.is_dir());

    // Build shared RO / RW path sets and clean sandbox environment.
    // Never grant grandparent directories (`exe_root()` or `toolchain_set.parent()`): only grant the
    // binary + its `native/` dir, a verified release `distribution_root()`, and the toolchain set itself.
    let mut base_ro: Vec<PathBuf> = vec![project_dir.clone(), current_exe.clone()];
    if let Some(exe_dir) = current_exe.parent() {
        let native_dir = exe_dir.join("native");
        if native_dir.is_dir() {
            base_ro.push(native_dir);
        }
    }
    if let Some(root) = crate::cli::distribution_root() {
        base_ro.push(root);
    }
    if let Some(ref tc) = toolchain_set {
        base_ro.push(tc.clone());
        if let Ok(arts) = fs::canonicalize(tc.join("artifacts"))
            && arts.is_dir()
            && !arts.starts_with(tc)
        {
            base_ro.push(arts);
        }
    }
    if let Some(ref host_cache) = host_leap_cache {
        base_ro.push(host_cache.clone());
    }
    if let Some(ref tc_dir) = host_elan_toolchains {
        base_ro.push(tc_dir.clone());
    }
    let mut base_rw: Vec<PathBuf> = Vec::new();

    let make_sandbox_env = |home_dir: &Path| -> Vec<(OsString, OsString)> {
        let mut envs: Vec<(OsString, OsString)> = Vec::new();
        if let Some(path) = std::env::var_os("PATH") {
            envs.push((OsString::from("PATH"), path));
        } else {
            envs.push((OsString::from("PATH"), OsString::from("/usr/bin:/bin")));
        }
        envs.push((OsString::from("HOME"), home_dir.as_os_str().to_os_string()));
        envs.push((OsString::from("TMPDIR"), home_dir.as_os_str().to_os_string()));
        envs.push((OsString::from("LEAN_ABORT_ON_PANIC"), OsString::from("1")));
        if let Some(ref tc) = toolchain_set {
            envs.push((OsString::from("LEAP_TOOLCHAIN"), tc.as_os_str().to_os_string()));
        }
        if let Some(threads) = std::env::var_os("LEAN_NUM_THREADS") {
            envs.push((OsString::from("LEAN_NUM_THREADS"), threads));
        }
        envs
    };

    // -----------------------------------------------------------------------
    // Mode A: `--from-export FILE`
    // -----------------------------------------------------------------------
    if let Some(ref export_path) = from_export {
        let ExportAxiomCheckResult { used_axioms, illegal_axioms, kernel_error } =
            match leanchecker::check_export_for_lake_check(export_path, STANDARD_AXIOMS) {
                Ok(r) => r,
                Err(e) => {
                    axioms_rep = StepReport::str_fail(&e);
                    return emit_final(false, Some(&e), None, resolve_rep, build_rep, axioms_rep, StepReport::skipped());
                }
            };

        let ax_msg = format_used_axioms(&used_axioms);
        progress(&ax_msg);
        if !illegal_axioms.is_empty() {
            let err = format_illegal_axioms(&illegal_axioms);
            axioms_rep = StepReport::str_fail(&err);
            return emit_final(false, Some(&err), None, resolve_rep, build_rep, axioms_rep, StepReport::skipped());
        }
        axioms_rep = StepReport::str_ok(&ax_msg);

        return finish(kernel_error, None, resolve_rep, build_rep, axioms_rep);
    }

    // -----------------------------------------------------------------------
    // Mode B: Full project check (resolve -> build -> isolated `--fresh` replay)
    // -----------------------------------------------------------------------
    let project_lake = match ensure_confined_dir(&project_dir, &project_dir.join(".lake")) {
        Ok(p) => p,
        Err(e) => return cannot_run(&e),
    };
    base_rw.push(project_lake.clone());
    for dep in &path_deps {
        match ensure_confined_dir(&project_dir, &dep.join(".lake")) {
            Ok(dep_lake) => base_rw.push(dep_lake),
            Err(e) => return cannot_run(&e),
        }
    }

    // Step 1: resolve_dependencies (sandboxed, network = true; base seccomp + AF_UNIX blocked + Landlock writes confined).
    // Pre-create `targets_file` (`0600`) inside a private `0700` dir and grant Landlock write access only to
    // that single regular file (never the directory), so Phase 1 cannot unlink, rename, or replace it with a
    // symlink, FIFO, or hardlink. The parent also verifies `(dev, ino)`, `nlink == 1`, regular-file type,
    // bounded size, and target syntax before dropping `targets_tmp` and starting Phase 2.
    let resolve_home = match make_sandbox_home(
        "leap-check-resolve",
        host_leap_cache.as_deref(),
        host_elan_toolchains.as_deref(),
    ) {
        Ok(t) => t,
        Err(e) => return cannot_run(&e),
    };
    let targets_tmp = match TempDirGuard::new("leap-check-targets") {
        Ok(t) => t,
        Err(e) => return cannot_run(&e),
    };
    let targets_file = targets_tmp.path().join("targets.txt");
    let targets_file_id = match OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&targets_file)
        .and_then(|f| f.metadata())
    {
        Ok(meta) => (meta.dev(), meta.ino()),
        Err(e) => return cannot_run(&format!("{}: {e}", targets_file.display())),
    };
    progress("Resolving dependencies");
    let mut resolve_rw = base_rw.clone();
    resolve_rw.push(resolve_home.path().to_path_buf());
    resolve_rw.push(targets_file.clone());
    let resolve_policy = SandboxPolicy {
        ro_paths: base_ro.clone(),
        rw_paths: resolve_rw,
        allow_network: true,
        allow_whole_proc: true,
    };
    let resolve_out = match run_maybe_sandboxed(
        &current_exe,
        &[
            OsString::from("--leap-check-resolve"),
            project_dir.as_os_str().to_os_string(),
            targets_file.as_os_str().to_os_string(),
        ],
        &make_sandbox_env(resolve_home.path()),
        &project_dir,
        &resolve_policy,
        sandboxed,
    ) {
        Ok(o) => o,
        Err(e) => {
            resolve_rep = StepReport::str_fail(&e);
            return emit_final(false, Some(&e), None, resolve_rep, build_rep, axioms_rep, StepReport::skipped());
        }
    };
    drop(resolve_home);
    let res_stdout = String::from_utf8_lossy(&resolve_out.stdout).into_owned();
    let res_stderr = String::from_utf8_lossy(&resolve_out.stderr).into_owned();
    let res_ok = resolve_out.success();
    resolve_rep = StepReport::proc(res_ok, res_stdout.clone(), res_stderr.clone());
    if !res_ok {
        if !opts.json {
            if !res_stdout.is_empty() {
                print!("{res_stdout}");
            }
            if !res_stderr.is_empty() {
                eprint!("{res_stderr}");
            }
        }
        let code = resolve_out.exit_code;
        let msg = format!("dependency resolution failed with exit code {code}");
        return emit_final(false, Some(&msg), None, resolve_rep, build_rep, axioms_rep, StepReport::skipped());
    }

    // Read and validate the resolved target list without following symlinks or accepting special/oversized files,
    // then remove `targets_tmp` from disk before Phase 2 starts.
    let targets: Vec<String> = match read_untrusted_regular_file(&targets_file, MAX_TARGETS_BYTES, Some(targets_file_id))
        .and_then(|s| parse_targets_list(&s))
    {
        Ok(ts) => ts,
        Err(e) => {
            drop(targets_tmp);
            let msg = format!("failed to read default targets from resolution: {e}");
            resolve_rep = StepReport::str_fail(&msg);
            return emit_final(false, Some(&msg), None, resolve_rep, build_rep, axioms_rep, StepReport::skipped());
        }
    };
    drop(targets_tmp);
    if targets.is_empty() {
        let msg = "project has no default targets to check";
        build_rep = StepReport::str_fail(msg);
        return emit_final(false, Some(msg), Some(targets), resolve_rep, build_rep, axioms_rep, StepReport::skipped());
    }

    // Step 2: build_report (sandboxed, network = false, all AF_UNIX socket/connect/bind/listen/accept denied;
    // fresh private home/temp dir; `targets_tmp` is already removed and was never in `build_policy`).
    let build_home = match make_sandbox_home(
        "leap-check-build",
        host_leap_cache.as_deref(),
        host_elan_toolchains.as_deref(),
    ) {
        Ok(t) => t,
        Err(e) => return cannot_run(&e),
    };
    progress("Building and exporting");
    let mut build_rw = base_rw.clone();
    build_rw.push(build_home.path().to_path_buf());
    let build_policy = SandboxPolicy {
        ro_paths: base_ro.clone(),
        rw_paths: build_rw,
        allow_network: false,
        allow_whole_proc: true,
    };
    let build_out = match run_maybe_sandboxed(
        &current_exe,
        &[
            OsString::from("--leap-check-build"),
            project_dir.as_os_str().to_os_string(),
        ],
        &make_sandbox_env(build_home.path()),
        &project_dir,
        &build_policy,
        sandboxed,
    ) {
        Ok(o) => o,
        Err(e) => {
            build_rep = StepReport::str_fail(&e);
            return emit_final(false, Some(&e), Some(targets), resolve_rep, build_rep, axioms_rep, StepReport::skipped());
        }
    };
    drop(build_home);
    let b_stdout = String::from_utf8_lossy(&build_out.stdout).into_owned();
    let b_stderr = String::from_utf8_lossy(&build_out.stderr).into_owned();
    let b_ok = build_out.success();
    build_rep = StepReport::proc(b_ok, b_stdout.clone(), b_stderr.clone());
    if !b_ok {
        if !opts.json {
            if !b_stdout.is_empty() {
                print!("{b_stdout}");
            }
            if !b_stderr.is_empty() {
                eprint!("{b_stderr}");
            }
        }
        let code = build_out.exit_code;
        let msg = format!("build failed with exit code {code}");
        return emit_final(false, Some(&msg), Some(targets), resolve_rep, build_rep, axioms_rep, StepReport::skipped());
    }

    progress(&format!("Checking targets: {}", targets.join(", ")));

    // Step 3: Clean outer process runs isolated `--leanchecker-decode-child` (`Section::Module` + `Section::Constants`
    // only, never `Section::Kernel`) + `usedAxioms` + full `--fresh` replay through `leap_kernel::parse::Input`.
    // When sandboxed, the decoder child confines itself with strict seccomp (`allow_network: false`, no `AF_UNIX`
    // sockets), narrowed `/proc` (`allow_whole_proc: false`), and read-only Landlock over trusted artifact roots
    // only (zero writable paths) before opening any file produced by the build.
    let set_dir = project_lake.join("leap/set");
    let mut decoder_ro: Vec<PathBuf> = vec![project_lake.clone(), current_exe.clone()];
    if let Some(root) = crate::cli::distribution_root() {
        decoder_ro.push(root);
    }
    if let Some(ref tc) = toolchain_set {
        decoder_ro.push(tc.clone());
        if let Ok(arts) = fs::canonicalize(tc.join("artifacts"))
            && arts.is_dir()
            && !arts.starts_with(tc)
        {
            decoder_ro.push(arts);
        }
    }
    if let Some(ref host_cache) = host_leap_cache {
        decoder_ro.push(host_cache.clone());
    }
    let req = DecodeRequest {
        fresh: true,
        skip_import_thm_proofs: false,
        targets: targets.clone(),
        oleap_set_dir: Some(set_dir.clone()),
        lean_path: Vec::new(),
        release_core_dir: toolchain_set.clone(),
        report_target_err: false,
        decode_threads: None,
        sandbox_ro_paths: sandboxed.then_some(decoder_ro),
    };

    let check_res = match leanchecker_stream::run_isolated_check_for_lake_check(&req, STANDARD_AXIOMS) {
        Ok(r) => r,
        Err(e) => {
            axioms_rep = StepReport::str_fail(&e);
            return emit_final(false, Some(&e), Some(targets), resolve_rep, build_rep, axioms_rep, StepReport::skipped());
        }
    };

    let ax_msg = format_used_axioms(&check_res.used_axioms);
    progress(&ax_msg);
    if !check_res.illegal_axioms.is_empty() {
        let err = format_illegal_axioms(&check_res.illegal_axioms);
        axioms_rep = StepReport::str_fail(&err);
        return emit_final(false, Some(&err), Some(targets), resolve_rep, build_rep, axioms_rep, StepReport::skipped());
    }
    axioms_rep = StepReport::str_ok(&ax_msg);

    finish(check_res.kernel_error, Some(targets), resolve_rep, build_rep, axioms_rep)
}

fn format_used_axioms(used: &[(String, String)]) -> String {
    if used.is_empty() {
        "Uses no axioms".into()
    } else {
        let names: Vec<&str> = used.iter().map(|(a, _)| a.as_str()).collect();
        format!("Uses axioms: {}", names.join(", "))
    }
}

fn format_illegal_axioms(illegal: &[(String, String)]) -> String {
    illegal
        .iter()
        .map(|(ax, rf)| format!("Axiom '{ax}' is not permitted; it is used by '{rf}'"))
        .collect::<Vec<_>>()
        .join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_check_flags_and_rejects_unknown() {
        let args: Vec<String> = ["--from-export=a.ndjson", "--inadvisably-no-sandbox", "-J", "-d", "proj"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let o = parse_check_args(&args, None).expect("valid args");
        assert_eq!(o.from_export, Some(PathBuf::from("a.ndjson")));
        assert!(o.inadvisably_no_sandbox && o.json);
        assert_eq!(o.dir, Some(PathBuf::from("proj")));

        let bad_flag = vec!["--no-sandbox".to_string()];
        assert!(parse_check_args(&bad_flag, None).is_err());

        let bad_pos = vec!["SomeModule".to_string()];
        assert!(parse_check_args(&bad_pos, None).is_err());
    }

    #[test]
    fn json_report_matches_stock_schema() {
        let mut kernels = BTreeMap::new();
        kernels.insert("Lean default".to_string(), StepReport::proc(false, String::new(), "bad".into()));
        let rep = LakeCheckReport {
            version: "0.1.0",
            sandboxed: false,
            targets: None,
            report: CheckReport {
                resolve_dependencies: StepReport::skipped(),
                build_report: StepReport::skipped(),
                check_axioms: StepReport::str_ok("Uses axioms: propext"),
                kernel_reports: kernels,
            },
            judgement: Judgement::Failure,
        };
        let v = serde_json::to_value(&rep).unwrap();
        assert_eq!(v["version"], "0.1.0");
        assert_eq!(v["sandboxed"], false);
        assert!(v.get("targets").is_none(), "from-export JSON must omit targets for stock parity");
        assert_eq!(v["judgement"], "failure");
        assert_eq!(v["report"]["check_axioms"]["output"]["str"]["string"], "Uses axioms: propext");
        assert_eq!(v["report"]["check_axioms"]["judgement"], "success");
        assert_eq!(v["report"]["kernel_reports"]["Lean default"]["output"]["proc"]["stderr"], "bad");
        assert_eq!(v["report"]["kernel_reports"]["Lean default"]["judgement"], "failure");
        assert_eq!(v["report"]["resolve_dependencies"]["judgement"], "skipped");
        assert_eq!(v["report"]["build_report"]["judgement"], "skipped");

        let proj_rep = LakeCheckReport {
            targets: Some(vec!["Clean".to_string()]),
            ..rep
        };
        let pv = serde_json::to_value(&proj_rep).unwrap();
        assert_eq!(pv["targets"], serde_json::json!(["Clean"]));
    }

    #[test]
    fn untrusted_regular_file_rejects_symlink_fifo_oversize_and_inode_swap() {
        let root = TempDirGuard::new("leap-check-untrusted-file").unwrap();
        let outside = root.path().join("outside.txt");
        fs::write(&outside, "SECRET\n").unwrap();

        // Regular file with matching inode passes.
        let regular = root.path().join("targets.txt");
        fs::write(&regular, "Main\n").unwrap();
        let meta = fs::metadata(&regular).unwrap();
        let id = (meta.dev(), meta.ino());
        assert_eq!(read_untrusted_regular_file(&regular, 1024, Some(id)).unwrap(), "Main\n");

        // Oversized file is rejected.
        assert!(read_untrusted_regular_file(&regular, 3, Some(id)).is_err());

        // Hardlink (`nlink == 2`) is rejected when `expected_id` is enforced.
        let hard = root.path().join("hard.txt");
        fs::hard_link(&regular, &hard).unwrap();
        assert!(read_untrusted_regular_file(&regular, 1024, Some(id)).is_err());
        fs::remove_file(&hard).unwrap();

        // Replacing the file with a different inode is rejected when `expected_id` is enforced.
        let other = root.path().join("other.txt");
        fs::write(&other, "Main\n").unwrap();
        fs::rename(&other, &regular).unwrap();
        assert!(read_untrusted_regular_file(&regular, 1024, Some(id)).is_err());

        // Symlink is rejected atomically via `O_NOFOLLOW`.
        let sym = root.path().join("sym.txt");
        std::os::unix::fs::symlink(&outside, &sym).unwrap();
        let err = read_untrusted_regular_file(&sym, 1024, None).unwrap_err();
        assert!(err.contains("symlink"), "unexpected error: {err}");

        // Invalid UTF-8 is rejected.
        let bad_utf8 = root.path().join("bad.bin");
        fs::write(&bad_utf8, [0xffu8, 0xfe]).unwrap();
        assert!(read_untrusted_regular_file(&bad_utf8, 1024, None).is_err());

        // FIFO is rejected without blocking via `O_NONBLOCK` + `is_file()`.
        let fifo = root.path().join("pipe.fifo");
        let status = Command::new("mkfifo").arg(&fifo).status().expect("mkfifo");
        assert!(status.success());
        let err = read_untrusted_regular_file(&fifo, 1024, None).unwrap_err();
        assert!(err.contains("regular file"), "unexpected error: {err}");
    }

    #[test]
    fn parse_targets_list_validates_names_and_limits() {
        assert_eq!(parse_targets_list("Main\nFoo.Bar\n«baz-1»\n").unwrap(), vec!["Main", "Foo.Bar", "«baz-1»"]);
        assert!(parse_targets_list("Bad\x1b[31mName\n").is_err());
        assert!(parse_targets_list("Bad/Path\n").is_err());
        assert!(parse_targets_list("Bad\\Path\n").is_err());
        assert!(parse_targets_list(&format!("{}\n", "a".repeat(MAX_TARGET_NAME_LEN + 1))).is_err());
        let too_many = (0..=MAX_TARGET_COUNT).map(|i| format!("M{i}\n")).collect::<String>();
        assert!(parse_targets_list(&too_many).is_err());
    }

    #[test]
    fn manifest_path_deps_rejects_symlinks_and_confines_to_project() {
        let root = TempDirGuard::new("leap-check-manifest").unwrap();
        let proj = root.path().join("proj");
        let outside = root.path().join("outside");
        fs::create_dir_all(proj.join("sub/dep")).unwrap();
        fs::create_dir_all(&outside).unwrap();
        std::os::unix::fs::symlink(&outside, proj.join("sym_dep")).unwrap();
        let proj_canon = fs::canonicalize(&proj).unwrap();

        // Valid manifest: accepts in-tree `sub/dep`, ignores `..` and symlinked `sym_dep`, deduplicates.
        fs::write(
            proj.join("lake-manifest.json"),
            r#"{"packages":[
                {"type":"path","dir":"sub/dep"},
                {"type":"path","dir":"./sub/dep"},
                {"type":"path","dir":"sym_dep"},
                {"type":"path","dir":"../outside"},
                {"type":"path","dir":"/etc"}
            ]}"#,
        )
        .unwrap();
        let deps = read_manifest_in_tree_path_deps(&proj_canon, "leap check").unwrap();
        assert_eq!(deps, vec![proj_canon.join("sub/dep")]);

        // Symlinked `lake-manifest.json` fails closed.
        fs::write(outside.join("m.json"), "{}").unwrap();
        fs::remove_file(proj.join("lake-manifest.json")).unwrap();
        std::os::unix::fs::symlink(outside.join("m.json"), proj.join("lake-manifest.json")).unwrap();
        let err = read_manifest_in_tree_path_deps(&proj_canon, "leap check").unwrap_err();
        assert!(err.contains("symlink"), "unexpected error: {err}");
    }
}
