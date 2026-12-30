#![forbid(unsafe_code)]
//! `leap check` / `lake check`: sandboxed build and full `--fresh` kernel verification of a Lean project
//! (matching stock Lean 4.37.0 `lake check` CLI, options, exit codes, axiom checks, and JSON report).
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
//!   `/dev/random`) in every phase, and Phase 3 (`--leanchecker-decode-child`) and `--paranoid`
//!   external checkers additionally narrow `/proc` to `/proc/self` + fixed system pseudo-files with
//!   zero writable paths.
//!
//! With `--from-export FILE`, steps 1 and 2 are skipped and `FILE` (lean4export NDJSON) is checked directly.

use super::leanchecker::{self, ExportAxiomCheckResult};
use super::leanchecker_stream::{self, DecodeRequest};
use leap_sys::sandbox::{SandboxOutput, SandboxPolicy};
use serde::Serialize;
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const STANDARD_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];
const BUILTIN_KERNEL_NAME: &str = "Lean default";

pub(crate) const CHECK_HELP: &str = "\
Check an untrusted project against Leap's kernel

USAGE:
  leap check [OPTIONS]
  lake check [OPTIONS]

OPTIONS:
  -d, --dir=DIR               Use DIR as the workspace directory
  --from-export=FILE          Check a pre-generated NDJSON export file instead of building
  --paranoid                  Also run bundled external checkers (exports NDJSON)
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
    pub(crate) paranoid: bool,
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

/// Parse `leap check` / `lake check` arguments, matching stock Lake 4.37.0's options only.
pub(crate) fn parse_check_args(args: &[String], initial_dir: Option<PathBuf>) -> Result<CheckOpts, String> {
    let mut opts = CheckOpts { dir: initial_dir, ..CheckOpts::default() };
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        match a {
            "-h" | "--help" => opts.wants_help = true,
            "--paranoid" => opts.paranoid = true,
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
    if let Ok(meta) = fs::symlink_metadata(dir) {
        if meta.file_type().is_symlink() {
            return Err(format!("'{}' must not be a symlink", dir.display()));
        }
        if !meta.is_dir() {
            return Err(format!("'{}' exists and is not a directory", dir.display()));
        }
    } else {
        fs::create_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    }
    let canon = fs::canonicalize(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    if !canon.starts_with(project_dir) {
        return Err(format!("'{}' resolves outside project directory '{}'", dir.display(), project_dir.display()));
    }
    Ok(canon)
}

/// Read-only inspection of `lake-manifest.json` to locate in-tree `"type": "path"` dependencies whose
/// canonical paths stay strictly inside `project_dir`, so their `.lake` directories can be created and
/// mounted writable without ever letting an untrusted manifest expose paths outside `project_dir`.
fn manifest_in_tree_path_deps(project_dir: &Path) -> Vec<PathBuf> {
    let manifest = project_dir.join("lake-manifest.json");
    let Ok(text) = fs::read_to_string(&manifest) else { return Vec::new() };
    let Ok(val) = serde_json::from_str::<serde_json::Value>(&text) else { return Vec::new() };
    let Some(pkgs) = val.get("packages").and_then(|v| v.as_array()) else { return Vec::new() };
    let mut out = Vec::new();
    for pkg in pkgs {
        if pkg.get("type").and_then(|v| v.as_str()) != Some("path") {
            continue;
        }
        let Some(dir_str) = pkg.get("dir").and_then(|v| v.as_str()) else { continue };
        if Path::new(dir_str).is_absolute() {
            continue;
        }
        let candidate = project_dir.join(dir_str);
        if let Ok(canon) = fs::canonicalize(&candidate)
            && canon.is_dir()
            && canon != project_dir
            && canon.starts_with(project_dir)
        {
            out.push(canon);
        }
    }
    out
}

fn find_exe_on_path(name: &str) -> Option<PathBuf> {
    let p = Path::new(name);
    if p.is_absolute() || name.contains(std::path::MAIN_SEPARATOR) {
        return p.is_file().then(|| p.to_path_buf());
    }
    let path_var = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path_var) {
        let cand = dir.join(name);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

/// Resolve bundled paranoid checkers matching stock `Lake/CLI/Check.lean:892-901`.
fn resolve_bundled_paranoid_kernels(elan_bin: Option<&Path>) -> Result<Vec<(String, Vec<String>)>, String> {
    let specs: &[(&str, &str, &[&str])] = &[
        ("Lean paranoid", "leanchecker-paranoid", &["--silent", "--from-export"]),
        ("lean4lean", "lean4lean", &["--import"]),
        ("nanoda", "nanoda_bin", &[]),
        ("con-leche", "con-leche", &[]),
        ("con-ron", "con-ron", &[]),
    ];
    let mut out = Vec::with_capacity(specs.len());
    for &(label, bin, extra) in specs {
        let found = elan_bin
            .map(|d| d.join(bin))
            .filter(|p| p.is_file())
            .or_else(|| find_exe_on_path(bin));
        let Some(exe) = found else {
            return Err(format!("`--paranoid` requires `{bin}` (for `{label}`), which was not found"));
        };
        let mut cmd = Vec::with_capacity(1 + extra.len());
        cmd.push(exe.display().to_string());
        cmd.extend(extra.iter().map(|s| s.to_string()));
        out.push((label.to_string(), cmd));
    }
    Ok(out)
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
        let mut cmd = Command::new(program);
        cmd.args(args)
            .current_dir(cwd)
            .env_clear()
            .envs(envs.iter().map(|(k, v)| (k, v)))
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let out = cmd.output().map_err(|e| format!("{}: {e}", program.display()))?;
        Ok(SandboxOutput { exit_code: out.status.code().unwrap_or(1), stdout: out.stdout, stderr: out.stderr })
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
        Ok(p) => p,
        Err(e) => return cannot_run(&format!("{}: {e}", raw_project_dir.display())),
    };

    // 3. Require `lake-manifest.json` when building a project (matching stock `Check.lean:878-884`).
    if from_export.is_none() && !project_dir.join("lake-manifest.json").exists() {
        return cannot_run(&format!(
            "'{}' has no `lake-manifest.json`, and `{cmd_name}` resolves dependencies inside a sandbox that cannot write to the project directory. A project checked with `{cmd_name}` must already include `lake-manifest.json`.",
            project_dir.display()
        ));
    }

    let toolchain_set = if from_export.is_none() {
        match crate::cli::try_toolchain_set() {
            Ok(s) => Some(s),
            Err(e) => return cannot_run(&e),
        }
    } else {
        None
    };

    let elan_bin = toolchain_set
        .as_deref()
        .and_then(|s| s.join("bin").is_dir().then(|| s.join("bin")))
        .or_else(|| {
            std::env::var_os("ELAN_HOME")
                .map(PathBuf::from)
                .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")))
                .map(|elan| {
                    let tc_name = env!("LEAN_TOOLCHAIN").replace('/', "--").replace(':', "---");
                    elan.join("toolchains").join(tc_name).join("bin")
                })
                .filter(|p| p.is_dir())
        });

    let bundled_kernels = if opts.paranoid {
        match resolve_bundled_paranoid_kernels(elan_bin.as_deref()) {
            Ok(ks) => ks,
            Err(e) => return cannot_run(&e),
        }
    } else {
        Vec::new()
    };

    if !opts.json {
        eprintln!("{cmd_name}: using leap's kernel");
    }

    let mut resolve_rep = StepReport::skipped();
    let mut build_rep = StepReport::skipped();
    let mut axioms_rep = StepReport::skipped();
    let mut kernel_reps: BTreeMap<String, StepReport> = BTreeMap::new();
    for (name, _) in &bundled_kernels {
        kernel_reps.insert(name.clone(), StepReport::skipped());
    }
    kernel_reps.insert(BUILTIN_KERNEL_NAME.to_string(), StepReport::skipped());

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
                      kernel_reps: BTreeMap<String, StepReport>|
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
                    kernel_reports: kernel_reps,
                },
                judgement: if accepted { Judgement::Accepted } else { Judgement::Failure },
            };
            println!("{}", serde_json::to_string_pretty(&report).unwrap());
        } else if let Some(msg) = err_msg {
            eprintln!("error: {msg}");
        }
        if accepted { 0 } else { 1 }
    };

    let current_exe = match std::env::current_exe().and_then(fs::canonicalize) {
        Ok(p) => p,
        Err(e) => return cannot_run(&format!("cannot locate leap binary: {e}")),
    };

    let sandbox_tmp = match TempDirGuard::new("leap-check") {
        Ok(t) => t,
        Err(e) => return cannot_run(&e),
    };

    // Mount read-only host `~/.cache/leap` (if present) via a symlink inside `sandbox_tmp/.cache/leap` when
    // sandboxed so builds can reuse cached dependencies read-only without exposing any other path in `$HOME`.
    // When `$HOME/.cache/leap` is read-only, `leap` automatically caches in `<project>/.lake/leap/run-cache`.
    let host_leap_cache = if sandboxed {
        std::env::var_os("HOME")
            .map(|h| PathBuf::from(h).join(".cache/leap"))
            .and_then(|p| fs::canonicalize(&p).ok())
            .filter(|p| p.is_dir())
    } else {
        None
    };
    if let Some(ref host_cache) = host_leap_cache {
        let sb_cache_parent = sandbox_tmp.path().join(".cache");
        let _ = fs::create_dir_all(&sb_cache_parent);
        let _ = std::os::unix::fs::symlink(host_cache, sb_cache_parent.join("leap"));
    }

    // Expose only the host's elan `toolchains/` directory read-only inside `sandbox_tmp/.elan/toolchains`
    // so `leap` finds the Lean toolchain sysroot without exposing any other path in `$HOME`.
    let host_elan_toolchains = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")))
        .map(|e| e.join("toolchains"))
        .and_then(|p| fs::canonicalize(&p).ok())
        .filter(|p| p.is_dir());
    if let Some(ref tc_dir) = host_elan_toolchains {
        let sb_elan = sandbox_tmp.path().join(".elan");
        let _ = fs::create_dir_all(&sb_elan);
        let _ = std::os::unix::fs::symlink(tc_dir, sb_elan.join("toolchains"));
    }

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
    if let Some(ref eb) = elan_bin
        && let Some(tc_root) = eb.parent()
    {
        base_ro.push(tc_root.to_path_buf());
    }
    let path_deps = manifest_in_tree_path_deps(&project_dir);
    let mut base_rw: Vec<PathBuf> = vec![sandbox_tmp.path().to_path_buf()];

    let make_sandbox_env = || -> Vec<(OsString, OsString)> {
        let mut envs: Vec<(OsString, OsString)> = Vec::new();
        if let Some(path) = std::env::var_os("PATH") {
            envs.push((OsString::from("PATH"), path));
        } else {
            envs.push((OsString::from("PATH"), OsString::from("/usr/bin:/bin")));
        }
        envs.push((OsString::from("HOME"), sandbox_tmp.path().as_os_str().to_os_string()));
        envs.push((OsString::from("TMPDIR"), sandbox_tmp.path().as_os_str().to_os_string()));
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
                    return emit_final(false, Some(&e), None, resolve_rep, build_rep, axioms_rep, kernel_reps);
                }
            };

        let ax_msg = format_used_axioms(&used_axioms);
        progress(&ax_msg);
        if !illegal_axioms.is_empty() {
            let err = format_illegal_axioms(&illegal_axioms);
            axioms_rep = StepReport::str_fail(&err);
            return emit_final(false, Some(&err), None, resolve_rep, build_rep, axioms_rep, kernel_reps);
        }
        axioms_rep = StepReport::str_ok(&ax_msg);

        let mut first_kernel_err: Option<String> = None;
        for (kname, kcmd) in &bundled_kernels {
            if let Some(err) = run_external_checker(
                kname,
                kcmd,
                export_path,
                &base_ro,
                sandbox_tmp.path(),
                sandboxed,
                opts.json,
                &mut kernel_reps,
            ) && first_kernel_err.is_none()
            {
                first_kernel_err = Some(err);
            }
        }

        progress(&format!("Running {BUILTIN_KERNEL_NAME} kernel on solution"));
        if let Some(err) = kernel_error {
            progress(&format!("{BUILTIN_KERNEL_NAME} kernel rejected the solution"));
            kernel_reps.insert(BUILTIN_KERNEL_NAME.to_string(), StepReport::proc(false, String::new(), err));
            if first_kernel_err.is_none() {
                first_kernel_err = Some(format!("{BUILTIN_KERNEL_NAME} exited with 1"));
            }
        } else {
            progress(&format!("{BUILTIN_KERNEL_NAME} kernel accepts the solution"));
            kernel_reps.insert(
                BUILTIN_KERNEL_NAME.to_string(),
                StepReport::proc(true, String::new(), String::new()),
            );
        }

        return emit_final(
            first_kernel_err.is_none(),
            first_kernel_err.as_deref(),
            None,
            resolve_rep,
            build_rep,
            axioms_rep,
            kernel_reps,
        );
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
    // `targets_tmp` is a separate private dir writable only in Phase 1 and never mounted in Phase 2, so
    // build-phase `#eval`/macros/early-exit cannot overwrite the target list passed to Phase 3.
    let targets_tmp = match TempDirGuard::new("leap-check-targets") {
        Ok(t) => t,
        Err(e) => return cannot_run(&e),
    };
    let targets_file = targets_tmp.path().join("targets.txt");
    progress("Resolving dependencies");
    let mut resolve_rw = base_rw.clone();
    resolve_rw.push(targets_tmp.path().to_path_buf());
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
        &make_sandbox_env(),
        &project_dir,
        &resolve_policy,
        sandboxed,
    ) {
        Ok(o) => o,
        Err(e) => {
            resolve_rep = StepReport::str_fail(&e);
            return emit_final(false, Some(&e), None, resolve_rep, build_rep, axioms_rep, kernel_reps);
        }
    };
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
        return emit_final(false, Some(&msg), None, resolve_rep, build_rep, axioms_rep, kernel_reps);
    }

    // Read the resolved target list into the outer process and remove `targets_tmp` from disk
    // before Phase 2 starts, so the target list checked in Phase 3 is fixed in outer memory.
    let targets: Vec<String> = match fs::read_to_string(&targets_file) {
        Ok(s) => s.lines().map(str::trim).filter(|l| !l.is_empty()).map(str::to_string).collect(),
        Err(e) => {
            drop(targets_tmp);
            let msg = format!("failed to read default targets from resolution: {e}");
            resolve_rep = StepReport::str_fail(&msg);
            return emit_final(false, Some(&msg), None, resolve_rep, build_rep, axioms_rep, kernel_reps);
        }
    };
    drop(targets_tmp);
    if targets.is_empty() {
        let msg = "project has no default targets to check";
        build_rep = StepReport::str_fail(msg);
        return emit_final(false, Some(msg), Some(targets), resolve_rep, build_rep, axioms_rep, kernel_reps);
    }

    // Step 2: build_report (sandboxed, network = false, all AF_UNIX socket/connect/bind/listen/accept denied;
    // `targets_tmp` is already removed and was never in `build_policy`).
    progress("Building and exporting");
    let build_policy = SandboxPolicy {
        ro_paths: base_ro.clone(),
        rw_paths: base_rw.clone(),
        allow_network: false,
        allow_whole_proc: true,
    };
    let build_out = match run_maybe_sandboxed(
        &current_exe,
        &[
            OsString::from("--leap-check-build"),
            project_dir.as_os_str().to_os_string(),
        ],
        &make_sandbox_env(),
        &project_dir,
        &build_policy,
        sandboxed,
    ) {
        Ok(o) => o,
        Err(e) => {
            build_rep = StepReport::str_fail(&e);
            return emit_final(false, Some(&e), Some(targets), resolve_rep, build_rep, axioms_rep, kernel_reps);
        }
    };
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
        return emit_final(false, Some(&msg), Some(targets), resolve_rep, build_rep, axioms_rep, kernel_reps);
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
            return emit_final(false, Some(&e), Some(targets), resolve_rep, build_rep, axioms_rep, kernel_reps);
        }
    };

    let ax_msg = format_used_axioms(&check_res.used_axioms);
    progress(&ax_msg);
    if !check_res.illegal_axioms.is_empty() {
        let err = format_illegal_axioms(&check_res.illegal_axioms);
        axioms_rep = StepReport::str_fail(&err);
        return emit_final(false, Some(&err), Some(targets), resolve_rep, build_rep, axioms_rep, kernel_reps);
    }
    axioms_rep = StepReport::str_ok(&ax_msg);

    let mut first_kernel_err: Option<String> = None;

    // Optional `--paranoid`: export `.lake/leap/set` to a temp NDJSON file and run bundled checkers in strict sandbox.
    if !bundled_kernels.is_empty() {
        let export_file_path = sandbox_tmp.path().join("export.ndjson");
        let export_res = (|| -> Result<(), String> {
            let f = fs::File::create(&export_file_path)
                .map_err(|e| format!("{}: {e}", export_file_path.display()))?;
            let mut w = std::io::BufWriter::new(f);
            let waiting = set_dir.parent().unwrap_or(&set_dir).join("waiting");
            crate::build::export::run(&set_dir, &waiting, &targets, None, Default::default(), &mut w)?;
            w.flush().map_err(|e| e.to_string())
        })();
        match export_res {
            Ok(()) => {
                for (kname, kcmd) in &bundled_kernels {
                    if let Some(err) = run_external_checker(
                        kname,
                        kcmd,
                        &export_file_path,
                        &base_ro,
                        sandbox_tmp.path(),
                        sandboxed,
                        opts.json,
                        &mut kernel_reps,
                    ) && first_kernel_err.is_none()
                    {
                        first_kernel_err = Some(err);
                    }
                }
            }
            Err(e) => {
                for (kname, _) in &bundled_kernels {
                    kernel_reps.insert(kname.clone(), StepReport::str_fail(&e));
                }
                first_kernel_err = Some(e);
            }
        }
    }

    progress(&format!("Running {BUILTIN_KERNEL_NAME} kernel on solution"));
    if let Some(err) = check_res.kernel_error {
        progress(&format!("{BUILTIN_KERNEL_NAME} kernel rejected the solution"));
        kernel_reps.insert(BUILTIN_KERNEL_NAME.to_string(), StepReport::proc(false, String::new(), err));
        if first_kernel_err.is_none() {
            first_kernel_err = Some(format!("{BUILTIN_KERNEL_NAME} exited with 1"));
        }
    } else {
        progress(&format!("{BUILTIN_KERNEL_NAME} kernel accepts the solution"));
        kernel_reps.insert(
            BUILTIN_KERNEL_NAME.to_string(),
            StepReport::proc(true, String::new(), String::new()),
        );
    }

    emit_final(
        first_kernel_err.is_none(),
        first_kernel_err.as_deref(),
        Some(targets),
        resolve_rep,
        build_rep,
        axioms_rep,
        kernel_reps,
    )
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

#[allow(clippy::too_many_arguments)]
fn run_external_checker(
    kernel_name: &str,
    kernel_cmd: &[String],
    export_path: &Path,
    base_ro: &[PathBuf],
    sandbox_tmp: &Path,
    sandboxed: bool,
    json: bool,
    kernel_reps: &mut BTreeMap<String, StepReport>,
) -> Option<String> {
    if !json {
        println!("Running {kernel_name} kernel on solution");
    }
    let cfg_path = sandbox_tmp.join(format!("checker-{}.json", kernel_name.replace(' ', "_")));
    let cfg_json = serde_json::json!({
        "use_stdin": false,
        "export_file_path": export_path.display().to_string(),
        "permitted_axioms": STANDARD_AXIOMS,
        "unpermitted_axiom_hard_error": false,
        "num_threads": 4,
        "nat_extension": true,
        "string_extension": true,
    });
    if let Err(e) = fs::write(&cfg_path, cfg_json.to_string()) {
        let msg = format!("Error while interacting with {kernel_name} kernel: {e}");
        kernel_reps.insert(kernel_name.to_string(), StepReport::str_fail(&msg));
        return Some(msg);
    }

    let exe = PathBuf::from(&kernel_cmd[0]);
    let mut args: Vec<OsString> = kernel_cmd[1..].iter().map(OsString::from).collect();
    if kernel_name.contains("noda") {
        args.push(cfg_path.as_os_str().to_os_string());
    } else {
        args.push(export_path.as_os_str().to_os_string());
    }

    let mut ro = base_ro.to_vec();
    ro.push(export_path.to_path_buf());
    ro.push(cfg_path.clone());
    if let Some(parent) = exe.parent() {
        ro.push(parent.to_path_buf());
    }
    let policy = SandboxPolicy {
        ro_paths: ro,
        rw_paths: Vec::new(),
        allow_network: false,
        allow_whole_proc: false,
    };
    let mut envs = vec![
        (OsString::from("LEAN_ABORT_ON_PANIC"), OsString::from("1")),
        (OsString::from("HOME"), sandbox_tmp.as_os_str().to_os_string()),
        (OsString::from("TMPDIR"), sandbox_tmp.as_os_str().to_os_string()),
    ];
    if let Some(t) = std::env::var_os("LEAN_NUM_THREADS") {
        envs.push((OsString::from("LEAN_NUM_THREADS"), t));
    }

    match run_maybe_sandboxed(&exe, &args, &envs, sandbox_tmp, &policy, sandboxed) {
        Ok(out) if out.success() => {
            if !json {
                println!("{kernel_name} kernel accepts the solution");
            }
            kernel_reps.insert(
                kernel_name.to_string(),
                StepReport::proc(
                    true,
                    String::from_utf8_lossy(&out.stdout).into_owned(),
                    String::from_utf8_lossy(&out.stderr).into_owned(),
                ),
            );
            None
        }
        Ok(out) => {
            let code = out.exit_code;
            if !json {
                println!("{kernel_name} kernel rejected the solution");
            }
            let msg = format!("{kernel_name} exited with {code}");
            kernel_reps.insert(
                kernel_name.to_string(),
                StepReport::proc(
                    false,
                    String::from_utf8_lossy(&out.stdout).into_owned(),
                    String::from_utf8_lossy(&out.stderr).into_owned(),
                ),
            );
            Some(msg)
        }
        Err(e) => {
            if !json {
                println!("Error while interacting with {kernel_name} kernel");
            }
            let msg = format!("Error while interacting with {kernel_name} kernel: {e}");
            kernel_reps.insert(kernel_name.to_string(), StepReport::str_fail(&msg));
            Some(msg)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_exact_stock_check_flags_and_rejects_unknown() {
        let args: Vec<String> = ["--from-export=a.ndjson", "--paranoid", "--inadvisably-no-sandbox", "-J", "-d", "proj"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let o = parse_check_args(&args, None).expect("valid args");
        assert_eq!(o.from_export, Some(PathBuf::from("a.ndjson")));
        assert!(o.paranoid && o.inadvisably_no_sandbox && o.json);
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
}
