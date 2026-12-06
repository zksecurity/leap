//! `leap`, the command line that replaces Lake's (ideas/leap-build.md): this binary run under the name `leap`.
//!
//! - `leap build [TARGET…]`: the targets (the root package's default targets when none is named) and the workspace
//!   modules they import, as Lake resolves them (`LakeOptions`' `plan`, Lake's own code, run from leap's build of it
//!   over the base set: [`resolver`]), built from source over the
//!   toolchain's base dependency set with no stock input (`build --plan`). The modules' messages print as Lake prints
//!   them; the exit status is 1 when a module failed. The workspace's own modules build over the set of its other
//!   packages' modules over the base set ([`Workspace::dependency_set`]), which a build of those makes first while the
//!   user's cache lacks one of them ([`Workspace::build`]). The built modules
//!   and the set built over make the workspace's set, `.lake/leap/set`. An executable target also gets its file, a
//!   program executable (`crate::launch`) that runs its root's `main` from the workspace's set with its arguments.
//!   The plan is cached while what the resolver observed holds (`build::plan_cache`).
//! - `leap exe NAME [ARG…]`: executable NAME built, its file written and run with ARG…: the program's output, then its
//!   exit status.
//! - `leap lean FILE`: the workspace module whose source is FILE built, its messages printed.
//! - `leap cache get`: the workspace's dependency modules from the release server's cache
//!   (`build::dependency_cache`) into the user's cache, which `leap build` and `leap exe` also try before building them
//!   from source; `leap cache key` prints the archive's path on the server; `leap cache pack DIR` writes the archive
//!   of the dependency modules a build put in the user's cache to `DIR`, for the server.
//!
//! `-d DIR` before the command names the workspace's directory, the current directory otherwise. The toolchain is
//! leap's ([`TOOLCHAIN`]), installed by elan, as Lake's is the one it comes with; its base dependency set, Lean core and
//! the meta layer's LeapMeta built by leap, is the set installed at `~/.cache/leap/toolchains/NAME`, NAME the
//! toolchain's directory name under elan's: every build and program runs on it ([`use_toolchain`]), and the runtime
//! refuses a set whose LeapMeta is not the binary's.
use crate::build::plan::Plan;
use crate::build::plan_cache;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// The Lean toolchain leap builds with (`artifact`'s Lean version).
const TOOLCHAIN: &str = env!("LEAN_TOOLCHAIN");
const LEAN_VERSION: &str = env!("LEAN_VERSION");
const LEAN_VERSION_TAG: &str = concat!(env!("LEAN_VERSION"), "-leap");
const LAKE_VERSION: &str = "5.0.0-leap";
/// Stock Lean's githash, which its `.olean` files and the traces of Lake's builds with it hold.
const STOCK_GITHASH: &str = env!("LEAN_GITHASH");
const LEAP_VERSION: &str = env!("LEAP_VERSION");
const LEAP_COMMIT: &str = env!("LEAP_COMMIT");

fn leap_version_line() -> String {
    let format = crate::artifact::hex(&crate::artifact::toolchain());
    format!("leap {LEAP_VERSION} ({LEAP_COMMIT}, Lean {LEAN_VERSION}, artifact format {})", &format[..8])
}

fn print_leap_help() {
    println!(
        "\
Usage: leap [OPTIONS] <command> [args...]

Commands:
  build [OPTIONS] [TARGET...]   Build targets (or default targets) and their imports
  exe NAME [ARG...]             Build and run an executable target (alias: exec)
  test [-- ARG...]              Run the root package's test driver
  lint [-- ARG...]              Run the root package's lint driver
  check-test, check-lint        Exit 0 when a test or lint driver is configured, 1 otherwise
  lean [OPTIONS] FILE           Build a workspace or standalone Lean file
  update [OPTIONS] [TAG]        Update leap to the latest release (alias: self-update)
  cache <get|status|clean>      Manage leap's dependency and build caches
  serve [-- ARGS...]            Run the Lean language server
  clean                         Remove .lake/leap and .lake/build

Options:
  -d, --dir DIR                 Use DIR as the workspace directory
  -q, --quiet                   Hide progress and informational output
  -v, --verbose                 Show verbose output (including cached modules)
  --log-level LEVEL             Minimum log level to display (trace|info|warning|error)
  --wfail                       Fail the build if warnings are logged
  --iofail                      Fail the build if info or warnings are logged
  --fail-level LEVEL            Minimum log level that fails a build
  -j, --jobs N                  Build with N parallel lanes
  -R, --reconfigure             Re-evaluate the workspace configuration
  --no-cache, --offline         Skip remote dependency cache downloads
  --no-olean                    Build every module with leap, checked by leap's kernel: no stock .olean files
  -V, --version                 Print version information
  -h, --help                    Print this help message"
    );
}

fn print_cache_help() {
    println!(
        "\
Usage: leap [OPTIONS] cache <subcommand>

Subcommands:
  get                 Download the workspace's dependencies from the leap cache
  status              Show ~/.cache/leap disk usage by category
  clean               Clear cached build data under ~/.cache/leap (keeps toolchains)
  key                 Print the dependency cache archive keys for this workspace
  pack DIR            Pack cached dependency modules into DIR"
    );
}

fn print_update_help() {
    println!(
        "\
Usage: leap update [OPTIONS] [TAG]
       leap self-update [OPTIONS] [TAG]

Update leap to the latest published release (or a specific TAG like v0.1.1),
keeping the elan `leap` toolchain link and editor setup up to date.

Options:
  --check             Check for a newer release without installing
  --force             Reinstall even if already on the target version
  --prune             Remove the installed releases other than the active one
  -h, --help          Print this help message"
    );
}

fn print_build_help() {
    println!(
        "\
Usage: leap [OPTIONS] build [OPTIONS] [TARGET...]

Build targets (or default targets when none are given) and their imports.

Options:
  -d, --dir DIR         Use DIR as the workspace directory
  -q, --quiet           Hide progress and informational output
  -v, --verbose         Show verbose output (including cached modules)
  --log-level LEVEL     Minimum log level to display (trace|info|warning|error)
  --wfail               Fail the build if warnings are logged
  --iofail              Fail the build if info or warnings are logged
  --fail-level LEVEL    Minimum log level that fails a build
  -j, --jobs N          Build with N parallel lanes
  -R, --reconfigure     Re-evaluate the workspace configuration
  --no-cache, --offline Skip remote dependency cache downloads
  --no-olean            Build every module with leap, checked by leap's kernel: no stock .olean files
  -h, --help            Print this help message"
    );
}

fn print_exe_help() {
    println!(
        "\
Usage: leap [OPTIONS] exe [OPTIONS] NAME [ARG...]

Build executable target NAME and run it with ARG...
Options before NAME configure the build; all arguments after NAME are passed to NAME."
    );
}

fn print_driver_help(kind: &str) {
    println!(
        "\
Usage: leap [OPTIONS] {kind} [-- ARG...]

Run the root package's {kind} driver as `lake {kind}` runs it: a script, an executable{lib}, with the
driver's configured arguments followed by ARG...",
        lib = if kind == "test" { " (built, then run) or a library (built)" } else { " (built, then run)" },
    );
}

fn print_lake_update_help() {
    println!(
        "\
Usage: lake update [OPTIONS] [PACKAGE...]

Update the root package's dependencies (all, or the PACKAGEs and what they require) as Lake does: resolve them, fetch
them, write lake-manifest.json and run the packages' post-update hooks. When Mathlib is among them, get leap's cache of
the dependencies instead of the stock .olean files Mathlib's hook gets."
    );
}

fn print_lean_help() {
    println!(
        "\
Usage: leap [OPTIONS] lean [OPTIONS] FILE

Elaborate and check a workspace module or standalone .lean file."
    );
}

fn print_serve_help() {
    println!(
        "\
Usage: leap [OPTIONS] serve [-- ARGS...]

Run the Lean language server."
    );
}

fn print_clean_help() {
    println!(
        "\
Usage: leap [OPTIONS] clean

Remove .lake/leap and .lake/build."
    );
}

fn print_env_help() {
    println!(
        "\
Usage: lake env [OPTIONS] <cmd> [args...]

Run a command in the workspace environment (with leap's toolchain on PATH).
`lake env lean FILE` elaborates FILE with leap."
    );
}

fn print_lean_shim_help() {
    println!(
        "\
Usage: lean [OPTIONS] [FILE]

Leap Lean toolchain shim (Lean {LEAN_VERSION_TAG}).

Options:
  -v, --version         Print version information
  -h, --help            Print this help message
  --print-prefix        Print the toolchain prefix directory
  --print-libdir        Print the toolchain Lean library directory
  --server [ARGS...]    Run the Lean language server
  --worker [ARGS...]    Run a Lean language server file worker
  --run FILE [ARG...]   Elaborate and run FILE"
    );
}

/// Diagnostic and output log level, ordered from least to most severe (`Lake.LogLevel`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum LogLevel {
    Trace,
    Info,
    Warning,
    Error,
}

impl LogLevel {
    fn parse(s: &str) -> Option<Self> {
        match s.to_ascii_lowercase().as_str() {
            "trace" => Some(Self::Trace),
            "info" | "information" => Some(Self::Info),
            "warn" | "warning" => Some(Self::Warning),
            "error" => Some(Self::Error),
            _ => None,
        }
    }

    fn of_severity(s: &str) -> Self {
        match s {
            "error" => Self::Error,
            "warning" => Self::Warning,
            "info" => Self::Info,
            _ => Self::Trace,
        }
    }
}

/// Output verbosity (`-q` / `--quiet`, default, `-v` / `--verbose`), matching `Lake.Verbosity`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Verbosity {
    Quiet,
    Normal,
    Verbose,
}

impl Verbosity {
    fn min_log_level(self) -> LogLevel {
        match self {
            Self::Quiet => LogLevel::Warning,
            Self::Normal => LogLevel::Info,
            Self::Verbose => LogLevel::Trace,
        }
    }
}

/// Where a command's build log goes, as Lake's `mkBuildConfig` sends it: `build`'s to standard output, ending
/// with its success line; the others' (`exe`, `lean`) to standard error, without it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum LogStream {
    Build,
    Other,
}

/// Terminal ANSI output mode (matching Lake's `--ansi` / `--no-ansi`).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
enum AnsiMode {
    #[default]
    Auto,
    Ansi,
    NoAnsi,
}

/// Resolved per-build logging and execution settings derived from [`CliOptions`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct BuildCfg {
    stream: LogStream,
    verbosity: Verbosity,
    out_level: LogLevel,
    fail_level: LogLevel,
    jobs: Option<usize>,
    reconfigure: bool,
    no_cache: bool,
    use_ansi: bool,
    /// Leap's own builds alone: stock's `.olean` files are not converted, and the user's cache's stand-ins of them, and
    /// what was built over those, are not taken (`--no-olean`).
    no_olean: bool,
    /// Convert existing up-to-date stock `.olean` files and reuse cached artifacts only; never elaborate from source
    /// (`--olean-only`, used by LSP `dependencyBuildMode = "never"`).
    olean_only: bool,
}

impl BuildCfg {
    fn new(stream: LogStream, opts: &CliOptions) -> Self {
        use std::io::IsTerminal;
        let use_ansi = match opts.ansi {
            AnsiMode::Ansi => true,
            AnsiMode::NoAnsi => false,
            AnsiMode::Auto => match stream {
                LogStream::Build => std::io::stdout().is_terminal(),
                LogStream::Other => std::io::stderr().is_terminal(),
            },
        };
        Self {
            stream,
            verbosity: opts.verbosity,
            out_level: opts.out_level(),
            fail_level: opts.fail_level,
            jobs: opts.jobs,
            reconfigure: opts.reconfigure,
            no_cache: opts.no_cache || opts.offline,
            use_ansi,
            no_olean: opts.no_olean,
            olean_only: opts.olean_only,
        }
    }

    fn show_progress(self) -> bool {
        self.verbosity != Verbosity::Quiet
    }

    fn show_info(self) -> bool {
        self.show_progress() && self.out_level <= LogLevel::Info
    }

    fn is_verbose(self) -> bool {
        self.verbosity == Verbosity::Verbose
    }
}

/// Lake-compatible CLI options shared across `leap` and `lake` entry points, accepted both before and after
/// subcommands (matching `Lake/CLI/Main.lean`'s `processLeadingOptions` / `processOptions`).
#[derive(Clone, Debug, PartialEq, Eq)]
struct CliOptions {
    dir: Option<PathBuf>,
    wants_help: bool,
    wants_version: bool,
    verbosity: Verbosity,
    out_level: Option<LogLevel>,
    fail_level: LogLevel,
    jobs: Option<usize>,
    reconfigure: bool,
    no_cache: bool,
    offline: bool,
    ansi: AnsiMode,
    no_olean: bool,
    olean_only: bool,
}

impl Default for CliOptions {
    fn default() -> Self {
        Self {
            dir: None,
            wants_help: false,
            wants_version: false,
            verbosity: Verbosity::Normal,
            out_level: None,
            fail_level: LogLevel::Error,
            jobs: None,
            reconfigure: false,
            no_cache: false,
            offline: false,
            ansi: AnsiMode::Auto,
            no_olean: false,
            olean_only: false,
        }
    }
}

fn parse_jobs_value(value: &str) -> Result<usize, String> {
    let n: usize = value
        .parse()
        .map_err(|_| format!("invalid value `{value}` for `--jobs`: expected a positive integer"))?;
    if n == 0 {
        return Err("invalid value `0` for `--jobs`: must be at least 1".to_owned());
    }
    Ok(n)
}

fn parse_log_level_value(flag: &str, value: &str) -> Result<LogLevel, String> {
    LogLevel::parse(value).ok_or_else(|| {
        format!("invalid value `{value}` for `{flag}`: expected `trace`, `info`, `warning`, or `error`")
    })
}

impl CliOptions {
    fn out_level(&self) -> LogLevel {
        self.out_level.unwrap_or_else(|| self.verbosity.min_log_level())
    }

    fn workspace_dir(&self) -> (PathBuf, bool) {
        match &self.dir {
            Some(d) => (d.clone(), true),
            None => (std::env::current_dir().expect("the current directory"), false),
        }
    }

    /// Consume one Lake/leap option at `args[*i]`, advancing `*i`. Returns `Ok(false)` when `args[*i]` is not
    /// an option (`--`, `-`, or a positional argument).
    fn parse_one(&mut self, args: &[String], i: &mut usize) -> Result<bool, String> {
        let Some(arg) = args.get(*i) else { return Ok(false) };
        if arg == "--" || arg == "-" || !arg.starts_with('-') {
            return Ok(false);
        }
        if arg.starts_with("--") {
            let (flag, eq_val) = match arg.split_once('=') {
                Some((f, v)) => (f, Some(v)),
                None => (arg.as_str(), None),
            };
            let take_val = |i: &mut usize, what: &str| -> Result<&str, String> {
                if let Some(v) = eq_val {
                    *i += 1;
                    Ok(v)
                } else if let Some(v) = args.get(*i + 1) {
                    *i += 2;
                    Ok(v.as_str())
                } else {
                    Err(format!("expected {what} after `{flag}`"))
                }
            };
            let no_val = |i: &mut usize| -> Result<(), String> {
                if eq_val.is_some() {
                    Err(format!("option `{flag}` does not take a value"))
                } else {
                    *i += 1;
                    Ok(())
                }
            };
            match flag {
                "--help" => {
                    no_val(i)?;
                    self.wants_help = true;
                }
                "--version" => {
                    no_val(i)?;
                    self.wants_version = true;
                }
                "--dir" => {
                    let v = take_val(i, "a directory")?;
                    self.dir = Some(PathBuf::from(v));
                }
                "--quiet" => {
                    no_val(i)?;
                    self.verbosity = Verbosity::Quiet;
                }
                "--verbose" => {
                    no_val(i)?;
                    self.verbosity = Verbosity::Verbose;
                }
                "--log-level" => {
                    let v = take_val(i, "a log level")?;
                    self.out_level = Some(parse_log_level_value(flag, v)?);
                }
                "--fail-level" => {
                    let v = take_val(i, "a log level")?;
                    self.fail_level = parse_log_level_value(flag, v)?;
                }
                "--wfail" => {
                    no_val(i)?;
                    self.fail_level = LogLevel::Warning;
                }
                "--iofail" => {
                    no_val(i)?;
                    self.fail_level = LogLevel::Info;
                }
                "--jobs" => {
                    let v = take_val(i, "a positive integer")?;
                    self.jobs = Some(parse_jobs_value(v)?);
                }
                "--reconfigure" => {
                    no_val(i)?;
                    self.reconfigure = true;
                }
                "--no-cache" => {
                    no_val(i)?;
                    self.no_cache = true;
                }
                "--try-cache" => {
                    no_val(i)?;
                    self.no_cache = false;
                }
                "--offline" => {
                    no_val(i)?;
                    self.offline = true;
                }
                "--ansi" => {
                    no_val(i)?;
                    self.ansi = AnsiMode::Ansi;
                }
                "--no-ansi" => {
                    no_val(i)?;
                    self.ansi = AnsiMode::NoAnsi;
                }
                "--no-olean" => {
                    no_val(i)?;
                    self.no_olean = true;
                }
                "--olean-only" => {
                    no_val(i)?;
                    self.olean_only = true;
                }
                // Standard Lake flags whose semantics leap already satisfies or treats as benign no-ops.
                "--allow-empty" | "--keep-toolchain" | "--old" | "--rehash" | "--fail-fast" => {
                    no_val(i)?;
                }
                _ => return Err(format!("unknown option `{arg}` (run `leap --help` for usage)")),
            }
            return Ok(true);
        }

        // Short options (`-x`, `-dDIR`, `-d=DIR`, `-jN`, `-j=N`).
        match arg.as_str() {
            "-h" => {
                self.wants_help = true;
                *i += 1;
            }
            "-V" => {
                self.wants_version = true;
                *i += 1;
            }
            "-q" => {
                self.verbosity = Verbosity::Quiet;
                *i += 1;
            }
            "-v" => {
                self.verbosity = Verbosity::Verbose;
                *i += 1;
            }
            "-R" => {
                self.reconfigure = true;
                *i += 1;
            }
            "-H" => {
                *i += 1;
            }
            "-d" => {
                let Some(v) = args.get(*i + 1) else {
                    return Err("expected a directory after `-d`".to_owned());
                };
                self.dir = Some(PathBuf::from(v));
                *i += 2;
            }
            s if s.starts_with("-d=") => {
                self.dir = Some(PathBuf::from(&s[3..]));
                *i += 1;
            }
            s if s.starts_with("-d") => {
                self.dir = Some(PathBuf::from(&s[2..]));
                *i += 1;
            }
            "-j" => {
                let Some(v) = args.get(*i + 1) else {
                    return Err("expected a positive integer after `-j`".to_owned());
                };
                self.jobs = Some(parse_jobs_value(v)?);
                *i += 2;
            }
            s if s.starts_with("-j=") => {
                self.jobs = Some(parse_jobs_value(&s[3..])?);
                *i += 1;
            }
            s if s.starts_with("-j") => {
                self.jobs = Some(parse_jobs_value(&s[2..])?);
                *i += 1;
            }
            _ => return Err(format!("unknown option `{arg}` (run `leap --help` for usage)")),
        }
        Ok(true)
    }

    /// Consume leading options until the first non-option argument or `--` (matching Lake's `processLeadingOptions`).
    fn parse_leading(&mut self, args: &[String], i: &mut usize) -> Result<(), String> {
        while self.parse_one(args, i)? {}
        Ok(())
    }

    /// Consume all options interleaved with positional arguments until `--`, returning `(positionals, after_dash_dash)`
    /// (matching Lake's `processOptions`).
    fn parse_all(&mut self, args: &[String], i: &mut usize) -> Result<(Vec<String>, Vec<String>), String> {
        let mut positionals = Vec::new();
        let mut after_dd = Vec::new();
        while *i < args.len() {
            if args[*i] == "--" {
                *i += 1;
                after_dd.extend_from_slice(&args[*i..]);
                *i = args.len();
                break;
            }
            if self.parse_one(args, i)? {
                continue;
            }
            positionals.push(args[*i].clone());
            *i += 1;
        }
        Ok((positionals, after_dd))
    }
}

/// A copy of `from` at `to`, writable by its owner whatever `from`'s mode (Lake rewrites a configuration's trace in
/// place, and stock's builds leave theirs read-only): whether it was made.
fn copy_writable(from: &Path, to: &Path) -> bool {
    use std::os::unix::fs::PermissionsExt;
    std::fs::copy(from, to).is_ok() && std::fs::set_permissions(to, std::fs::Permissions::from_mode(0o644)).is_ok()
}

fn has_lakefile(dir: &Path) -> bool {
    dir.join("lakefile.lean").is_file() || dir.join("lakefile.toml").is_file()
}

fn is_supported_toolchain(tc: &str) -> bool {
    let tc = tc.trim();
    if tc.is_empty() {
        return true;
    }
    // Path-based toolchains (used by Lean's own tests and local builds) and custom leap elan link names.
    if tc.starts_with('/') || tc.starts_with("./") || tc.starts_with("../") {
        return true;
    }
    if tc == "leap" || tc.starts_with("leap-") || tc.starts_with("leap:") {
        return true;
    }
    [
        TOOLCHAIN,
        concat!("leanprover/lean4:", env!("LEAN_VERSION")),
        concat!(env!("LEAN_TOOLCHAIN"), "-leap"),
        concat!("v", env!("LEAN_VERSION")),
        LEAN_VERSION,
        concat!("v", env!("LEAN_VERSION"), "-leap"),
        LEAN_VERSION_TAG,
    ]
    .contains(&tc)
}

/// Fast-fail only when `lean-toolchain` exists and explicitly names a different Lean version.
/// Like Lake, missing or empty `lean-toolchain` files are allowed.
fn check_lean_toolchain(dir: &Path) {
    let path = dir.join("lean-toolchain");
    match std::fs::read_to_string(&path) {
        Ok(text) => {
            if !is_supported_toolchain(&text) {
                fail(&format!(
                    "unsupported lean-toolchain '{}' in {}: leap builds Lean {LEAN_VERSION} ({TOOLCHAIN})",
                    text.trim(),
                    dir.display()
                ));
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => fail(&format!("{}: {e}", path.display())),
    }
}

fn validate_workspace_dir(dir: &Path) {
    if !dir.exists() {
        fail(&format!("{}: directory does not exist", dir.display()));
    }
    if !dir.is_dir() {
        fail(&format!("{}: not a directory", dir.display()));
    }
}

/// Active temporary directories created by this process (e.g. `/tmp/leap-run-*`, `/tmp/leap-lean-*`),
/// cleaned up on normal exit, error exit, and `SIGINT`/`SIGTERM`.
static TEMP_DIRS: std::sync::Mutex<Vec<PathBuf>> = std::sync::Mutex::new(Vec::new());
static TEMP_SEQ: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> Self {
        let seq = TEMP_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let name = if seq == 0 {
            format!("{prefix}-{}", std::process::id())
        } else {
            format!("{prefix}-{}-{seq}", std::process::id())
        };
        let dir = std::env::temp_dir().join(name);
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap_or_else(|e| fail(&format!("{}: {e}", dir.display())));
        TEMP_DIRS.lock().unwrap_or_else(|e| e.into_inner()).push(dir.clone());
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let mut dirs = TEMP_DIRS.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(pos) = dirs.iter().rposition(|p| p == &self.0) {
            dirs.remove(pos);
        }
        drop(dirs);
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn cleanup_temp_dirs() {
    let dirs = {
        let mut guard = TEMP_DIRS.lock().unwrap_or_else(|e| e.into_inner());
        std::mem::take(&mut *guard)
    };
    for dir in dirs {
        let _ = std::fs::remove_dir_all(&dir);
    }
}

fn exit_clean(code: i32) -> ! {
    clear_any_transient();
    cleanup_temp_dirs();
    std::process::exit(code)
}

fn format_duration_ms(ms: u64) -> String {
    if ms < 1000 {
        format!("{ms}ms")
    } else if ms < 60_000 {
        format!("{:.1}s", ms as f64 / 1000.0)
    } else {
        let mins = ms / 60_000;
        let secs = (ms % 60_000) as f64 / 1000.0;
        format!("{mins}m{secs:.1}s")
    }
}

fn exe_root() -> Option<PathBuf> {
    let exe = std::env::current_exe().ok()?;
    let bin = exe.parent()?;
    bin.parent().map(Path::to_path_buf)
}

/// Format a concise summary of distinct non-root package names (up to 4) for phase banners.
fn format_dep_packages(deps: &[&crate::build::plan::Module]) -> String {
    let mut pkgs: Vec<&str> = Vec::new();
    for m in deps {
        if let Some(pkg) = m.package.as_deref()
            && !pkgs.contains(&pkg)
        {
            pkgs.push(pkg);
        }
    }
    if pkgs.is_empty() {
        return String::new();
    }
    if pkgs.len() <= 4 {
        format!(": {}", pkgs.join(", "))
    } else {
        format!(": {}, +{} more", pkgs[..4].join(", "), pkgs.len() - 4)
    }
}

/// Extract the most informative trailing lines (preferring any panic/fatal line) from a child build log.
fn extract_log_tail(text: &str, max_lines: usize) -> String {
    let lines: Vec<&str> = text.lines().filter(|l| !l.trim().is_empty()).collect();
    if lines.is_empty() {
        return String::new();
    }
    let window_start = lines.len().saturating_sub(60);
    if let Some(rel) = lines[window_start..]
        .iter()
        .rposition(|l| l.contains("panicked at") || l.contains("fatal runtime error"))
    {
        let start = window_start + rel;
        let end = (start + max_lines).min(lines.len());
        return lines[start..end].join("\n");
    }
    let start = lines.len().saturating_sub(max_lines);
    lines[start..].join("\n")
}

fn fail_with_log(summary: &str, log: &Path) -> ! {
    let tail = std::fs::read_to_string(log)
        .ok()
        .map(|s| extract_log_tail(&s, 20))
        .unwrap_or_default();
    if tail.is_empty() {
        fail(&format!("{summary} (see {})", log.display()));
    } else {
        fail(&format!("{summary} (log: {}):\n{tail}", log.display()));
    }
}

pub fn main(args: &[String]) -> i32 {
    dispatch(args, false)
}

/// Entry point when invoked under the name `lake` (from an `elan` custom toolchain).
pub fn lake_main(args: &[String]) -> i32 {
    dispatch(args, true)
}

fn print_version(as_lake: bool) {
    if as_lake {
        println!("Lake version {LAKE_VERSION} (Lean version {LEAN_VERSION_TAG})");
    } else {
        println!("{}", leap_version_line());
    }
}

fn dispatch(args: &[String], as_lake: bool) -> i32 {
    if args.is_empty() {
        print_leap_help();
        return 0;
    }
    let mut opts = CliOptions::default();
    let mut i = 0;
    if let Err(e) = opts.parse_leading(args, &mut i) {
        fail_usage(&e);
    }
    if opts.wants_version && i == args.len() {
        print_version(as_lake);
        maybe_hint_update(as_lake, opts.verbosity == Verbosity::Quiet, opts.offline);
        return 0;
    }
    if i == args.len() {
        if opts.wants_help {
            print_leap_help();
            return 0;
        }
        fail_usage("expected a command (run `leap --help` for usage)");
    }
    if opts.wants_version {
        print_version(as_lake);
        return 0;
    }

    let cmd = args[i].as_str();
    i += 1;

    if as_lake && !matches!(cmd, "build" | "update" | "exe" | "exec" | "test" | "check-test" | "lint" | "check-lint" | "lean" | "serve" | "clean" | "env" | "help") {
        // Matches vscode-lean4's `lake.ts` SubCommandNotFound check.
        eprintln!("error: unknown command '{cmd}'");
        return 1;
    }

    match cmd {
        "help" => {
            match args.get(i).map(String::as_str) {
                Some("build") => print_build_help(),
                Some("exe" | "exec") => print_exe_help(),
                Some(kind @ ("test" | "lint")) => print_driver_help(kind),
                Some("lean") => print_lean_help(),
                Some("update" | "self-update") => print_update_help(),
                Some("cache") => print_cache_help(),
                Some("serve") => print_serve_help(),
                Some("clean") => print_clean_help(),
                Some("env") => print_env_help(),
                _ => print_leap_help(),
            }
            0
        }
        "build" => {
            let (mut targets, extra) = match opts.parse_all(args, &mut i) {
                Ok(parsed) => parsed,
                Err(e) => fail_usage(&e),
            };
            if opts.wants_help {
                print_build_help();
                return 0;
            }
            targets.extend(extra);
            let ws = workspace_at(&opts.workspace_dir().0);
            let cfg = BuildCfg::new(LogStream::Build, &opts);
            let plan = ws.plan(&targets, cfg);
            let modules = plan_modules(&plan);
            let failed = ws.build_with_exes(&plan, &modules, cfg, true, true);
            maybe_hint_update(as_lake, opts.verbosity == Verbosity::Quiet, opts.offline);
            if failed { 1 } else { 0 }
        }
        // Lake's `lake update`; `leap update` updates leap.
        "update" if as_lake => {
            let (packages, rest) = match opts.parse_all(args, &mut i) {
                Ok(parsed) => parsed,
                Err(e) => fail_usage(&e),
            };
            if opts.wants_help {
                print_lake_update_help();
                return 0;
            }
            if !rest.is_empty() {
                fail(&format!("unexpected arguments: {}", rest.join(" ")));
            }
            let ws = workspace_at(&opts.workspace_dir().0);
            let code = ws.update(&packages, BuildCfg::new(LogStream::Build, &opts));
            if code != 0 { return code; }
            // Mathlib's post-update hook gets stock's .olean files (`lake exe cache get`), which leap does not read: the
            // update runs without it (`MATHLIB_NO_CACHE_ON_UPDATE`), and leap gets its own cache of the dependencies, as
            // `lake exe cache get` does here. Dependencies the leap cache has no build of are built from source by the
            // first `leap build`, which `cache_get` says: the update has succeeded either way.
            if ws.has_package("mathlib") && std::env::var("MATHLIB_NO_CACHE_ON_UPDATE").as_deref() != Ok("1") {
                ws.cache_get(BuildCfg::new(LogStream::Build, &opts));
            }
            0
        }
        "update" | "self-update" => run_self_update(&args[i..], &opts),
        "exe" | "exec" => {
            if let Err(e) = opts.parse_leading(args, &mut i) {
                fail_usage(&e);
            }
            if opts.wants_help {
                print_exe_help();
                return 0;
            }
            if args.get(i).map(String::as_str) == Some("--") {
                i += 1;
            }
            let Some(name) = args.get(i) else {
                fail_usage("expected `exe NAME [ARG...]` (run `leap exe --help` for usage)");
            };
            let rest = &args[i + 1..];
            let (workspace, _) = opts.workspace_dir();
            if name == "cache" {
                // Mathlib's `cache` executable fetches stock's `.olean` files, which leap does not read: its `get` is leap's.
                let cfg = BuildCfg::new(LogStream::Build, &opts);
                return match rest.first().map(String::as_str) {
                    Some("get" | "get!") => {
                        if cfg.show_info() {
                            println!("`lake exe cache get` fetches stock Lean's .olean files; getting leap's cache of the dependencies instead");
                        }
                        workspace_at(&workspace).cache_get(cfg)
                    }
                    _ => fail("`lake exe cache` manages stock Lean's .olean files, which leap does not read: `leap cache get` gets leap's"),
                };
            }
            run_exe(&workspace_at(&workspace), name, rest, BuildCfg::new(LogStream::Other, &opts))
        }
        "test" | "lint" | "check-test" | "check-lint" => {
            let (positionals, rest) = match opts.parse_all(args, &mut i) {
                Ok(parsed) => parsed,
                Err(e) => fail_usage(&e),
            };
            let kind = cmd.trim_start_matches("check-");
            if opts.wants_help {
                print_driver_help(kind);
                return 0;
            }
            if !positionals.is_empty() {
                fail(&format!("unexpected arguments: {}", positionals.join(" ")));
            }
            let ws = workspace_at(&opts.workspace_dir().0);
            let cfg = BuildCfg::new(LogStream::Other, &opts);
            let driver = ws.driver(kind);
            if cmd.starts_with("check-") {
                return if driver.kind != "none" || driver.builtin_lint { 0 } else { 1 };
            }
            if driver.builtin_lint {
                fail("the root package enables builtin linting (`builtinLint`), which runs on stock Lean's .olean files: leap does not build them");
            }
            let args = [driver.args, rest].concat();
            match driver.kind.as_str() {
                "script" => ws.run_script(&driver.package, &driver.name, &args),
                "exe" => run_exe(&ws, &driver.target, &args, cfg),
                "lib" => {
                    if !args.is_empty() {
                        fail(&format!("{}: arguments cannot be passed to a library test driver", driver.package));
                    }
                    let cfg = BuildCfg::new(LogStream::Build, &opts);
                    let plan = ws.plan(std::slice::from_ref(&driver.target), cfg);
                    if ws.build_with_exes(&plan, &plan_modules(&plan), cfg, true, true) { 1 } else { 0 }
                }
                _ => fail(&driver.message),
            }
        }
        "cache" => {
            if let Err(e) = opts.parse_leading(args, &mut i) {
                fail_usage(&e);
            }
            if opts.wants_help {
                print_cache_help();
                return 0;
            }
            let (workspace, _) = opts.workspace_dir();
            match &args[i..] {
                [sub] if sub == "status" => cache_status(&crate::elab::lean_meta::cache_dir()),
                [sub] if sub == "clean" => cache_clean(&crate::elab::lean_meta::cache_dir()),
                [sub] if sub == "key" => {
                    let cfg = BuildCfg::new(LogStream::Other, &opts);
                    let ws = workspace_at(&workspace);
                    let plan = ws.plan(&[], cfg);
                    for (package, key) in ws.package_keys(&plan) {
                        println!("{package} {}", crate::build::dependency_cache::archive_path(&key));
                    }
                    0
                }
                [sub] if sub == "get" => {
                    let cfg = BuildCfg::new(LogStream::Build, &opts);
                    workspace_at(&workspace).cache_get(cfg)
                }
                [sub, out] if sub == "pack" => {
                    let cfg = BuildCfg::new(LogStream::Build, &opts);
                    workspace_at(&workspace).pack_dependencies(Path::new(out), cfg)
                }
                _ => fail_usage("expected `cache <get|status|clean|key|pack DIR>` (run `leap cache --help` for usage)"),
            }
        }
        "lean" => {
            let (positionals, after_dd) = match opts.parse_all(args, &mut i) {
                Ok(parsed) => parsed,
                Err(e) => fail_usage(&e),
            };
            if opts.wants_help {
                print_lean_help();
                return 0;
            }
            let file = match (positionals.as_slice(), after_dd.as_slice()) {
                ([f], []) | ([], [f]) => f.as_str(),
                ([], []) => fail_usage("expected `lean FILE` (run `leap lean --help` for usage)"),
                _ => fail_usage("expected a single FILE for `leap lean` (run `leap lean --help` for usage)"),
            };
            let (workspace, workspace_explicit) = opts.workspace_dir();
            let workspace = std::path::absolute(&workspace).expect("the workspace's directory");
            validate_workspace_dir(&workspace);
            let cfg = BuildCfg::new(LogStream::Other, &opts);
            run_leap_lean(&workspace, workspace_explicit, file, cfg)
        }
        "serve" => {
            let (positionals, after_dd) = match opts.parse_all(args, &mut i) {
                Ok(parsed) => parsed,
                Err(e) => fail_usage(&e),
            };
            if opts.wants_help {
                print_serve_help();
                return 0;
            }
            if !positionals.is_empty() {
                fail_usage(&format!(
                    "unexpected argument `{}` for `leap serve` (pass server arguments after `--`)",
                    positionals[0]
                ));
            }
            let (workspace, _) = opts.workspace_dir();
            let workspace = std::path::absolute(&workspace).expect("the workspace's directory");
            validate_workspace_dir(&workspace);
            if opts.verbosity == Verbosity::Verbose {
                // SAFETY: `serve` has not spawned any threads yet.
                unsafe { std::env::set_var("LEAP_VERBOSE", "1"); }
            }
            let _ = std::env::set_current_dir(&workspace);
            crate::lsp::serve(&after_dd, true)
        }
        "env" => {
            let mut rest = &args[i..];
            if rest.first().is_some_and(|a| a == "--help" || a == "-h") || opts.wants_help {
                print_env_help();
                return 0;
            }
            if rest.first().is_some_and(|a| a == "--") {
                rest = &rest[1..];
            }
            let Some((prog, prog_args)) = rest.split_first() else {
                fail_usage("expected a command after `env` (run `lake env --help` for usage)");
            };
            let (workspace, workspace_explicit) = opts.workspace_dir();
            let workspace = std::path::absolute(&workspace).expect("the workspace's directory");
            validate_workspace_dir(&workspace);
            if prog == "lean" {
                let is_shim_flag = prog_args.first().is_some_and(|a| {
                    matches!(
                        a.as_str(),
                        "--version" | "-v" | "--help" | "-h" | "--print-prefix" | "--print-libdir" | "--server" | "--worker" | "--run"
                    )
                });
                if is_shim_flag || prog_args.is_empty() {
                    return lean_main(prog_args);
                }
                if prog_args.len() == 1 && !prog_args[0].starts_with('-') {
                    let cfg = BuildCfg::new(LogStream::Other, &opts);
                    return run_leap_lean(&workspace, workspace_explicit, &prog_args[0], cfg);
                }
            }
            let mut path_entries: Vec<PathBuf> = Vec::new();
            if let Ok(exe) = std::env::current_exe()
                && let Some(dir) = exe.parent()
            {
                path_entries.push(dir.to_path_buf());
            }
            let bin_dir = workspace.join(".lake/build/bin");
            if bin_dir.is_dir() {
                path_entries.push(bin_dir);
            }
            if let Some(existing) = std::env::var_os("PATH") {
                path_entries.extend(std::env::split_paths(&existing));
            }
            let joined_path = std::env::join_paths(path_entries).unwrap_or_default();
            let status = std::process::Command::new(prog)
                .args(prog_args)
                .env("PATH", joined_path)
                .status()
                .unwrap_or_else(|e| fail(&format!("{prog}: {e}")));
            status.code().unwrap_or(1)
        }
        "clean" => {
            let (positionals, after_dd) = match opts.parse_all(args, &mut i) {
                Ok(parsed) => parsed,
                Err(e) => fail_usage(&e),
            };
            if opts.wants_help {
                print_clean_help();
                return 0;
            }
            if !positionals.is_empty() || !after_dd.is_empty() {
                fail_usage("`leap clean` takes no arguments");
            }
            let (workspace, _) = opts.workspace_dir();
            let workspace = std::path::absolute(&workspace).expect("the workspace's directory");
            validate_workspace_dir(&workspace);
            for rel in [".lake/leap", ".lake/build"] {
                let p = workspace.join(rel);
                if p.exists() {
                    std::fs::remove_dir_all(&p).unwrap_or_else(|e| fail(&format!("{}: {e}", p.display())));
                }
            }
            0
        }
        other => fail_usage(&format!("unknown command `{other}` (run `leap --help` for usage)")),
    }
}

/// The installation of [`TOOLCHAIN`] in elan's directory (`ELAN_HOME`, `~/.elan`), or the release's bundled
/// `elan/toolchains/<name>` directory beside the binary: the toolchain prefix Lake is given, of which leap runs and
/// reads nothing.
pub(crate) fn toolchain_prefix() -> PathBuf {
    try_toolchain_prefix().unwrap_or_else(|e| fail(&e))
}

/// elan's directory name of [`TOOLCHAIN`] (`leanprover/lean4:v4.35.0` is `leanprover--lean4---v4.35.0`).
fn toolchain_name() -> String {
    TOOLCHAIN.replace(':', "---").replace('/', "--")
}

/// The toolchain's base dependency set, installed for leap (`LEAP_TOOLCHAIN`, the release's bundled `toolchain/`
/// beside the binary, or `~/.cache/leap/toolchains/NAME`, NAME [`toolchain_name`]), resolved once (the installation
/// may be a link to a published set), so that what this command and the processes it starts read stays that set while
/// the installation is relinked.
pub(crate) fn toolchain_set() -> PathBuf {
    try_toolchain_set().unwrap_or_else(|e| fail(&e))
}

/// Make the toolchain set `set` the one every build and program this process starts runs on (`LEAP_TOOLCHAIN`): its
/// Lean core's and LeapMeta's images and code from its artifacts, and no stock file (`LEAP_LEAN_PATH`).
pub(crate) fn use_toolchain(set: &Path) {
    // SAFETY: the command line's process has one thread; what it starts inherits the environment.
    unsafe {
        std::env::set_var("LEAP_TOOLCHAIN", set);
        std::env::remove_var("LEAP_LEAN_PATH");
    }
}

/// The packages of the dependency modules `modules`, each with its number of them, the most first.
fn packages_by_size<'a>(modules: &[&'a crate::build::plan::Module]) -> Vec<(&'a str, usize)> {
    let mut counts: Vec<(&str, usize)> = Vec::new();
    for m in modules {
        let p = m.package.as_deref().unwrap_or("?");
        match counts.iter_mut().find(|(q, _)| *q == p) {
            Some((_, n)) => *n += 1,
            None => counts.push((p, 1)),
        }
    }
    counts.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
    counts
}

/// The dependency modules `modules` by their largest package: `mathlib and its 7 dependencies`.
fn dependencies_label(modules: &[&crate::build::plan::Module]) -> String {
    match packages_by_size(modules).as_slice() {
        [] => String::from("no dependencies"),
        [(p, _)] => p.to_string(),
        [(p, _), rest @ ..] => format!("{p} and its {} dependencies", rest.len()),
    }
}

const DEFAULT_RELEASE_URL: &str = "https://leap.mitscha-baude.at";
const UPDATE_CHECK_INTERVAL_SECS: u64 = 24 * 60 * 60;

fn leap_home() -> PathBuf {
    if let Some(h) = std::env::var_os("LEAP_HOME")
        && !h.is_empty()
    {
        return PathBuf::from(h);
    }
    PathBuf::from(std::env::var_os("HOME").unwrap_or_default()).join(".leap")
}

fn release_url() -> String {
    match std::env::var("LEAP_RELEASE_URL") {
        Ok(u) if !u.trim().is_empty() => u.trim().trim_end_matches('/').to_owned(),
        _ => DEFAULT_RELEASE_URL.to_owned(),
    }
}

fn is_valid_release_tag(tag: &str) -> bool {
    let mut chars = tag.chars();
    matches!(chars.next(), Some('v'))
        && chars.next().is_some_and(|c| c.is_ascii_digit())
        && tag
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_'))
}

/// Parse a release tag like `v0.1.1` or `v0.2.0-rc1` for ordering.
/// Stable releases sort after prereleases of the same `(major, minor, patch)`.
fn parse_semver(tag: &str) -> Option<(u64, u64, u64, bool, String)> {
    let rest = tag.strip_prefix('v')?;
    let (core, pre) = match rest.split_once('-') {
        Some((c, p)) => (c, p.to_owned()),
        None => (rest, String::new()),
    };
    let mut parts = core.split('.');
    let major: u64 = parts.next()?.parse().ok()?;
    let minor: u64 = parts.next()?.parse().ok()?;
    let patch: u64 = parts.next()?.parse().ok()?;
    if parts.next().is_some() {
        return None;
    }
    Some((major, minor, patch, pre.is_empty(), pre))
}

fn is_newer_release(candidate: &str, current: &str) -> bool {
    match (parse_semver(candidate), parse_semver(current)) {
        (Some(c), Some(cur)) => c > cur,
        _ => false,
    }
}

/// Currently installed release tag: `$LEAP_HOME/current/metadata.json`'s `tag`, else `$LEAP_HOME/current`
/// symlink target basename, else compiled `LEAP_VERSION` when it is a release tag.
fn installed_release_tag(home: &Path) -> Option<String> {
    let meta_path = home.join("current/metadata.json");
    if let Ok(text) = std::fs::read_to_string(&meta_path)
        && let Ok(val) = serde_json::from_str::<serde_json::Value>(&text)
        && let Some(tag) = val["tag"].as_str()
        && is_valid_release_tag(tag)
    {
        return Some(tag.to_owned());
    }
    if let Ok(target) = std::fs::read_link(home.join("current"))
        && let Some(name) = target.file_name().and_then(|s| s.to_str())
        && is_valid_release_tag(name)
    {
        return Some(name.to_owned());
    }
    if is_valid_release_tag(LEAP_VERSION) {
        return Some(LEAP_VERSION.to_owned());
    }
    None
}

#[derive(Debug, PartialEq, Eq)]
struct UpdateArgs {
    help: bool,
    check: bool,
    force: bool,
    prune: bool,
    tag: Option<String>,
}

fn parse_update_args(args: &[String]) -> Result<UpdateArgs, String> {
    let mut out = UpdateArgs { help: false, check: false, force: false, prune: false, tag: None };
    for arg in args {
        match arg.as_str() {
            "-h" | "--help" => out.help = true,
            "--check" => out.check = true,
            "--force" => out.force = true,
            "--prune" => out.prune = true,
            s if s.starts_with('-') => {
                return Err(format!("unknown option `{s}` for `leap update` (run `leap update --help` for usage)"));
            }
            tag => {
                if out.tag.is_some() {
                    return Err("expected at most one release TAG for `leap update`".to_owned());
                }
                if !is_valid_release_tag(tag) {
                    return Err(format!("invalid release tag `{tag}` (expected e.g. `v0.1.1`)"));
                }
                out.tag = Some(tag.to_owned());
            }
        }
    }
    Ok(out)
}

fn unix_now_secs() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs())
}

fn latest_check_path() -> PathBuf {
    crate::elab::lean_meta::cache_dir().join("latest-check.json")
}

fn write_latest_check(latest: &str) {
    let path = latest_check_path();
    let Some(parent) = path.parent() else { return };
    if std::fs::create_dir_all(parent).is_err() {
        return;
    }
    let body = serde_json::json!({ "checked_at": unix_now_secs(), "latest": latest }).to_string();
    let tmp = path.with_extension(format!("json.tmp.{}", std::process::id()));
    if std::fs::write(&tmp, body).is_ok() {
        let _ = std::fs::rename(&tmp, &path);
    }
}

fn fetch_latest_tag(url: &str) -> Result<String, String> {
    let latest_url = format!("{url}/latest");
    let out = Command::new("curl")
        .args(["-fsSL", "--max-time", "15", &latest_url])
        .stdin(Stdio::null())
        .output()
        .map_err(|e| format!("failed to run `curl`: {e}"))?;
    if !out.status.success() {
        let err = String::from_utf8_lossy(&out.stderr).trim().to_owned();
        return Err(if err.is_empty() {
            format!("failed to fetch {latest_url} ({})", out.status)
        } else {
            format!("failed to fetch {latest_url}: {err}")
        });
    }
    let tag = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    if !is_valid_release_tag(&tag) {
        return Err(format!("unexpected release tag `{tag}` from {latest_url}"));
    }
    write_latest_check(&tag);
    Ok(tag)
}

/// Remove the installed releases other than the active one: each `$LEAP_HOME/toolchains/LEAN/TAG` (and each
/// `$LEAP_HOME/releases/TAG` of the layout before the Lean version was in it) but the release `current` points to,
/// or, when `current` resolves to none of them, but `keep_tag`. A Lean version left without releases goes with its
/// last one, and so do the toolchain links in `~/.cache/leap/toolchains` that pointed into what was removed.
/// Returns `(count_removed, bytes_freed)`.
fn prune_old_releases(home: &Path, keep_tag: &str) -> Result<(usize, u64), String> {
    prune_old_releases_in(home, keep_tag, &crate::elab::lean_meta::cache_dir().join("toolchains"))
}

fn prune_old_releases_in(home: &Path, keep_tag: &str, toolchain_links: &Path) -> Result<(usize, u64), String> {
    let current = std::fs::canonicalize(home.join("current")).ok();
    let read = |dir: &Path| -> Result<Vec<PathBuf>, String> {
        if !dir.is_dir() {
            return Ok(Vec::new());
        }
        let mut out = Vec::new();
        for entry in std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
            out.push(entry.map_err(|e| format!("{}: {e}", dir.display()))?.path());
        }
        out.sort();
        Ok(out)
    };
    // The release directories: `toolchains/LEAN/TAG`, then the old layout's `releases/TAG`.
    let mut releases = Vec::new();
    let mut versions = Vec::new();
    for version in read(&home.join("toolchains"))? {
        if version.is_dir() && !version.is_symlink() {
            releases.extend(read(&version)?);
            versions.push(version);
        }
    }
    releases.extend(read(&home.join("releases"))?);
    let is_release = |path: &Path| {
        path.is_dir() && !path.is_symlink() && path.file_name().and_then(|n| n.to_str()).is_some_and(is_valid_release_tag)
    };
    let active = |path: &Path| match &current {
        Some(current) if releases.iter().any(|r| std::fs::canonicalize(r).ok().as_ref() == Some(current)) => {
            std::fs::canonicalize(path).ok().as_ref() == Some(current)
        }
        _ => path.file_name().and_then(|n| n.to_str()) == Some(keep_tag),
    };
    let doomed: Vec<PathBuf> = releases.iter().filter(|r| is_release(r) && !active(r)).cloned().collect();
    let mut removed = 0usize;
    let mut freed = 0u64;
    for path in &doomed {
        freed = freed.saturating_add(freed_by(std::slice::from_ref(path)));
        std::fs::remove_dir_all(path).map_err(|e| format!("{}: {e}", path.display()))?;
        removed += 1;
    }
    for dir in versions.iter().chain(std::iter::once(&home.join("releases"))) {
        if dir.is_dir() && read(dir)?.is_empty() {
            std::fs::remove_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        }
    }
    // Toolchain links into a removed release dangle now: they go too.
    for link in read(toolchain_links)? {
        if let Ok(target) = std::fs::read_link(&link) {
            let target = if target.is_absolute() { target } else { toolchain_links.join(target) };
            if doomed.iter().any(|d| target.starts_with(d)) && !link.exists() {
                std::fs::remove_file(&link).map_err(|e| format!("{}: {e}", link.display()))?;
            }
        }
    }
    Ok((removed, freed))
}

fn elan_leap_linked() -> bool {
    let elan = std::env::var_os("ELAN_HOME")
        .map_or_else(|| PathBuf::from(std::env::var_os("HOME").unwrap_or_default()).join(".elan"), PathBuf::from);
    elan.join("toolchains/leap").exists()
}

fn run_self_update(args: &[String], leading: &CliOptions) -> i32 {
    let mut parsed = match parse_update_args(args) {
        Ok(p) => p,
        Err(e) => fail_usage(&e),
    };
    if leading.wants_help || parsed.help {
        print_update_help();
        return 0;
    }
    let url = release_url();
    let home = leap_home();
    let current = installed_release_tag(&home);
    let target = match parsed.tag.take() {
        Some(tag) => tag,
        None => match fetch_latest_tag(&url) {
            Ok(tag) => tag,
            Err(e) => fail(&e),
        },
    };

    if parsed.check {
        match current.as_deref() {
            Some(cur) if cur == target => println!("leap is up to date ({cur})."),
            Some(cur) if is_newer_release(&target, cur) => {
                println!("leap {target} is available (currently {cur}). Run `leap update` to upgrade.");
            }
            Some(cur) => println!("Installed leap {cur} (target release: {target})."),
            None => println!("Latest leap release is {target}. Run `leap update` to install."),
        }
        return 0;
    }

    if !parsed.force && current.as_deref() == Some(target.as_str()) {
        println!("leap is already up to date ({target}).");
        if parsed.prune {
            match prune_old_releases(&home, &target) {
                Ok((0, _)) => println!("No older releases to remove in {}.", home.join("toolchains").display()),
                Ok((n, bytes)) => {
                    let noun = if n == 1 { "release" } else { "releases" };
                    println!("Pruned {n} older {noun} ({}).", format_bytes(bytes));
                }
                Err(e) => fail(&e),
            }
        }
        return 0;
    }

    // Delegate the install step to the site's idempotent `install.sh` so download, SHA256 verification,
    // layout, toolchain symlink, and `elan toolchain link leap` stay in one place.
    let tmp = TempDir::new("leap-update");
    let script = tmp.path().join("install.sh");
    let install_url = format!("{url}/install.sh");
    let dl = Command::new("curl")
        .args(["-fsSL", "--max-time", "30", "-o"])
        .arg(&script)
        .arg(&install_url)
        .stdin(Stdio::null())
        .status()
        .unwrap_or_else(|e| fail(&format!("failed to run `curl`: {e}")));
    if !dl.success() {
        fail(&format!("failed to download {install_url} ({dl})"));
    }

    let status = Command::new("sh")
        .arg(&script)
        .arg(&target)
        .env("LEAP_HOME", &home)
        .env("LEAP_RELEASE_URL", &url)
        .stdin(Stdio::null())
        .status()
        .unwrap_or_else(|e| fail(&format!("failed to run installer: {e}")));
    if !status.success() {
        fail(&format!("update to {target} failed ({status})"));
    }

    match current.as_deref() {
        Some(old) if old == target => println!("Reinstalled leap {target}."),
        Some(old) if is_newer_release(&target, old) => println!("Updated leap from {old} to {target}."),
        Some(old) => println!("Switched leap from {old} to {target}."),
        None => println!("Installed leap {target}."),
    }

    if parsed.prune {
        match prune_old_releases(&home, &target) {
            Ok((0, _)) => {}
            Ok((n, bytes)) => {
                let noun = if n == 1 { "release" } else { "releases" };
                println!("Pruned {n} older {noun} ({}).", format_bytes(bytes));
            }
            Err(e) => eprintln!("warning: could not prune older releases: {e}"),
        }
    }

    if elan_leap_linked() {
        println!("If VS Code is open, run \"Lean 4: Restart Server\" to pick up {target}.");
    }
    0
}

/// Non-intrusive, zero-latency check for a newer release: reads `~/.cache/leap/latest-check.json` and prints
/// a one-line hint on interactive stdout when a newer release is known, refreshing the cache asynchronously
/// at most once per day. Skipped in `lake` mode, non-TTY output, quiet/offline runs, dev builds, and when
/// `LEAP_NO_UPDATE_CHECK` is set.
fn maybe_hint_update(as_lake: bool, quiet: bool, offline: bool) {
    use std::io::IsTerminal;
    if as_lake
        || quiet
        || offline
        || std::env::var_os("LEAP_NO_UPDATE_CHECK").is_some()
        || !std::io::stdout().is_terminal()
    {
        return;
    }
    let home = leap_home();
    let Some(current) = installed_release_tag(&home) else { return };
    let path = latest_check_path();
    let now = unix_now_secs();
    let mut needs_refresh = true;
    if let Ok(text) = std::fs::read_to_string(&path)
        && let Ok(val) = serde_json::from_str::<serde_json::Value>(&text)
    {
        let checked_at = val["checked_at"].as_u64().unwrap_or(0);
        if now.saturating_sub(checked_at) < UPDATE_CHECK_INTERVAL_SECS {
            needs_refresh = false;
        }
        if let Some(latest) = val["latest"].as_str()
            && is_newer_release(latest, &current)
        {
            println!("note: leap {latest} is available (you have {current}); run `leap update` to upgrade");
        }
    }
    if needs_refresh {
        let Some(parent) = path.parent() else { return };
        let _ = std::fs::create_dir_all(parent);
        let url = format!("{}/latest", release_url());
        let tmp = path.with_extension(format!("json.bg.{}", std::process::id()));
        // Detached best-effort refresh: never blocks the current command.
        let _ = Command::new("sh")
            .args([
                "-c",
                "tag=$(curl -fsSL --max-time 3 \"$1\" 2>/dev/null | tr -d '\\r\\n') && case \"$tag\" in v[0-9]*) printf '{\"checked_at\":%s,\"latest\":\"%s\"}\\n' \"$(date +%s)\" \"$tag\" > \"$2\" && mv -f \"$2\" \"$3\" ;; esac",
                "sh",
            ])
            .arg(&url)
            .arg(&tmp)
            .arg(&path)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn();
    }
}

fn format_bytes(bytes: u64) -> String {
    const KB: f64 = 1024.0;
    const MB: f64 = 1024.0 * 1024.0;
    const GB: f64 = 1024.0 * 1024.0 * 1024.0;
    let b = bytes as f64;
    if bytes >= 1024 * 1024 * 1024 {
        format!("{:.1} GB", b / GB)
    } else if bytes >= 1024 * 1024 {
        format!("{:.1} MB", b / MB)
    } else if bytes >= 1024 {
        format!("{:.1} KB", b / KB)
    } else {
        format!("{bytes} B")
    }
}

/// A file: its identity (device and inode), its bytes on disk and its number of links.
type DiskFile = ((u64, u64), u64, u64);

/// The files under `path` (`path` itself when a file), without following symlinks: one row per link found.
fn files_under(path: &Path, out: &mut Vec<DiskFile>) {
    use std::os::unix::fs::MetadataExt;
    let Ok(meta) = std::fs::symlink_metadata(path) else { return };
    if meta.is_file() {
        out.push(((meta.dev(), meta.ino()), meta.blocks() * 512, meta.nlink()));
    } else if meta.is_dir() {
        for entry in std::fs::read_dir(path).into_iter().flatten().flatten() {
            files_under(&entry.path(), out);
        }
    }
}

/// Each file of `links` once, with its bytes on disk and whether `links` holds all of its links (so that removing
/// them frees the file).
fn on_disk(links: &[DiskFile]) -> rustc_hash::FxHashMap<(u64, u64), (u64, bool)> {
    let mut found: rustc_hash::FxHashMap<(u64, u64), (u64, u64, u64)> = Default::default();
    for &(id, bytes, nlink) in links {
        found.entry(id).or_insert((bytes, nlink, 0)).2 += 1;
    }
    found.into_iter().map(|(id, (bytes, nlink, seen))| (id, (bytes, seen >= nlink))).collect()
}

/// The bytes on disk that removing everything under `paths` frees: those of the files all of whose links are there.
fn freed_by(paths: &[PathBuf]) -> u64 {
    let mut links = Vec::new();
    for p in paths { files_under(p, &mut links); }
    on_disk(&links).values().filter(|(_, all)| *all).map(|(bytes, _)| bytes).sum()
}

/// `leap cache status`: the cache's bytes on disk, each file counted once however many hard links it has, and for each
/// entry the bytes removing it alone frees; files linked from several entries, or from outside the cache, are summed
/// on a line of their own.
fn cache_status(root: &Path) -> i32 {
    use std::io::Write;
    let mut out = std::io::stdout().lock();
    if !root.is_dir() {
        let _ = writeln!(out, "{} (empty)", root.display());
        return 0;
    }
    let mut entries: Vec<(String, u64)> = Vec::new();
    let mut all = Vec::new();
    let mut toolchains = false;
    if let Ok(rd) = std::fs::read_dir(root) {
        for entry in rd.flatten() {
            let name = entry.file_name().to_string_lossy().into_owned();
            if name == "toolchains" {
                toolchains = true;
                continue;
            }
            let mut links = Vec::new();
            files_under(&entry.path(), &mut links);
            entries.push((name, on_disk(&links).values().filter(|(_, own)| *own).map(|(bytes, _)| bytes).sum()));
            all.extend(links);
        }
    }
    let total: u64 = on_disk(&all).values().map(|(bytes, _)| bytes).sum();
    let shared = total - entries.iter().map(|(_, bytes)| bytes).sum::<u64>();
    entries.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
    if writeln!(out, "{} ({} on disk)", root.display(), format_bytes(total)).is_err() {
        return 0;
    }
    for (name, bytes) in entries {
        if writeln!(out, "  {:>9}  {name}", format_bytes(bytes)).is_err() {
            return 0;
        }
    }
    if shared > 0 {
        let _ = writeln!(out, "  {:>9}  hard-linked from several entries or from projects", format_bytes(shared));
    }
    if toolchains {
        let _ = writeln!(out, "  (toolchains preserved by `leap cache clean`)");
    }
    0
}

/// Remove all regenerable cache entries inside `root`, preserving `toolchains/`. Returns bytes freed.
fn clean_cache_dir(root: &Path) -> Result<u64, String> {
    if !root.is_dir() {
        return Ok(0);
    }
    let mut removed = Vec::new();
    let rd = std::fs::read_dir(root).map_err(|e| format!("{}: {e}", root.display()))?;
    for entry in rd {
        let entry = entry.map_err(|e| format!("{}: {e}", root.display()))?;
        if entry.file_name() != "toolchains" {
            removed.push(entry.path());
        }
    }
    let freed = freed_by(&removed);
    for path in removed {
        let meta = std::fs::symlink_metadata(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        if meta.file_type().is_dir() {
            std::fs::remove_dir_all(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        } else {
            std::fs::remove_file(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        }
    }
    Ok(freed)
}

fn cache_clean(root: &Path) -> i32 {
    match clean_cache_dir(root) {
        Ok(0) => {
            println!("{} is already clean.", root.display());
            0
        }
        Ok(freed) => {
            println!("Cleared {} from {} (kept toolchains).", format_bytes(freed), root.display());
            0
        }
        Err(e) => fail(&e),
    }
}

/// The Lake workspace in the directory `workspace`, which must have a lakefile and a supported toolchain.
fn workspace_at(workspace: &Path) -> Workspace {
    let workspace = std::path::absolute(workspace).expect("the workspace's directory");
    validate_workspace_dir(&workspace);
    if !has_lakefile(&workspace) {
        fail(&format!("no `lakefile.lean` or `lakefile.toml` in {}", workspace.display()));
    }
    check_lean_toolchain(&workspace);
    Workspace::new(workspace)
}

/// A package's test or lint driver as LakeOptions' `driver` resolves it: `kind` is `script`, `exe` or `lib` (the
/// driver `name` of `package`, built as the target spec `target`, with its configured arguments `args`), `error` for a
/// driver Lake cannot resolve, or `none` when none is configured, `message` Lake's error for both; `builtin_lint` is
/// whether the package enables builtin linting.
#[derive(serde::Deserialize)]
#[serde(rename_all = "camelCase")]
struct Driver {
    kind: String,
    #[serde(default)]
    package: String,
    #[serde(default)]
    name: String,
    #[serde(default)]
    target: String,
    #[serde(default)]
    args: Vec<String>,
    #[serde(default)]
    message: String,
    builtin_lint: bool,
}

/// `lake exe NAME REST…`: build the executable target NAME and run it with the arguments `rest`, in the workspace's
/// augmented environment.
fn run_exe(ws: &Workspace, name: &str, rest: &[String], cfg: BuildCfg) -> i32 {
    let (plan, exe) = if let Some(mut cached) = ws.try_cached_plan(&[], cfg)
        && let Some(exe) = find_cached_exe_target(&cached, name).cloned()
    {
        restrict_plan_to_module(&mut cached, &exe.root);
        let plan_path = ws.state.join("plan.json");
        let json = serde_json::to_string(&cached).expect("serialize exe workspace plan");
        std::fs::write(&plan_path, json).unwrap_or_else(|e| fail(&format!("{}: {e}", plan_path.display())));
        (cached, exe)
    } else {
        let plan = ws.plan(&[name.to_string()], cfg);
        let Some(exe) = plan.targets[0].exe.clone() else { fail(&format!("`{name}` is not an executable")) };
        (plan, exe)
    };
    if ws.build(&plan, std::slice::from_ref(&exe.root), cfg, true) { return 1; }
    ws.launcher(&exe);
    // As `lake exe` runs it: in the workspace's augmented environment.
    for (name, value) in &plan.env {
        // SAFETY: the command line's process has one thread; what it starts inherits the environment.
        unsafe {
            match value {
                Some(value) => std::env::set_var(name, value),
                None => std::env::remove_var(name),
            }
        }
    }
    crate::launch::run_program(&ws.exe_path(&exe), rest)
}

fn fail(message: &str) -> ! {
    clear_any_transient();
    eprintln!("error: {message}");
    exit_clean(1)
}

fn fail_usage(message: &str) -> ! {
    clear_any_transient();
    eprintln!("error: {message}");
    exit_clean(2)
}

fn format_resolver_output(output: &[u8]) -> String {
    let text = String::from_utf8_lossy(output);
    let mut lines = Vec::new();
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("uncaught exception: ") {
            lines.push(format!("error: {rest}"));
        } else {
            lines.push(line.to_owned());
        }
    }
    let mut out = lines.join("\n");
    if !out.is_empty() && text.ends_with('\n') {
        out.push('\n');
    }
    out
}

fn resolve_lean_file(file: &str, workspace: &Path, workspace_explicit: bool) -> PathBuf {
    let p = Path::new(file);
    if p.is_absolute() {
        return p.to_path_buf();
    }
    if workspace_explicit {
        let in_ws = workspace.join(p);
        if in_ws.is_file() {
            return in_ws;
        }
    }
    let in_cwd = std::env::current_dir().expect("the current directory").join(p);
    if in_cwd.is_file() {
        return in_cwd;
    }
    workspace.join(p)
}

fn is_valid_simple_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else { return false };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
}

fn cli_standalone_module_name(file: &Path, existing: &[crate::build::plan::Module]) -> String {
    let taken = |name: &str| existing.iter().any(|m| m.name == name);
    if let Some(stem) = file.file_stem().and_then(|s| s.to_str())
        && is_valid_simple_ident(stem)
        && !taken(stem)
    {
        return stem.to_owned();
    }
    let mut candidate = String::from("Leap.Standalone");
    let mut i = 1usize;
    while taken(&candidate) {
        candidate = format!("Leap.Standalone{i}");
        i += 1;
    }
    candidate
}

fn byte_pos_to_line_col(source: &str, pos: usize) -> (usize, usize) {
    let prefix = &source[..pos.min(source.len())];
    let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
    let col = prefix.rsplit('\n').next().map_or(0, |s| s.chars().count());
    (line, col)
}

fn build_standalone_file(
    base: &Path,
    file_abs: &Path,
    display_root: &Path,
    is_module: bool,
    imports: &[crate::build::plan::Import],
    cfg: BuildCfg,
) -> i32 {
    let temp = TempDir::new("leap-lean");
    let module_name = cli_standalone_module_name(file_abs, &[]);
    let plan = Plan {
        root: None,
        targets: Vec::new(),
        modules: vec![crate::build::plan::Module {
            name: module_name.clone(),
            file: file_abs.to_path_buf(),
            package: None,
            module: is_module,
            imports: imports.to_vec(),
            settings: serde_json::value::RawValue::from_string("[]".to_owned()).expect("empty settings"),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
        }],
        env: Vec::new(),
        natives: Vec::new(),
        custom_targets: Vec::new(),
        leap_only: cfg.no_olean,
        olean_only: cfg.olean_only,
    };
    let plan_path = temp.path().join("plan.json");
    let json = serde_json::to_string(&plan).expect("serialize standalone plan");
    std::fs::write(&plan_path, json).unwrap_or_else(|e| fail(&format!("{}: {e}", plan_path.display())));
    let out = temp.path().join("build");
    let mut build = Command::new(std::env::current_exe().expect("this executable"));
    own_build(&mut build);
    build
        .arg("build")
        .arg("--plan")
        .arg(&plan_path)
        .arg(base)
        .arg(&out)
        .arg(&module_name)
        .env("LEAP_BUILD_LANES", cfg.jobs.unwrap_or(1).to_string());
    let failed = run_build_streaming(
        build.current_dir(display_root).stdin(Stdio::null()),
        &out,
        &temp.path().join("build.log"),
        display_root,
        &plan,
        1,
        cfg,
        false,
    );
    if failed.is_empty() { 0 } else { 1 }
}

/// Write `.lake/leap/dependencies.txt` only when the kept external-dependency list changes: whether it wrote it.
/// Leaves a missing file absent when `dependencies` is empty so `LakeOptions`' `keep.pathExists`
/// observation stays valid in the plan cache on fresh workspaces with no external dependencies.
fn write_kept_dependencies(path: &Path, dependencies: &[&crate::build::plan::Module]) -> bool {
    let names: std::collections::BTreeSet<&str> = dependencies.iter().map(|m| m.name.as_str()).collect();
    let lines: String = names.iter().map(|n| format!("{n}\n")).collect();
    if lines.is_empty() && !path.exists() {
        return false;
    }
    if std::fs::read_to_string(path).is_ok_and(|text| text == lines) {
        return false;
    }
    let staging = path.with_extension(format!("tmp{}", std::process::id()));
    std::fs::write(&staging, lines).unwrap_or_else(|e| fail(&format!("{}: {e}", staging.display())));
    std::fs::rename(&staging, path).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
    true
}

/// Match an executable target named `name` (handling Lean guillemet-escaped target names like `«cli-test»`).
fn find_cached_exe_target<'a>(plan: &'a Plan, name: &str) -> Option<&'a crate::build::plan::Exe> {
    plan.targets.iter().find_map(|t| {
        let exe = t.exe.as_ref()?;
        let unescaped = t.target.trim_start_matches('«').trim_end_matches('»');
        (t.target == name || unescaped == name).then_some(exe)
    })
}

/// Restrict `plan.modules` to all external dependency modules (preserving the workspace's shared
/// dependency set) plus the transitive import closure of `target_name`.
fn restrict_plan_to_module(plan: &mut Plan, target_name: &str) {
    let by_name: rustc_hash::FxHashMap<&str, usize> = plan
        .modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.name.as_str(), i))
        .collect();
    let Some(&root_idx) = by_name.get(target_name) else { return };
    let mut keep: Vec<bool> = plan.modules.iter().map(|m| m.package != plan.root).collect();
    let mut stack = vec![root_idx];
    while let Some(i) = stack.pop() {
        if keep[i] {
            continue;
        }
        keep[i] = true;
        for imp in &plan.modules[i].imports {
            if let Some(&j) = by_name.get(imp.module.as_str())
                && !keep[j]
            {
                stack.push(j);
            }
        }
    }
    let mut keep_iter = keep.into_iter();
    plan.modules.retain(|_| keep_iter.next().unwrap_or(false));
}

fn run_leap_lean(workspace: &Path, workspace_explicit: bool, file: &str, cfg: BuildCfg) -> i32 {
    let resolved = resolve_lean_file(file, workspace, workspace_explicit);
    if !resolved.is_file() {
        fail(&format!("{file}: No such file or directory"));
    }
    let file_abs = std::fs::canonicalize(&resolved).unwrap_or_else(|e| fail(&format!("{file}: {e}")));
    let ws_abs = std::fs::canonicalize(workspace).unwrap_or_else(|e| fail(&format!("{}: {e}", workspace.display())));

    if has_lakefile(workspace) {
        check_lean_toolchain(workspace);
        let ws = Workspace::new(workspace.to_path_buf());
        let mut announced_resolving = false;
        if file_abs.starts_with(&ws_abs) {
            if let Some(mut plan) = ws.try_cached_plan(&[], cfg)
                && let Some(m) = plan.modules.iter().find(|m| {
                    std::fs::canonicalize(&m.file).unwrap_or_else(|_| m.file.clone()) == file_abs
                })
            {
                let target_name = m.name.clone();
                restrict_plan_to_module(&mut plan, &target_name);
                let plan_path = ws.state.join("plan.json");
                let json = serde_json::to_string(&plan).expect("serialize targeted workspace plan");
                std::fs::write(&plan_path, json).unwrap_or_else(|e| fail(&format!("{}: {e}", plan_path.display())));
                log_progress(cfg, "Using cached workspace plan.");
                return if ws.build(&plan, std::slice::from_ref(&target_name), cfg, true) { 1 } else { 0 };
            }
            let file_spec = file_abs.display().to_string();
            match ws.try_plan_inner(std::slice::from_ref(&file_spec), cfg, &mut announced_resolving) {
                Ok(plan) => {
                    let modules = plan_modules(&plan);
                    return if ws.build(&plan, &modules, cfg, true) { 1 } else { 0 };
                }
                Err(PlanError::UnknownTarget) => {
                    // Standalone scratch file (or file outside declared library roots): build against workspace imports below.
                }
                Err(PlanError::Failed(output)) => {
                    let formatted = format_resolver_output(&output);
                    let _ = std::io::Write::write_all(&mut std::io::stderr(), formatted.as_bytes());
                    return 1;
                }
            }
        }
        let source = std::fs::read_to_string(&file_abs).unwrap_or_else(|e| fail(&format!("{file}: {e}")));
        let (is_module, imports) = match crate::build::plan::parse_imports(&source) {
            Ok(parsed) => parsed,
            Err((pos, msg)) => {
                let (line, col) = byte_pos_to_line_col(&source, pos);
                let shown = file_abs.strip_prefix(&ws_abs).unwrap_or(&file_abs);
                eprintln!("error: {}:{line}:{col}: {msg}", shown.display());
                return 1;
            }
        };
        let ws_imports: Vec<String> = {
            let base_set = load_set(&ws.base);
            let base_names: rustc_hash::FxHashSet<&str> = base_set.names().collect();
            imports.iter().map(|i| i.module.clone()).filter(|m| !base_names.contains(m.as_str())).collect()
        };
        if ws_imports.is_empty() {
            return build_standalone_file(&ws.base, &file_abs, &ws.dir, is_module, &imports, cfg);
        }
        let mut plan = ws.plan_with_state(&ws_imports, cfg, &mut announced_resolving);
        let synth_name = cli_standalone_module_name(&file_abs, &plan.modules);
        plan.modules.push(crate::build::plan::Module {
            name: synth_name.clone(),
            file: file_abs,
            package: plan.root.clone(),
            module: is_module,
            imports,
            settings: serde_json::value::RawValue::from_string("[]".to_owned()).expect("empty settings"),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
        });
        let plan_path = ws.state.join("plan.json");
        let json = serde_json::to_string(&plan).expect("serialize standalone workspace plan");
        std::fs::write(&plan_path, json).unwrap_or_else(|e| fail(&format!("{}: {e}", plan_path.display())));
        return if ws.build(&plan, &[synth_name], cfg, false) { 1 } else { 0 };
    }

    // Outside a Lake workspace: check standalone file directly over the base toolchain set.
    let source = std::fs::read_to_string(&file_abs).unwrap_or_else(|e| fail(&format!("{file}: {e}")));
    let (is_module, imports) = match crate::build::plan::parse_imports(&source) {
        Ok(parsed) => parsed,
        Err((pos, msg)) => {
            let (line, col) = byte_pos_to_line_col(&source, pos);
            let shown = file_abs.strip_prefix(&ws_abs).unwrap_or(&file_abs);
            eprintln!("error: {}:{line}:{col}: {msg}", shown.display());
            return 1;
        }
    };
    let base = toolchain_set();
    use_toolchain(&base);
    let base_set = load_set(&base);
    let base_names: rustc_hash::FxHashSet<&str> = base_set.names().collect();
    if let Some(missing) = imports.iter().find(|i| !base_names.contains(i.module.as_str())) {
        fail(&format!(
            "cannot find imported module `{}` (no lakefile in {})",
            missing.module,
            workspace.display()
        ));
    }
    build_standalone_file(&base, &file_abs, &ws_abs, is_module, &imports, cfg)
}

enum PlanError {
    UnknownTarget,
    Failed(Vec<u8>),
}

/// The module whose source file is `file`, relative to the workspace.
fn module_of(file: &Path) -> String {
    let parts: Vec<String> = file.with_extension("").components().filter_map(|c| match c {
        std::path::Component::Normal(p) => Some(p.to_string_lossy().into_owned()),
        _ => None,
    }).collect();
    parts.join(".")
}

/// The targets' modules, each once, in the plan's order of targets.
fn plan_modules(plan: &Plan) -> Vec<String> {
    let mut seen = rustc_hash::FxHashSet::default();
    plan.targets.iter().flat_map(|t| &t.modules).filter(|m| seen.insert(m.as_str())).cloned().collect()
}

struct Workspace {
    dir: PathBuf,
    /// The toolchain's installation (elan's directory of it).
    prefix: PathBuf,
    /// The toolchain's base dependency set.
    base: PathBuf,
    /// leap's own files in the workspace.
    state: PathBuf,
    /// Whether the last plan ([`Workspace::plan`]) came from the plan cache: what its resolver run observed, the
    /// dependency packages' checkouts among it, is unchanged.
    cached_plan: std::cell::Cell<bool>,
    /// The plan cache's entry of the last plan, when it has one.
    plan_entry: std::cell::RefCell<Option<PathBuf>>,
}

impl Workspace {
    fn new(dir: PathBuf) -> Workspace {
        let prefix = toolchain_prefix();
        let base = toolchain_set();
        use_toolchain(&base);
        let state = dir.join(".lake/leap");
        std::fs::create_dir_all(&state).unwrap_or_else(|e| fail(&format!("{}: {e}", state.display())));
        Workspace { dir, prefix, base, state, cached_plan: std::cell::Cell::new(false), plan_entry: Default::default() }
    }

    /// Look up an already-cached plan for `targets` without invoking the resolver or logging progress.
    fn try_cached_plan(&self, targets: &[String], cfg: BuildCfg) -> Option<Plan> {
        if cfg.reconfigure || !program_set_cached(&self.base, "resolver", LAKE_OPTIONS) {
            return None;
        }
        let path = self.state.join("plan.json");
        let leap = std::env::current_exe().expect("this executable");
        let resolver = resolver(&self.base, &[]);
        // SAFETY: the command line's process has one thread; what it starts inherits the environment.
        unsafe { std::env::set_var("LEAN_GITHASH", resolver_githash(&resolver)); }
        let entry = self.state.join("plans").join(plan_cache::key(&resolver, &leap, &self.dir, &self.prefix, targets));
        let cached = plan_cache::lookup(&entry, &path, &resolver_given(&resolver));
        self.cached_plan.set(cached.is_some());
        cached
    }

    /// Resolve `targets` into a build plan, distinguishing `unknown target` from other resolver failures.
    /// `announced_resolving` ensures `"Resolving workspace..."` is logged at most once across fallback attempts.
    fn try_plan_inner(&self, targets: &[String], cfg: BuildCfg, announced_resolving: &mut bool) -> Result<Plan, PlanError> {
        let path = self.state.join("plan.json");
        let _ = std::fs::remove_file(&path);
        // Lake's resolver is a program of leap's own, run as leap-elab (`IO.appPath`).
        let leap = std::env::current_exe().expect("this executable");
        let resolver = self.prepared_resolver(cfg);
        // The resolver's githash ([`resolver_githash`]) is this process's: the plan cache observes it as the run does.
        // SAFETY: the command line's process has one thread; what it starts inherits the environment.
        unsafe { std::env::set_var("LEAN_GITHASH", resolver_githash(&resolver)); }
        let entry = self.state.join("plans").join(plan_cache::key(&resolver, &leap, &self.dir, &self.prefix, targets));
        let cached = if cfg.reconfigure { None } else { plan_cache::lookup(&entry, &path, &resolver_given(&resolver)) };
        self.cached_plan.set(cached.is_some());
        *self.plan_entry.borrow_mut() = cached.is_some().then(|| entry.clone());
        if let Some(plan) = cached {
            if !*announced_resolving {
                log_progress(cfg, "Using cached workspace plan.");
            }
            return Ok(plan);
        }
        if !*announced_resolving {
            log_progress(cfg, "Resolving workspace...");
            *announced_resolving = true;
        }
        let mut args = vec![String::from("plan"), path.display().to_string(), self.prefix.display().to_string(),
            self.kept().display().to_string()];
        args.extend(targets.iter().cloned());
        // A run that changed the workspace (Lake cloned or updated a dependency) is not cached: the run after it, which
        // finds the workspace as it left it, is, so that the next build takes the plan from the cache.
        let githash = resolver_githash(&resolver);
        self.seed_lake_configs(&githash);
        for again in [false, true] {
            let (code, observed, output) = run_main(&resolver, "LakeOptions", &args, &leap, &self.dir, &[]);
            if code == 0 { self.store_lake_configs(&githash); }
            if code != 0 {
                let text = String::from_utf8_lossy(&output);
                if text.contains("unknown target `") {
                    return Err(PlanError::UnknownTarget);
                }
                return Err(PlanError::Failed(output));
            }
            if !output.is_empty() && cfg.show_info() && !again {
                clear_any_transient();
                match cfg.stream {
                    LogStream::Build => std::io::Write::write_all(&mut std::io::stdout(), &output).expect("print the resolver's output"),
                    LogStream::Other => std::io::Write::write_all(&mut std::io::stderr(), &output).expect("print the resolver's output"),
                }
            }
            let plan = Plan::load(&path);
            let Some(observed) = observed else { return Ok(plan) };
            std::fs::create_dir_all(entry.parent().expect("the plans' directory")).expect("create the plans' directory");
            if plan_cache::store(&entry, &path, &plan, &observed, &resolver_given(&resolver)) {
                *self.plan_entry.borrow_mut() = Some(entry);
                return Ok(plan);
            }
            if again { return Ok(plan); }
        }
        unreachable!("the second run returns")
    }

    /// The build plan of `targets` (`LakeOptions`' `plan`, run in the workspace's directory from the [`resolver`]),
    /// written to `.lake/leap/plan.json`: the cached plan of the same inputs while what its run observed holds
    /// (`build::plan_cache`), `.lake/leap/plans`.
    fn plan(&self, targets: &[String], cfg: BuildCfg) -> Plan {
        let mut announced = false;
        self.plan_with_state(targets, cfg, &mut announced)
    }

    fn plan_with_state(&self, targets: &[String], cfg: BuildCfg, announced_resolving: &mut bool) -> Plan {
        match self.try_plan_inner(targets, cfg, announced_resolving) {
            Ok(plan) => plan,
            Err(PlanError::UnknownTarget) => {
                let target_list = targets.join(", ");
                fail(&format!("unknown target `{target_list}` in {}", self.dir.display()));
            }
            Err(PlanError::Failed(output)) => {
                let formatted = format_resolver_output(&output);
                if !formatted.is_empty() {
                    let _ = std::io::Write::write_all(&mut std::io::stderr(), formatted.as_bytes());
                }
                exit_clean(1);
            }
        }
    }

    /// The builds of `modules`, each made afresh, in order: while the user's cache lacks a module of the workspace's
    /// other packages, first the build of those in `.lake/leap/dependencies`, so that the workspace's own modules build
    /// over the set of them ([`Workspace::dependency_set`]) from the start, as every later build finds them; then the
    /// build of `modules` in `.lake/leap/build`, over that set, or over the base set while a dependency fails. When
    /// `update_set` is true, updates the workspace's set with what this and earlier builds built.
    /// Streams Lake-style progress as modules finish and returns whether any module failed.
    fn build(&self, plan: &Plan, modules: &[String], cfg: BuildCfg, update_set: bool) -> bool {
        self.build_with_exes(plan, modules, cfg, update_set, false)
    }

    fn build_with_exes(&self, plan: &Plan, modules: &[String], cfg: BuildCfg, update_set: bool, link_exes: bool) -> bool {
        if !cfg.olean_only {
            self.natives(plan, cfg);
            self.custom_targets(plan, cfg);
        }
        if modules.is_empty() {
            return finish_report(&[], cfg);
        }
        let dependencies: Vec<&crate::build::plan::Module> = plan.modules.iter().filter(|m| m.package != plan.root).collect();
        let first = self.state.join("dependencies");
        let mut failed: Vec<String> = Vec::new();
        let mut base = self.dependency_set(plan, cfg.no_olean);
        if !cfg.no_cache && !cfg.olean_only {
            if dependencies.is_empty() {
                // A workspace that imports none of its dependency packages yet has them ready for when it does.
                self.fetch_dependencies(plan, cfg);
            } else if base.is_none() {
                let what = dependencies_label(&dependencies);
                match self.fetch_dependencies(plan, cfg) {
                    crate::build::dependency_cache::Got::Missing => log_line(cfg, &format!("{what} not in the leap cache")),
                    _ => base = self.dependency_set(plan, cfg.no_olean),
                }
            }
        }
        if base.is_none() && !dependencies.is_empty() {
            let pkgs = format_dep_packages(&dependencies);
            let n = dependencies.len();
            let noun = if n == 1 { "module" } else { "modules" };
            log_progress(
                cfg,
                &format!("Building dependency set ({n} {noun}{pkgs}; one-time build, cached across projects)..."),
            );
            let names: Vec<String> = dependencies.iter().map(|m| m.name.clone()).collect();
            let dep_failed = self.run(plan, &self.base, &first, &names, &dependencies, cfg, true);
            failed.extend(dep_failed);
            base = self.dependency_set(plan, cfg.no_olean);
        } else {
            if !dependencies.is_empty() {
                let n = dependencies.len();
                let noun = if n == 1 { "module" } else { "modules" };
                log_progress(cfg, &format!("Dependencies cached ({n} {noun})."));
            }
            if first.exists() {
                std::fs::remove_dir_all(&first).expect("remove the earlier build");
            }
            let _ = std::fs::remove_file(first.with_extension("log"));
        }
        if base.is_some() || dependencies.is_empty() { self.keep(&dependencies); }
        let base = base.unwrap_or_else(|| self.base.clone());
        let out = self.state.join("build");
        let all_wanted: Vec<&crate::build::plan::Module> = plan.modules.iter().collect();
        let own_failed = self.run(plan, &base, &out, modules, &all_wanted, cfg, false);
        for m in own_failed {
            if !failed.contains(&m) {
                failed.push(m);
            }
        }
        if update_set {
            let base_set = load_set(&base);
            let made = self.with_earlier(&base_set, &out, built_modules(&out));
            crate::build::deps::DependencySet::update(&self.set(), &base_set, &out.join("artifacts"), &made, &base.join("head.jsonl"));
        }
        // The modules converted from stock's `.olean` files, in this build's parts.
        let from_oleans: usize = [&first, &out].iter().filter_map(|part| std::fs::read_to_string(part.join("status.jsonl")).ok())
            .map(|text| text.lines().filter(|l| l.contains("\"olean\":true")).count()).sum();
        if from_oleans > 0 {
            let noun = if from_oleans == 1 { "module" } else { "modules" };
            log_line(cfg, &format!("{from_oleans} {noun} from stock .olean files (`--no-olean` builds them with leap)"));
        }
        // The stock `.olean` files the build did not take, by reason, from the parts' logs.
        let refused = olean_refusals(&[first.with_extension("log"), out.with_extension("log")]);
        if !refused.is_empty() {
            let n: usize = refused.iter().map(|(_, modules)| modules.len()).sum();
            let noun = if n == 1 { "file" } else { "files" };
            log_line(cfg, &format!("{n} stock .olean {noun} not used, their modules built from source (all reasons in .lake/leap/*.log):"));
            for (reason, modules) in refused.iter().take(5) {
                let more = if modules.len() > 1 { format!(", {} more", modules.len() - 1) } else { String::new() };
                log_line(cfg, &format!("  {}× {reason} ({}{more})", modules.len(), modules[0]));
            }
            if let Some(rest) = refused.get(5..).filter(|rest| !rest.is_empty()) {
                let files: usize = rest.iter().map(|(_, modules)| modules.len()).sum();
                let (reasons, noun) = (rest.len(), if files == 1 { "file" } else { "files" });
                log_line(cfg, &format!("  … and {reasons} more reason{} ({files} {noun})", if reasons == 1 { "" } else { "s" }));
            }
        }
        if failed.is_empty() && link_exes {
            for target in &plan.targets {
                if let Some(exe) = &target.exe {
                    self.launcher(exe);
                    if cfg.show_info() {
                        let name = target.target.trim_start_matches('«').trim_end_matches('»');
                        let line = format_status_header(&format!("✔ Built {name}"), cfg.use_ansi, false, false, None);
                        log_line(cfg, &line);
                    }
                }
            }
        }
        finish_report(&failed, cfg)
    }

    /// The build of `modules` over the set `base` in `out`, made afresh (a build's directory holds that build's outputs
    /// alone: what carries over between builds is the user's cache), its log beside it (`OUT.log`): when the user's
    /// cache has each of `wanted` that the set lacks, in the plan's order, the build is theirs (`cached_build`), with no
    /// build process; otherwise the build takes the requested `modules` still missing from the set and streams progress
    /// live as modules finish. Returns the list of failed module names.
    #[allow(clippy::too_many_arguments)]
    fn run(
        &self,
        plan: &Plan,
        base: &Path,
        out: &Path,
        modules: &[String],
        wanted: &[&crate::build::plan::Module],
        cfg: BuildCfg,
        is_deps: bool,
    ) -> Vec<String> {
        // The earlier build's outputs and log go: what the parts' logs hold is this build's.
        if out.exists() { std::fs::remove_dir_all(out).expect("remove the earlier build"); }
        let _ = std::fs::remove_file(out.with_extension("log"));
        let base_set = load_set(base);
        let present: rustc_hash::FxHashSet<&str> = base_set.names().collect();
        let unbuilt: Vec<_> = wanted.iter().copied().filter(|m| !present.contains(m.name.as_str())).collect();
        let cache = crate::build::user_cache::UserCache::open();
        let hits = cached_prefix(&cache, &base_set, &unbuilt, &plan.settings(), cfg.no_olean);
        if hits.len() == unbuilt.len() {
            let hits: Vec<(String, crate::build::user_cache::Entry)> = hits.into_iter().map(|(m, _, entry)| (m, entry)).collect();
            cached_build(&cache, out, &hits);
            if !is_deps && !unbuilt.is_empty() {
                let n = unbuilt.len();
                let noun = if n == 1 { "module" } else { "modules" };
                log_progress(cfg, &format!("Workspace modules up to date ({n} {noun} cached)."));
            }
            report_build_rows(&self.dir, plan, out, cfg, is_deps)
        } else {
            let cached: rustc_hash::FxHashSet<&str> = hits.iter().map(|(m, _, _)| m.as_str()).collect();
            let oleans = self.plan_oleans(&unbuilt, &cached, cfg);
            if cfg.olean_only && oleans == 0 && !has_any_cached_artifact(&cache, &base_set, &unbuilt, &plan.settings()) {
                std::fs::create_dir_all(out).expect("create the build directory");
                std::fs::write(out.join("status.jsonl"), "").expect("write empty status");
                return unbuilt.iter().map(|m| m.name.clone()).collect();
            }
            if !is_deps && !cfg.olean_only {
                let n = unbuilt.len();
                let noun = if n == 1 { "module" } else { "modules" };
                log_progress(cfg, &format!("Building workspace ({n} {noun})..."));
            }
            let mut build = Command::new(std::env::current_exe().expect("this executable"));
            own_build(&mut build);
            let targets: Vec<&str> = modules.iter().filter(|m| !present.contains(m.as_str())).map(String::as_str).collect();
            build.arg("build").arg("--plan").arg(self.state.join("plan.json")).arg(base).arg(out);
            if targets.len() > 16 {
                let targets_file = out.with_extension("targets");
                std::fs::write(&targets_file, format!("{}\n", targets.join("\n")))
                    .unwrap_or_else(|e| fail(&format!("{}: {e}", targets_file.display())));
                build.arg("--targets-file").arg(&targets_file);
            } else {
                build.args(&targets);
            }
            if let Some(j) = cfg.jobs {
                build.env("LEAP_BUILD_LANES", j.to_string());
            }
            // While the build runs, this process holds none of the sets it read to plan it.
            let unbuilt = unbuilt.len();
            drop(targets);
            drop(cached);
            drop(hits);
            drop(present);
            drop(base_set);
            drop(cache);
            release_loaded_sets();
            crate::elab::return_freed_memory();
            let failed = run_build_streaming(
                build.current_dir(&self.dir).stdin(Stdio::null()),
                out,
                &out.with_extension("log"),
                &self.dir,
                plan,
                unbuilt,
                cfg,
                is_deps,
            );
            // The modules the build took from the user's cache, which it lists only when verbose.
            let cached = std::fs::read_to_string(out.join("status.jsonl")).map_or(0, |text| text.lines().filter(|l| l.contains("\"cached\":true")).count());
            if cached > 0 && !cfg.is_verbose() {
                let built = unbuilt.saturating_sub(cached);
                log_line(cfg, &format!("{cached} {} cached, {built} built", if cached == 1 { "module" } else { "modules" }));
            }
            failed
        }
    }

    /// The plan's rows of `modules`, which the build process makes, in `.lake/leap/plan.json`, with each one's `.olean` of
    /// stock's build that Lake's build takes as up to date ([`Workspace::stock_oleans`]), which the build converts rather
    /// than build the module; with `--no-olean`, none, and the plan marked `leapOnly`, so that the build takes no stand-in
    /// of the user's cache either.
    fn plan_oleans(&self, modules: &[&crate::build::plan::Module], cached: &rustc_hash::FxHashSet<&str>, cfg: BuildCfg) -> usize {
        let path = self.state.join("plan.json");
        let mut plan: serde_json::Value = serde_json::from_slice(&std::fs::read(&path).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display()))))
            .unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
        plan["leapOnly"] = serde_json::json!(cfg.no_olean);
        plan["oleanOnly"] = serde_json::json!(cfg.olean_only);
        let oleans = if cfg.no_olean {
            Default::default()
        } else {
            self.stock_oleans(modules, cached)
        };
        if !oleans.is_empty() {
            // Each conversion is checked by leap's kernel and kept in the user's cache: the first build over existing
            // `.olean` files takes a while once.
            let n = oleans.len();
            let noun = if n == 1 { "module" } else { "modules" };
            log_progress(cfg, &format!("Converting {n} {noun} from stock .olean files (each checked by leap's kernel; one-time, cached across projects)..."));
        }
        for row in plan["modules"].as_array_mut().expect("the plan's modules") {
            if let Some(olean) = row["name"].as_str().and_then(|m| oleans.get(m)) {
                row["olean"] = serde_json::json!(olean);
            } else if let Some(obj) = row.as_object_mut() {
                obj.remove("olean");
            }
        }
        std::fs::write(&path, plan.to_string()).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
        oleans.len()
    }

    fn has_lake_build(&self) -> bool {
        self.dir.join(".lake/build").is_dir()
            || std::fs::read_dir(self.dir.join(".lake/packages"))
                .into_iter()
                .flatten()
                .flatten()
                .any(|p| p.path().join(".lake/build").is_dir())
    }

    /// The `.olean` files of stock's build of `modules` that Lake's build takes as they are: its no-build check of their
    /// artifacts (`LakeOptions`' `stock`) under stock Lean's githash ([`STOCK_GITHASH`]), by module, of those the user's
    /// cache lacks (`cached`) whose sources Lake's build saw as they are ([`lake_fresh`]). The check reads the traces of
    /// the modules' whole import closure, so a build with none such skips it: a workspace's own modules over a Mathlib
    /// from leap's cache, or an edit over modules the cache has.
    fn stock_oleans(&self, modules: &[&crate::build::plan::Module], cached: &rustc_hash::FxHashSet<&str>) -> rustc_hash::FxHashMap<String, PathBuf> {
        if !self.has_lake_build() { return Default::default(); }
        let fresh = lake_fresh(modules);
        let modules: Vec<&crate::build::plan::Module> = modules.iter().copied()
            .filter(|m| fresh.contains(m.name.as_str()) && !cached.contains(m.name.as_str())).collect();
        if modules.is_empty() { return Default::default(); }
        let list = self.state.join("stock-modules.txt");
        let out = self.state.join("stock-oleans.json");
        let names: String = modules.iter().map(|m| format!("{}\n", m.name)).collect();
        std::fs::write(&list, names).unwrap_or_else(|e| fail(&format!("{}: {e}", list.display())));
        let _ = std::fs::remove_file(&out);
        let leap = std::env::current_exe().expect("this executable");
        let args = [String::from("stock"), list.display().to_string(), out.display().to_string(), self.prefix.display().to_string(),
            String::from(STOCK_GITHASH)];
        let (code, _, output) = run_main(&resolver(&self.base, &[]), "LakeOptions", &args, &leap, &self.dir, &[("LAKE_NO_CACHE", "1".into())]);
        if code != 0 {
            // Stock's builds are taken when Lake can tell they are up to date; otherwise the modules build from source.
            eprintln!("warning: the check of stock's .olean files failed: {}", String::from_utf8_lossy(&output).trim());
            return Default::default();
        }
        let text = std::fs::read_to_string(&out).unwrap_or_else(|e| fail(&format!("{}: {e}", out.display())));
        serde_json::from_str(&text).unwrap_or_else(|e| fail(&format!("{}: {e}", out.display())))
    }

    /// The native inputs of the plan's libraries that take more than their modules ([`Plan::natives`]), built by Lake's
    /// build of the workspace (`LakeOptions`' `natives`, the [`resolver`] run in the workspace with Lake's release
    /// caches off and leap as the `lean` the targets' programs find: [`lean_main`]): each library's extra dependency
    /// targets, and its link objects and libraries linked into one shared library ([`link_natives`]), which
    /// `.lake/leap/natives.json` names for each of the library's modules, for the build to load before their native
    /// code (`precompiled::set_natives`). Libraries of the dependency packages alone, of the same list as the last
    /// build's, whose outputs are all there, under a plan from the plan cache (the packages' checkouts unchanged), are
    /// the last build's: Lake's build of them is not run again.
    fn natives(&self, plan: &Plan, cfg: BuildCfg) {
        let path = self.state.join("natives.json");
        let _ = std::fs::remove_file(&path);
        if plan.natives.is_empty() { return; }
        let list = self.state.join("natives.txt");
        let lines: String = plan.natives.iter().map(|n| format!("{} {}\n", n.package, n.library)).collect();
        let built = self.state.join("natives-built.json");
        let unchanged = !cfg.reconfigure
            && self.cached_plan.get()
            && plan.natives.iter().all(|n| plan.root.as_deref() != Some(n.package.as_str()))
            && std::fs::read_to_string(&list).is_ok_and(|last| last == lines)
            && std::fs::read_to_string(&built).ok().and_then(|text| serde_json::from_str::<Vec<serde_json::Value>>(&text).ok())
                .is_some_and(|rows| rows.iter().all(|row| ["objects", "libraries"].iter().all(|field| {
                    row[field].as_array().is_some_and(|files| files.iter().all(|f| f.as_str().is_some_and(|f| self.dir.join(f).exists())))
                })));
        std::fs::write(&list, &lines).unwrap_or_else(|e| fail(&format!("{}: {e}", list.display())));
        if !unchanged {
            log_progress(cfg, "Building native libraries...");
            self.build_natives(&list, &built, cfg);
        }
        self.link_natives_of(plan, &built, &path);
    }

    /// Prepare a Lake sysroot under `.lake/leap` (`bin/lean` -> leap, `include/lean` headers) and return the
    /// augmented `PATH` for Lake build steps (`build_natives`, `custom_targets`).
    fn prepare_lake_sysroot(&self, leap: &Path) -> (&Path, String) {
        let sysroot = &self.state;
        let bin = sysroot.join("bin");
        std::fs::create_dir_all(&bin).unwrap_or_else(|e| fail(&format!("{}: {e}", bin.display())));
        let lean = bin.join("lean");
        let _ = std::fs::remove_file(&lean);
        std::os::unix::fs::symlink(leap, &lean).unwrap_or_else(|e| fail(&format!("{}: {e}", lean.display())));
        let include = sysroot.join("include/lean");
        std::fs::create_dir_all(&include).unwrap_or_else(|e| fail(&format!("{}: {e}", include.display())));
        for (name, text) in LEAN_HEADERS {
            std::fs::write(include.join(name), text).unwrap_or_else(|e| fail(&format!("{}: {e}", include.display())));
        }
        let search = format!("{}:{}", bin.display(), std::env::var("PATH").unwrap_or_default());
        (sysroot, search)
    }

    /// The root package's `kind` driver (`test` or `lint`), as Lake resolves it (LakeOptions' `driver`).
    fn driver(&self, kind: &str) -> Driver {
        let out = self.state.join(format!("{kind}-driver.json"));
        let leap = std::env::current_exe().expect("this executable");
        let (sysroot, search) = self.prepare_lake_sysroot(&leap);
        let args = [String::from("driver"), kind.into(), out.display().to_string(), sysroot.display().to_string()];
        let (code, _, output) = run_main(&resolver(&self.base, &[]), "LakeOptions", &args, &leap, &self.dir,
            &[("LAKE_NO_CACHE", "1".into()), ("PATH", search)]);
        if code != 0 {
            std::io::Write::write_all(&mut std::io::stderr(), format_resolver_output(&output).as_bytes()).expect("print the resolver's output");
            exit_clean(1);
        }
        serde_json::from_str(&std::fs::read_to_string(&out).unwrap_or_else(|e| fail(&format!("{}: {e}", out.display()))))
            .unwrap_or_else(|e| fail(&format!("{}: {e}", out.display())))
    }

    /// Run package `package`'s script `name` with the arguments `args`, as `lake test` and `lake lint` run a script
    /// driver: its exit status, its output printed as it runs.
    fn run_script(&self, package: &str, name: &str, args: &[String]) -> i32 {
        let leap = std::env::current_exe().expect("this executable");
        let (sysroot, search) = self.prepare_lake_sysroot(&leap);
        let args: Vec<String> = ["script", package, name, &sysroot.display().to_string()].into_iter().map(String::from)
            .chain(args.iter().cloned()).collect();
        run_main_live(&resolver(&self.base, &[]), "LakeOptions", &args, &leap, &self.dir,
            &[("LAKE_NO_CACHE", "1".into()), ("PATH", search)])
    }

    /// Run any custom Lake `target` declarations requested directly (e.g. `leap build auditModules`).
    fn custom_targets(&self, plan: &Plan, cfg: BuildCfg) {
        if plan.custom_targets.is_empty() { return; }
        let list = self.state.join("custom-targets.txt");
        let lines: String = plan.custom_targets.iter().map(|t| format!("{} {}\n", t.package, t.target)).collect();
        std::fs::write(&list, &lines).unwrap_or_else(|e| fail(&format!("{}: {e}", list.display())));
        let leap = std::env::current_exe().expect("this executable");
        let (sysroot, search) = self.prepare_lake_sysroot(&leap);
        let args = [String::from("custom-targets"), list.display().to_string(), sysroot.display().to_string()];
        let (code, _, output) = run_main(&resolver(&self.base, &[]), "LakeOptions", &args, &leap, &self.dir,
            &[("LAKE_NO_CACHE", "1".into()), ("PATH", search)]);
        if !output.is_empty() && (code != 0 || cfg.show_info()) {
            let formatted = format_resolver_output(&output);
            match cfg.stream {
                LogStream::Build if code == 0 => std::io::Write::write_all(&mut std::io::stdout(), formatted.as_bytes()).expect("print target output"),
                _ => std::io::Write::write_all(&mut std::io::stderr(), formatted.as_bytes()).expect("print target output"),
            }
        }
        if code != 0 { exit_clean(1); }
    }

    /// Lake's build of the libraries the file `list` names ([`Workspace::natives`]), what it built written to `built`.
    fn build_natives(&self, list: &Path, built: &Path, cfg: BuildCfg) {
        // The Lean installation the resolver's Lake runs with (`loadWorkspaceHere`'s install path): `bin/lean`, leap, and
        // `include/lean`, Lean's C headers, which a package's `buildO` compiles against (`getLeanIncludeDir`), as stock's
        // toolchain has them.
        let leap = std::env::current_exe().expect("this executable");
        let (sysroot, search) = self.prepare_lake_sysroot(&leap);
        // A run that fails leaves no record of what an earlier one built.
        let _ = std::fs::remove_file(built);
        let args = [String::from("natives"), list.display().to_string(), built.display().to_string(), sysroot.display().to_string()];
        let (code, _, output) = run_main(&resolver(&self.base, &[]), "LakeOptions", &args, &leap, &self.dir,
            &[("LAKE_NO_CACHE", "1".into()), ("PATH", search)]);
        if !output.is_empty() && (code != 0 || cfg.show_info()) {
            let formatted = format_resolver_output(&output);
            match cfg.stream {
                LogStream::Build if code == 0 => std::io::Write::write_all(&mut std::io::stdout(), formatted.as_bytes()).expect("print the resolver's output"),
                _ => std::io::Write::write_all(&mut std::io::stderr(), formatted.as_bytes()).expect("print the resolver's output"),
            }
        }
        if code != 0 { exit_clean(1); }
    }

    /// `.lake/leap/natives.json` (`path`) from what Lake built of the plan's libraries (`built`, [`Workspace::natives`]).
    fn link_natives_of(&self, plan: &Plan, built: &Path, path: &Path) {
        #[derive(serde::Deserialize)]
        struct Built { package: String, library: String, objects: Vec<PathBuf>, libraries: Vec<PathBuf> }
        let built: Vec<Built> = serde_json::from_str(&std::fs::read_to_string(built).unwrap_or_else(|e| fail(&format!("{}: {e}", built.display()))))
            .unwrap_or_else(|e| fail(&format!("{}: {e}", built.display())));
        let rows: Vec<serde_json::Value> = plan.natives.iter().map(|n| {
            let b = built.iter().find(|b| b.package == n.package && b.library == n.library)
                .unwrap_or_else(|| fail(&format!("the resolver built no natives of {} {}", n.package, n.library)));
            let file = (!b.objects.is_empty() || !b.libraries.is_empty()).then(|| link_natives(&b.objects, &b.libraries));
            serde_json::json!({"modules": n.modules, "file": file})
        }).collect();
        std::fs::write(path, serde_json::Value::Array(rows).to_string()).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
    }

    /// `built`, the modules the build in `out` made, then those of the workspace's earlier set that it did not make and
    /// that are still over `base` with the same artifacts of their imports, each linked into `out`'s artifacts: a
    /// module built before stays importable, as the `.olean` files of Lake's earlier builds do.
    fn with_earlier(&self, base: &crate::build::deps::DependencySet, out: &Path, built: Vec<(String, crate::artifact::Hash)>)
        -> Vec<(String, crate::artifact::Hash)>
    {
        let set = self.set();
        // A set a leap of another artifact format wrote has nothing this one imports.
        let format = std::fs::read_to_string(set.join("format")).unwrap_or_default();
        if !set.join("modules.txt").is_file() || format.trim() != crate::artifact::hex(&crate::artifact::toolchain()) { return built; }
        let earlier = crate::build::deps::DependencySet::load(&set);
        let n = base.modules.len();
        if earlier.modules.len() < n || earlier.modules[..n].iter().zip(&base.modules).any(|(a, b)| a.hash != b.hash) {
            return built;
        }
        let key = base.toolchain_key();
        let store = out.join("artifacts");
        let mut hashes: rustc_hash::FxHashMap<String, crate::artifact::Hash> =
            base.modules.iter().map(|m| (m.header.module.clone(), m.hash)).chain(built.iter().cloned()).collect();
        let mut modules = built;
        // In the earlier set's build order, an import order: a module's imports are decided before it.
        for m in &earlier.modules[n..] {
            if m.header.base != key || hashes.contains_key(&m.header.module) { continue; }
            let manifest = crate::artifact::Artifact::map(&m.path, &m.hash).and_then(|a| a.manifest())
                .unwrap_or_else(|e| fail(&format!("{}: {e}", set.display())));
            if !manifest.iter().all(|i| i.module == m.header.module || hashes.get(&i.module) == Some(&i.hash)) { continue; }
            let to = crate::artifact::path(&store, &m.hash);
            if !to.exists() {
                if let Some(parent) = to.parent() {
                    std::fs::create_dir_all(parent)
                        .unwrap_or_else(|e| fail(&format!("{}: {e}", parent.display())));
                }
                std::fs::hard_link(&m.path, &to).or_else(|_| std::fs::copy(&m.path, &to).map(drop))
                    .unwrap_or_else(|e| fail(&format!("{}: {e}", to.display())));
            }
            hashes.insert(m.header.module.clone(), m.hash);
            modules.push((m.header.module.clone(), m.hash));
        }
        modules
    }

    /// `.lake/leap/dependencies.txt`: the modules of other packages the workspace's last plan took, a name a line, which
    /// each later plan takes as well while a module of the root package still imports them (`LakeOptions`' `plan`), so
    /// that the set of them, which the workspace's own modules build over ([`Workspace::dependency_set`]), stays the
    /// same when the targets change and follows the root package's imports.
    fn kept(&self) -> PathBuf {
        self.state.join("dependencies.txt")
    }

    /// [`Workspace::kept`] as the plan's dependency modules `dependencies`; written only when that changes it, as the
    /// plan cache observes the file.
    fn keep(&self, dependencies: &[&crate::build::plan::Module]) {
        if write_kept_dependencies(&self.kept(), dependencies) {
            // The plan's resolver run read the list before it: the plan of the new list is the same plan, whose
            // dependency modules the list now names.
            if let Some(entry) = self.plan_entry.borrow().as_ref() { plan_cache::refresh(entry, &resolver_given(&resolver(&self.base, &[]))); }
        }
    }

    /// The set of the plan's modules outside the root package, the workspace's dependencies, over the base set, once
    /// the user's cache has each of them: in `~/.cache/leap/sets/KEY`, KEY its identity (`DependencySet::key`), which
    /// workspaces that share the same dependencies share. None while the cache lacks one of them, or when there are none.
    ///
    /// `.lake/leap/dependency-set.json` remembers the set with what decided it: the plan's dependency modules (names,
    /// files, settings, headers) and the stamps of their sources and of the files their elaboration read
    /// (`plan_cache::Stamp`); while those hold, the set is the remembered one, and the sources are not read again.
    fn dependency_set(&self, plan: &Plan, leap_only: bool) -> Option<PathBuf> {
        let dependencies = plan.dependencies();
        if dependencies.is_empty() { return None; }
        let settings = plan.settings();
        let memo = self.state.join("dependency-set.json");
        let mut inputs = blake3::Hasher::new();
        inputs.update(env!("LEAP_BUILD_ID").as_bytes()).update(self.base.as_os_str().as_encoded_bytes()).update(b"\0");
        inputs.update(&[u8::from(leap_only)]);
        for m in &dependencies {
            for part in [m.name.as_bytes(), m.file.as_os_str().as_encoded_bytes(), settings[&m.name].get().as_bytes()] {
                inputs.update(&(part.len() as u64).to_le_bytes()).update(part);
            }
            for i in &m.imports { inputs.update(i.module.as_bytes()).update(i.flags().as_bytes()).update(b"\0"); }
            inputs.update(&[u8::from(m.module)]);
        }
        let inputs = inputs.finalize().to_hex().to_string();
        #[derive(serde::Serialize, serde::Deserialize)]
        struct Memo { inputs: String, set: PathBuf, taken: i64, files: Vec<(PathBuf, crate::build::plan_cache::Stamp)> }
        let remembered = std::fs::read(&memo).ok().and_then(|bytes| serde_json::from_slice::<Memo>(&bytes).ok())
            .filter(|m| m.inputs == inputs && m.set.join("modules.txt").is_file())
            .filter(|m| crate::build::par::map(&m.files.iter().collect::<Vec<_>>(), |(file, s)| {
                s.settled(m.taken) && crate::build::plan_cache::stamp(file) == Some(*s)
            }).into_iter().all(|held| held));
        if let Some(m) = remembered { return Some(m.set); }
        let taken = crate::build::plan_cache::now();
        let base = load_set(&self.base);
        let cache = crate::build::user_cache::UserCache::open();
        let entries = cached_entries(&cache, &base, &dependencies, &settings, leap_only)?;
        let files: Vec<PathBuf> = dependencies.iter().map(|m| m.file.clone())
            .chain(entries.iter().flat_map(|(_, _, e)| e.reads.iter().cloned())).collect();
        let stamps: Option<Vec<_>> = crate::build::par::map(&files, |f| crate::build::plan_cache::stamp(f)).into_iter().collect();
        // In canonical order (`artifact::canonical_order`), whatever order the plan took them in: a set of the same
        // modules is the same set, with the same cache entries (its snapshot and kernel image), in every workspace.
        let index: rustc_hash::FxHashMap<&str, usize> = dependencies.iter().enumerate().map(|(k, m)| (m.name.as_str(), k)).collect();
        let order = crate::artifact::canonical_order(&(0..dependencies.len()).collect::<Vec<_>>(),
            &|k| dependencies[k].imports.iter().filter_map(|i| index.get(i.module.as_str()).copied()).collect(),
            &|k| dependencies[k].name.clone());
        let modules: Vec<(String, crate::artifact::Hash)> = order.into_iter().map(|k| (entries[k].0.clone(), entries[k].2.artifact)).collect();
        // Named by its modules and its layers over the toolchain.
        let mut key = blake3::Hasher::new();
        for hash in base.modules.iter().map(|m| &m.hash).chain(modules.iter().map(|(_, h)| h)) { key.update(hash); }
        key.update(crate::build::deps::Layers::over(&base).text().as_bytes());
        let dir = crate::elab::lean_meta::cache_dir().join("sets").join(key.finalize().to_hex().as_str());
        if !dir.join("modules.txt").is_file() {
            std::fs::create_dir_all(dir.parent().expect("the sets' directory")).expect("create the sets' directory");
            crate::build::deps::DependencySet::write(&dir, &base, cache.store(), &modules, &self.base.join("head.jsonl"),
                Some(crate::build::deps::Layers::over(&base)));
        }
        if let Some(stamps) = stamps {
            let m = Memo { inputs, set: dir.clone(), taken, files: files.into_iter().zip(stamps).collect() };
            let staging = memo.with_extension(format!("tmp{}", std::process::id()));
            std::fs::write(&staging, serde_json::to_vec(&m).expect("the memo as JSON")).expect("write the dependency set's memo");
            std::fs::rename(&staging, &memo).expect("write the dependency set's memo");
        }
        Some(dir)
    }

    /// The release server's keys of the workspace's dependency packages that the root's manifest pins by git
    /// revision (`build::dependency_cache::key`): the package with the most of the plan's modules first, those the plan
    /// has none of last, in the manifest's order.
    fn package_keys(&self, plan: &Plan) -> Vec<(String, crate::artifact::Hash)> {
        let read = |path: &Path| std::fs::read_to_string(path).ok();
        let Some(manifest) = read(&self.dir.join("lake-manifest.json")) else { return Vec::new() };
        let root: serde_json::Value = serde_json::from_str(&manifest).unwrap_or_default();
        let packages_dir = self.dir.join(root["packagesDir"].as_str().unwrap_or(".lake/packages"));
        let pins = crate::build::dependency_cache::pinned(&manifest).unwrap_or_default();
        let base = load_set(&self.base).key();
        let mut packages: Vec<&str> = packages_by_size(&plan.dependencies()).into_iter().map(|(p, _)| p).collect();
        for (name, _) in &pins {
            if !packages.contains(&name.as_str()) { packages.push(name); }
        }
        packages.into_iter().filter_map(|package| {
            let (_, rev) = pins.iter().find(|(name, _)| name == package)?;
            let own = read(&packages_dir.join(package).join("lake-manifest.json"))
                .map_or_else(Vec::new, |m| crate::build::dependency_cache::pinned(&m).unwrap_or_default());
            Some((package.to_string(), crate::build::dependency_cache::key(&base, package, rev, &own)))
        }).collect()
    }

    /// The workspace's dependency modules from the release server's cache into the user's cache, its packages'
    /// archives ([`Workspace::package_keys`]) tried in order until one is there, saying what came: `Unpacked` when an
    /// archive came, `Had` when the user's cache had one, `Missing` when the server has none or cannot be reached.
    fn fetch_dependencies(&self, plan: &Plan, cfg: BuildCfg) -> crate::build::dependency_cache::Got {
        use crate::build::dependency_cache::Got;
        for (package, key) in self.package_keys(plan) {
            let downloading = || log_line(cfg, &format!("Downloading {package} from the leap cache..."));
            match crate::build::dependency_cache::get(&key, &crate::elab::lean_meta::cache_dir(), downloading) {
                Ok(Got::Unpacked { bytes, files }) => {
                    log_line(cfg, &format!("downloaded {package} ({} modules, {} MB) from the leap cache", files / 2, bytes / 1_000_000));
                    return Got::Unpacked { bytes, files };
                }
                Ok(Got::Had) => return Got::Had,
                Ok(Got::Missing) => {}
                Err(e) => {
                    log_warn(cfg, &format!("warning: the leap cache: {e}"));
                    return Got::Missing;
                }
            }
        }
        Got::Missing
    }

    /// The workspace's packages configured by a `lakefile.lean`, by the name Lake's configuration trace gives each (the
    /// root's `[anonymous]`, a dependency's its manifest name), with the file: the root's, and the manifest's packages'
    /// in its packages directory (or, of a path dependency, at its directory).
    fn lean_configs(&self) -> Vec<(String, PathBuf)> {
        let mut configs = vec![(String::from("[anonymous]"), self.dir.join("lakefile.lean"))];
        let manifest = std::fs::read_to_string(self.dir.join("lake-manifest.json")).ok()
            .and_then(|text| serde_json::from_str::<serde_json::Value>(&text).ok()).unwrap_or_default();
        let packages = self.dir.join(manifest["packagesDir"].as_str().unwrap_or(".lake/packages"));
        for p in manifest["packages"].as_array().into_iter().flatten() {
            let (Some(name), Some(config)) = (p["name"].as_str(), p["configFile"].as_str()) else { continue };
            let dir = match p["dir"].as_str() { Some(dir) => self.dir.join(dir), None => packages.join(name) };
            configs.push((name.to_string(), dir.join(config)));
        }
        configs.retain(|(_, file)| file.extension().is_some_and(|e| e == "lean") && file.is_file());
        configs
    }

    /// Where the user cache keeps leap's elaborated configuration of the package `name` whose `lakefile.lean` is `file`
    /// ([`Workspace::store_lake_configs`]), by the two.
    fn lake_config_entry(name: &str, file: &Path) -> Option<PathBuf> {
        let bytes = std::fs::read(file).ok()?;
        let key = blake3::Hasher::new().update(name.as_bytes()).update(&[0]).update(&bytes).finalize();
        Some(crate::elab::lean_meta::cache_dir().join("lake-config").join(&key.to_hex()[..32]))
    }

    /// The configuration trace in the file `file` as Lake writes it: its package index, name and Lean githash.
    fn lake_config_trace(file: &Path) -> Option<(u64, String, String)> {
        let trace: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(file).ok()?).ok()?;
        Some((trace["idx"].as_u64()?, trace["name"].as_str()?.to_string(), trace["leanHash"].as_str()?.to_string()))
    }

    /// Leap's elaborations of the workspace's `lakefile.lean`s, made by the resolver (`.lake/config/IDX`, their traces'
    /// githash `githash`), kept in the user cache for any workspace with the same package and file
    /// ([`Workspace::seed_lake_configs`]). Elaborating one takes the resolver seconds.
    fn store_lake_configs(&self, githash: &str) {
        let configs = self.lean_configs();
        let Ok(dirs) = std::fs::read_dir(self.dir.join(".lake/config")) else { return };
        for dir in dirs.flatten().map(|d| d.path()) {
            let (olean, trace) = (dir.join("lakefile.olean"), dir.join("lakefile.olean.trace"));
            let Some((_, name, hash)) = Self::lake_config_trace(&trace) else { continue };
            if hash != githash || !olean.is_file() { continue; }
            let Some(entry) = configs.iter().find(|(n, _)| *n == name).and_then(|(n, file)| Self::lake_config_entry(n, file)) else { continue };
            if std::fs::read(entry.join("lakefile.olean.trace")).ok() == std::fs::read(&trace).ok() { continue; }
            // Written beside its place and renamed into it, so that an entry exists only whole.
            let staging = entry.with_extension(format!("tmp{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&staging);
            let written = std::fs::create_dir_all(&staging).is_ok()
                && copy_writable(&olean, &staging.join("lakefile.olean")) && copy_writable(&trace, &staging.join("lakefile.olean.trace"));
            let _ = std::fs::remove_dir_all(&entry);
            if !(written && std::fs::rename(&staging, &entry).is_ok()) { let _ = std::fs::remove_dir_all(&staging); }
        }
    }

    /// The user cache's elaborations of the workspace's `lakefile.lean`s ([`Workspace::store_lake_configs`]) put where
    /// Lake looks for them (`.lake/config/IDX`, IDX the package index of the entry's trace), unless that place has one
    /// of leap's already (its trace's githash `githash`). Lake takes one only when its trace is the one Lake expects of
    /// the package (index, name, Lean githash, file hash, options) and elaborates the file otherwise, as it does
    /// without one. Copies, not links: Lake rewrites a trace in place.
    fn seed_lake_configs(&self, githash: &str) {
        for (name, file) in self.lean_configs() {
            let Some(entry) = Self::lake_config_entry(&name, &file) else { continue };
            let Some((idx, _, _)) = Self::lake_config_trace(&entry.join("lakefile.olean.trace")) else { continue };
            let dir = self.dir.join(".lake/config").join(idx.to_string());
            if Self::lake_config_trace(&dir.join("lakefile.olean.trace")).is_some_and(|(_, _, hash)| hash == githash) { continue; }
            if std::fs::create_dir_all(&dir).is_err() { continue; }
            for f in ["lakefile.olean", "lakefile.olean.trace"] {
                let staging = dir.join(format!("{f}.tmp{}", std::process::id()));
                if !copy_writable(&entry.join(f), &staging) || std::fs::rename(&staging, dir.join(f)).is_err() {
                    let _ = std::fs::remove_file(&staging);
                    break;
                }
            }
        }
    }

    /// The workspace resolver's program set ([`resolver`]), saying so when it is prepared for the first time.
    fn prepared_resolver(&self, cfg: BuildCfg) -> PathBuf {
        if !program_set_cached(&self.base, "resolver", LAKE_OPTIONS) {
            log_progress(cfg, "Preparing workspace resolver (one-time)...");
        }
        resolver(&self.base, &[])
    }

    /// `lake update PACKAGE…` (all of the root's dependencies when `packages` is empty), run by Lake in the resolver
    /// (LakeOptions' `update`) without Mathlib's post-update hook (`MATHLIB_NO_CACHE_ON_UPDATE`): the exit status, Lake's
    /// output printed as it runs.
    fn update(&self, packages: &[String], cfg: BuildCfg) -> i32 {
        log_progress(cfg, "Updating the workspace's dependencies...");
        let leap = std::env::current_exe().expect("this executable");
        let (sysroot, search) = self.prepare_lake_sysroot(&leap);
        let args: Vec<String> = ["update".to_string(), sysroot.display().to_string()].into_iter().chain(packages.iter().cloned()).collect();
        let resolver = self.prepared_resolver(cfg);
        clear_any_transient();
        run_main_live(&resolver, "LakeOptions", &args, &leap, &self.dir,
            &[("LAKE_NO_CACHE", "1".into()), ("PATH", search), ("MATHLIB_NO_CACHE_ON_UPDATE", "1".into())])
    }

    /// Whether the workspace's manifest has a package named `name`.
    fn has_package(&self, name: &str) -> bool {
        let manifest = std::fs::read_to_string(self.dir.join("lake-manifest.json")).ok()
            .and_then(|text| serde_json::from_str::<serde_json::Value>(&text).ok());
        manifest.is_some_and(|m| m["packages"].as_array().is_some_and(|ps| ps.iter().any(|p| p["name"] == name)))
    }

    /// `leap cache get`: the workspace's dependency packages from the release server's cache, unless the user's cache
    /// has them: the exit status.
    fn cache_get(&self, cfg: BuildCfg) -> i32 {
        let plan = self.plan(&[], cfg);
        if !plan.dependencies().is_empty() && self.dependency_set(&plan, cfg.no_olean).is_some() {
            log_line(cfg, "the workspace's dependencies are in the local cache");
            return 0;
        }
        match self.fetch_dependencies(&plan, cfg) {
            crate::build::dependency_cache::Got::Unpacked { .. } => 0,
            crate::build::dependency_cache::Got::Had => {
                log_line(cfg, "the workspace's dependencies are in the local cache, downloaded from the leap cache before");
                0
            }
            crate::build::dependency_cache::Got::Missing => {
                log_line(cfg, "the workspace's dependencies are not in the leap cache: `leap build` builds them from source");
                1
            }
        }
    }

    /// The archive of the workspace's dependency modules for the release server's cache, from the user's cache, which
    /// a build of the workspace filled (`build::dependency_cache::pack`), in `out`: the exit status.
    fn pack_dependencies(&self, out: &Path, cfg: BuildCfg) -> i32 {
        let plan = self.plan(&[], cfg);
        let dependencies = plan.dependencies();
        if dependencies.is_empty() { fail("the workspace has no dependencies to pack"); }
        let cache = crate::build::user_cache::UserCache::open();
        let entries = cached_entries(&cache, &load_set(&self.base), &dependencies, &plan.settings(), true)
            .unwrap_or_else(|| fail("the user's cache lacks a dependency module: build the workspace (`leap build`) first"));
        let root = crate::elab::lean_meta::cache_dir();
        let mut files = Vec::with_capacity(2 * entries.len());
        for (_, key, entry) in &entries {
            files.push(PathBuf::from("index").join(crate::artifact::hex(key)));
            let artifact = crate::artifact::path(cache.store(), &entry.artifact);
            files.push(artifact.strip_prefix(&root).expect("the store in the user's cache").to_path_buf());
        }
        let threads = std::thread::available_parallelism().map_or(1, |n| n.get() as u32);
        let Some((_, key)) = self.package_keys(&plan).into_iter().next() else {
            fail("the workspace's manifest pins no dependency package by git revision")
        };
        let archive = crate::build::dependency_cache::pack(&key, &root, &files, out, threads).unwrap_or_else(|e| fail(&e));
        let bytes = std::fs::metadata(&archive).map_or(0, |m| m.len());
        println!("packed {} ({} modules, {} MB): {}", dependencies_label(&dependencies), dependencies.len(), bytes / 1_000_000, archive.display());
        0
    }

    /// The workspace's set: the base set and the workspace's modules built so far.
    fn set(&self) -> PathBuf {
        self.state.join("set")
    }

    /// Where Lake places the executable for `exe` (typically `.lake/build/bin/<name>`), relative to the workspace.
    fn exe_path(&self, exe: &crate::build::plan::Exe) -> PathBuf {
        exe_output_path(&self.dir, &exe.file)
    }

    /// The executable `exe`'s file: a program executable (`crate::launch`) that runs the root's `main` from the
    /// workspace's set with its arguments, on the toolchain's base set.
    fn launcher(&self, exe: &crate::build::plan::Exe) {
        let modules = std::fs::read_to_string(self.set().join("modules.txt"))
            .unwrap_or_else(|e| fail(&format!("{}: {e}", self.set().join("modules.txt").display())));
        let base = crate::build::deps::Layers::read(&self.set())
            .unwrap_or_else(|| fail(&format!("{}: a workspace set without layers", self.set().display()))).base;
        let toolchain = load_set(&self.base);
        let runtime = std::env::current_exe().expect("this executable").display().to_string();
        crate::launch::write_executable(&self.exe_path(exe), &crate::launch::Payload {
            runtime, toolchain: crate::artifact::hex(&toolchain.key()), root: exe.root.clone(), modules, base });
    }
}

fn exe_output_path(ws_dir: &Path, exe_file: &Path) -> PathBuf {
    ws_dir.join(exe_file)
}

/// Which stream currently holds an unterminated ANSI transient progress line (`0 = none`, `1 = stdout`, `2 = stderr`).
static TRANSIENT_STREAM: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

const ANSI_CLEAR_LINE: &str = "\x1B[2K\r";

fn stream_code(stream: LogStream) -> u8 {
    match stream {
        LogStream::Build => 1,
        LogStream::Other => 2,
    }
}

fn clear_transient_on(stream: LogStream, w: &mut dyn std::io::Write) {
    let code = stream_code(stream);
    if TRANSIENT_STREAM
        .compare_exchange(
            code,
            0,
            std::sync::atomic::Ordering::AcqRel,
            std::sync::atomic::Ordering::Acquire,
        )
        .is_ok()
    {
        let _ = w.write_all(ANSI_CLEAR_LINE.as_bytes());
    }
}

fn clear_any_transient() {
    use std::io::Write;
    let prev = TRANSIENT_STREAM.swap(0, std::sync::atomic::Ordering::AcqRel);
    match prev {
        1 => {
            let mut out = std::io::stdout().lock();
            let _ = out.write_all(ANSI_CLEAR_LINE.as_bytes());
            let _ = out.flush();
        }
        2 => {
            let mut err = std::io::stderr().lock();
            let _ = err.write_all(ANSI_CLEAR_LINE.as_bytes());
            let _ = err.flush();
        }
        _ => {}
    }
}

fn chalk_ansi(code: &str, text: &str) -> String {
    format!("\x1B[{code}m{text}\x1B[m")
}

fn write_log_line(cfg: BuildCfg, line: &str, transient: bool) {
    use std::io::Write;
    let mut write_to = |w: &mut dyn Write| {
        if cfg.use_ansi && transient {
            let _ = write!(w, "{ANSI_CLEAR_LINE}{line}");
            TRANSIENT_STREAM.store(stream_code(cfg.stream), std::sync::atomic::Ordering::Release);
        } else {
            clear_transient_on(cfg.stream, w);
            let _ = writeln!(w, "{line}");
        }
        let _ = w.flush();
    };
    match cfg.stream {
        LogStream::Build => {
            let mut out = std::io::stdout().lock();
            write_to(&mut out);
        }
        LogStream::Other => {
            let mut err = std::io::stderr().lock();
            write_to(&mut err);
        }
    }
}

fn log_line(cfg: BuildCfg, line: &str) {
    if cfg.show_info() {
        write_log_line(cfg, line, false);
    }
}

/// Ephemeral build-phase status banner: replaced in place on a TTY, plain line otherwise.
fn log_progress(cfg: BuildCfg, line: &str) {
    if cfg.show_info() {
        write_log_line(cfg, line, true);
    }
}

fn log_warn(cfg: BuildCfg, line: &str) {
    if cfg.out_level <= LogLevel::Warning {
        write_log_line(cfg, line, false);
    }
}

/// Process group of the currently running managed child (`build --plan` / `run_main`), so `SIGINT` and `SIGTERM`
/// terminate the entire child process tree (supervisor, lanes, kernel workers) immediately.
static ACTIVE_CHILD_PGID: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(0);
static RECEIVED_SIGNAL: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(0);
static SIGNALS_INSTALLED: std::sync::Once = std::sync::Once::new();

#[cfg(unix)]
extern "C" fn handle_termination_signal(sig: libc::c_int) {
    let prev = RECEIVED_SIGNAL.swap(sig, std::sync::atomic::Ordering::AcqRel);
    let pgid = ACTIVE_CHILD_PGID.load(std::sync::atomic::Ordering::Acquire);
    if pgid > 0 {
        // SAFETY: `kill` is async-signal-safe; `-pgid` signals the entire child process group.
        unsafe { libc::kill(-pgid, libc::SIGKILL); }
    }
    // On a second signal, or when no managed child wait loop is active to run cleanups, exit immediately.
    if prev != 0 || pgid <= 0 {
        // SAFETY: `_exit` is async-signal-safe; standard 128+sig exit status.
        unsafe { libc::_exit(128 + sig); }
    }
}

fn check_received_signal() {
    let sig = RECEIVED_SIGNAL.load(std::sync::atomic::Ordering::Acquire);
    if sig != 0 {
        exit_clean(128 + sig);
    }
}

fn install_child_signal_handlers() {
    #[cfg(unix)]
    SIGNALS_INSTALLED.call_once(|| unsafe {
        let mut sa: libc::sigaction = std::mem::zeroed();
        sa.sa_sigaction = handle_termination_signal as *const () as usize;
        libc::sigemptyset(&mut sa.sa_mask);
        sa.sa_flags = 0;
        libc::sigaction(libc::SIGINT, &sa, std::ptr::null_mut());
        libc::sigaction(libc::SIGTERM, &sa, std::ptr::null_mut());
    });
}

/// Configure `cmd` to run in its own process group and die immediately (`SIGKILL`) if `leap` dies (even on `SIGKILL`).
fn prepare_managed_child(cmd: &mut Command) {
    install_child_signal_handlers();
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        let parent = unsafe { libc::getpid() };
        unsafe {
            cmd.pre_exec(move || {
                if libc::setpgid(0, 0) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
                #[cfg(target_os = "linux")]
                {
                    if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) != 0 {
                        return Err(std::io::Error::last_os_error());
                    }
                    if libc::getppid() != parent {
                        libc::_exit(1);
                    }
                }
                Ok(())
            });
        }
    }
}

struct ActiveChildGuard {
    pgid: i32,
    disarmed: bool,
}

impl ActiveChildGuard {
    fn arm(child_pid: u32) -> Self {
        let pgid = child_pid as i32;
        ACTIVE_CHILD_PGID.store(pgid, std::sync::atomic::Ordering::Release);
        let sig = RECEIVED_SIGNAL.load(std::sync::atomic::Ordering::Acquire);
        if sig != 0 {
            #[cfg(unix)]
            unsafe {
                libc::kill(-pgid, libc::SIGKILL);
            }
            ACTIVE_CHILD_PGID.store(0, std::sync::atomic::Ordering::Release);
            exit_clean(128 + sig);
        }
        Self { pgid, disarmed: false }
    }

    fn disarm(&mut self) {
        self.disarmed = true;
        ACTIVE_CHILD_PGID.store(0, std::sync::atomic::Ordering::Release);
    }
}

impl Drop for ActiveChildGuard {
    fn drop(&mut self) {
        if !self.disarmed {
            ACTIVE_CHILD_PGID.store(0, std::sync::atomic::Ordering::Release);
            #[cfg(unix)]
            if self.pgid > 0 {
                unsafe { libc::kill(-self.pgid, libc::SIGKILL); }
            }
        }
    }
}

/// Format and write one module's status row (and its messages, if any) in Lake's format.
/// Returns `Some(module)` if the module failed (including under `--wfail` / `--iofail` / `--fail-level`).
#[allow(clippy::too_many_arguments)]
fn emit_status_row(
    display_root: &Path,
    files: &rustc_hash::FxHashMap<&str, &Path>,
    plan_warnings: &rustc_hash::FxHashMap<&str, &[String]>,
    out: &Path,
    row: &serde_json::Value,
    index: usize,
    total: usize,
    cfg: BuildCfg,
    is_deps: bool,
) -> Option<String> {
    use std::io::Write;
    let status = row["status"].as_str();
    if status == Some("blocked") {
        return None;
    }
    let m = row["module"].as_str().expect("a status row's module");
    let denom = total.max(index);
    let progress = format!("[{index}/{denom}]");
    let stripped = m.replace(['«', '»'], "");
    let file = files
        .get(stripped.as_str())
        .map(|f| f.strip_prefix(display_root).unwrap_or(f).display().to_string())
        .unwrap_or_default();
    let messages = std::fs::read_to_string(out.join(format!("{m}.messages"))).unwrap_or_default();
    let mut lines: Vec<(&'static str, String)> = plan_warnings
        .get(stripped.as_str())
        .map(|ws| ws.iter().map(|w| ("warning", w.clone())).collect())
        .unwrap_or_default();
    lines.extend(lake_messages(&messages, &file));
    let max_lv = lines.iter().map(|(severity, _)| LogLevel::of_severity(severity)).max();
    let has_error = max_lv == Some(LogLevel::Error);
    let log_failed = max_lv.is_some_and(|lv| lv >= cfg.fail_level);
    let row_failed = status != Some("built") || has_error || log_failed;
    let has_output = row_failed || max_lv.is_some_and(|lv| lv >= cfg.out_level);
    let cached = row["cached"] == true;
    let show_cached = cfg.is_verbose();
    let _ = is_deps;
    let show_job = has_output || (cfg.show_progress() && (!cached || show_cached));
    if !show_job {
        return None;
    }

    let icon = if has_output {
        match max_lv {
            Some(LogLevel::Error) => '✖',
            Some(LogLevel::Warning) => '⚠',
            Some(LogLevel::Info | LogLevel::Trace) => 'ℹ',
            None => '✖',
        }
    } else {
        '✔'
    };
    let elapsed = if !cached {
        row["elapsedMs"]
            .as_u64()
            .map(|ms| format!(" ({})", format_duration_ms(ms)))
            .unwrap_or_default()
    } else {
        String::new()
    };
    let mut w: Box<dyn Write> = match cfg.stream {
        LogStream::Build => Box::new(std::io::stdout().lock()),
        LogStream::Other => Box::new(std::io::stderr().lock()),
    };
    let failed = row_failed.then(|| m.to_owned());
    let header = match status {
        Some("built") if cached && !has_output => format!("{icon} {progress} Cached {m}"),
        Some("built") if cached && !has_error => format!("{icon} {progress} Replayed {m}"),
        Some("built") if !has_error && row["olean"] == true => format!("{icon} {progress} Converted {m}{elapsed}"),
        Some("built") if !has_error => format!("{icon} {progress} Built {m}{elapsed}"),
        _ => format!("✖ {progress} Building {m}{elapsed}"),
    };
    let styled_header = format_status_header(&header, cfg.use_ansi, row_failed, has_output, max_lv);
    if cfg.use_ansi && !has_output {
        write!(w, "{ANSI_CLEAR_LINE}{styled_header}").expect("write the build's log");
        TRANSIENT_STREAM.store(stream_code(cfg.stream), std::sync::atomic::Ordering::Release);
        let _ = w.flush();
        return failed;
    }
    clear_transient_on(cfg.stream, &mut *w);
    writeln!(w, "{styled_header}").expect("write the build's log");
    if has_output {
        let min_msg_lv = if row_failed { LogLevel::Trace } else { cfg.out_level };
        for (severity, line) in &lines {
            if LogLevel::of_severity(severity) >= min_msg_lv {
                writeln!(w, "{line}").expect("write the build's log");
            }
        }
    }
    if status == Some("failed") && !has_error {
        writeln!(w, "error: {m}: {}", row["reason"].as_str().unwrap_or("failed"))
            .expect("write the build's log");
    }
    let _ = w.flush();
    failed
}

fn format_status_header(
    header: &str,
    use_ansi: bool,
    row_failed: bool,
    has_output: bool,
    max_lv: Option<LogLevel>,
) -> String {
    if !use_ansi {
        return header.to_owned();
    }
    let color = if row_failed {
        "1;31"
    } else if has_output {
        match max_lv {
            Some(LogLevel::Error) => "1;31",
            Some(LogLevel::Warning) => "1;33",
            Some(LogLevel::Info | LogLevel::Trace) => "1;34",
            None => "1;31",
        }
    } else {
        "1;32"
    };
    chalk_ansi(color, header)
}

/// Emit all rows already present in `out/status.jsonl` (used for the `cached_build` fast path).
fn report_build_rows(
    display_root: &Path,
    plan: &Plan,
    out: &Path,
    cfg: BuildCfg,
    is_deps: bool,
) -> Vec<String> {
    let files: rustc_hash::FxHashMap<&str, &Path> = plan.modules.iter().map(|m| (m.name.as_str(), m.file.as_path())).collect();
    let plan_warnings: rustc_hash::FxHashMap<&str, &[String]> = plan
        .modules
        .iter()
        .filter(|m| !m.warnings.is_empty())
        .map(|m| (m.name.as_str(), m.warnings.as_slice()))
        .collect();
    let text = std::fs::read_to_string(out.join("status.jsonl")).expect("the build's status");
    let rows: Vec<serde_json::Value> = text.lines().filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str::<serde_json::Value>(l).expect("a status row"))
        .collect();
    let total = rows.len();
    let mut failed = Vec::new();
    for (i, row) in rows.iter().enumerate() {
        if let Some(m) = emit_status_row(display_root, &files, &plan_warnings, out, row, i + 1, total, cfg, is_deps) {
            failed.push(m);
        }
    }
    failed
}

/// Run a child `leap-elab build` process in a managed process group while streaming completed module
/// rows live from `out/progress.jsonl` (multi-lane builds) or `out/status.jsonl` (single-lane builds).
#[allow(clippy::too_many_arguments)]
fn run_build_streaming(
    build: &mut Command,
    out: &Path,
    log_path: &Path,
    display_root: &Path,
    plan: &Plan,
    total: usize,
    cfg: BuildCfg,
    is_deps: bool,
) -> Vec<String> {
    use std::io::{Read, Seek, SeekFrom};
    check_received_signal();
    prepare_managed_child(build);
    let log_file = std::fs::File::create(log_path).unwrap_or_else(|e| fail(&format!("{}: {e}", log_path.display())));
    let mut child = build
        .stdout(log_file.try_clone().expect("the build's log"))
        .stderr(log_file)
        .spawn()
        .expect("run the build");
    let mut guard = ActiveChildGuard::arm(child.id());

    let files: rustc_hash::FxHashMap<&str, &Path> =
        plan.modules.iter().map(|m| (m.name.as_str(), m.file.as_path())).collect();
    let plan_warnings: rustc_hash::FxHashMap<&str, &[String]> = plan
        .modules
        .iter()
        .filter(|m| !m.warnings.is_empty())
        .map(|m| (m.name.as_str(), m.warnings.as_slice()))
        .collect();
    let progress_path = out.join("progress.jsonl");
    let status_path = out.join("status.jsonl");
    let mut progress_offset: u64 = 0;
    let mut status_offset: u64 = 0;
    let mut seen: usize = 0;
    let mut seen_modules: rustc_hash::FxHashSet<String> = Default::default();
    let mut failed: Vec<String> = Vec::new();
    let started = std::time::Instant::now();
    let mut startup_noted = false;

    let drain_file = |path: &Path, offset: &mut u64, seen: &mut usize, seen_modules: &mut rustc_hash::FxHashSet<String>, failed: &mut Vec<String>| {
        let Ok(mut f) = std::fs::File::open(path) else { return };
        if f.seek(SeekFrom::Start(*offset)).is_err() { return; }
        let mut buf = String::new();
        if f.read_to_string(&mut buf).is_err() || buf.is_empty() { return; }
        let Some(last_nl) = buf.rfind('\n') else { return };
        let complete = &buf[..=last_nl];
        *offset += complete.len() as u64;
        for line in complete.lines() {
            if line.trim().is_empty() { continue; }
            if let Ok(row) = serde_json::from_str::<serde_json::Value>(line) {
                let Some(module) = row["module"].as_str() else { continue };
                if !seen_modules.insert(module.to_owned()) { continue; }
                *seen += 1;
                if let Some(m) = emit_status_row(display_root, &files, &plan_warnings, out, &row, *seen, total, cfg, is_deps) {
                    failed.push(m);
                }
            }
        }
    };

    let status = loop {
        if progress_path.is_file() {
            drain_file(&progress_path, &mut progress_offset, &mut seen, &mut seen_modules, &mut failed);
        } else {
            drain_file(&status_path, &mut status_offset, &mut seen, &mut seen_modules, &mut failed);
        }
        if RECEIVED_SIGNAL.load(std::sync::atomic::Ordering::Acquire) != 0 {
            #[cfg(unix)]
            if guard.pgid > 0 {
                unsafe { libc::kill(-guard.pgid, libc::SIGKILL); }
            }
            let _ = child.wait();
            guard.disarm();
            check_received_signal();
        }
        if seen == 0 && !startup_noted && started.elapsed() >= std::time::Duration::from_secs(2) {
            startup_noted = true;
            log_progress(cfg, "Loading toolchain and dependency snapshot...");
        }
        match child.try_wait().expect("poll the build") {
            Some(status) => break status,
            None => std::thread::sleep(std::time::Duration::from_millis(50)),
        }
    };
    guard.disarm();
    check_received_signal();
    if progress_path.is_file() {
        drain_file(&progress_path, &mut progress_offset, &mut seen, &mut seen_modules, &mut failed);
    }
    drain_file(&status_path, &mut status_offset, &mut seen, &mut seen_modules, &mut failed);

    if !status.success() || !status_path.is_file() {
        fail_with_log(&format!("the build ended with {status}"), log_path);
    }
    failed
}

fn finish_report(failed: &[String], cfg: BuildCfg) -> bool {
    use std::io::Write;
    let mut w: Box<dyn Write> = match cfg.stream {
        LogStream::Build => Box::new(std::io::stdout().lock()),
        LogStream::Other => Box::new(std::io::stderr().lock()),
    };
    clear_transient_on(cfg.stream, &mut *w);
    if failed.is_empty() {
        if cfg.stream == LogStream::Build && cfg.show_progress() {
            writeln!(w, "Build completed successfully.").expect("write the build's log");
        }
        let _ = w.flush();
        return false;
    }
    writeln!(w, "Some required targets logged failures:").expect("write the build's log");
    for m in failed {
        writeln!(w, "- {m}").expect("write the build's log");
    }
    writeln!(w, "error: build failed").expect("write the build's log");
    let _ = w.flush();
    true
}

/// The stock `.olean` files a build did not use, from its parts' logs `logs` (`M: its stock .olean is not used: REASON`
/// lines): each reason with its modules, the most frequent first.
fn olean_refusals(logs: &[PathBuf]) -> Vec<(String, Vec<String>)> {
    const MARK: &str = ": its stock .olean is not used: ";
    let mut by_reason: rustc_hash::FxHashMap<String, Vec<String>> = Default::default();
    for log in logs {
        for line in std::fs::read_to_string(log).unwrap_or_default().lines() {
            if let Some((module, reason)) = line.split_once(MARK) {
                by_reason.entry(reason.chars().take(200).collect()).or_default().push(module.to_owned());
            }
        }
    }
    let mut refused: Vec<_> = by_reason.into_iter().collect();
    refused.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then_with(|| a.0.cmp(&b.0)));
    refused
}

/// Those of `modules` whose stock build Lake can take as it is as far as the sources tell, as Lake's check would find:
/// each with its `.olean` in its package's build ([`crate::build::plan::lake_olean`]) beside a trace that records its
/// source as it is now ([`crate::build::plan::source_traced`]), and so each of its imports among `modules`. A module
/// whose `.olean` is not at Lake's default path is left to Lake's check.
fn lake_fresh(modules: &[&crate::build::plan::Module]) -> rustc_hash::FxHashSet<String> {
    let by_name: rustc_hash::FxHashMap<&str, &crate::build::plan::Module> = modules.iter().map(|m| (m.name.as_str(), *m)).collect();
    fn fresh<'a>(name: &'a str, by_name: &rustc_hash::FxHashMap<&'a str, &'a crate::build::plan::Module>,
        memo: &mut rustc_hash::FxHashMap<&'a str, bool>) -> bool
    {
        if let Some(&f) = memo.get(name) { return f; }
        let m = by_name[name];
        let own = crate::build::plan::lake_olean(&m.name, &m.file)
            .is_none_or(|olean| olean.is_file() && crate::build::plan::source_traced(&m.name, &m.file, &olean));
        let f = own && m.imports.iter().all(|i| !by_name.contains_key(i.module.as_str()) || fresh(i.module.as_str(), by_name, memo));
        memo.insert(name, f);
        f
    }
    let mut memo = rustc_hash::FxHashMap::default();
    modules.iter().filter(|m| fresh(m.name.as_str(), &by_name, &mut memo)).map(|m| m.name.clone()).collect()
}

/// A module's messages (`LINE:COL[-LINE:COL]: SEVERITY[(KIND)]: TEXT` and its continuation lines) as Lake prints them for
/// the module's source `file`, each with its severity: `SEVERITY: FILE:LINE:COL: TEXT`, the text trimmed.
fn lake_messages(messages: &str, file: &str) -> Vec<(&'static str, String)> {
    // Each message's severity, position and text.
    let mut parsed: Vec<(&'static str, Option<(&str, &str)>, String)> = Vec::new();
    for line in messages.lines() {
        let header = (|| {
            let (position, rest) = line.split_once(": ")?;
            let start = position.split('-').next()?;
            let (l, c) = start.split_once(':')?;
            if !l.bytes().all(|b| b.is_ascii_digit()) || !c.bytes().all(|b| b.is_ascii_digit()) { return None; }
            let (severity, text) = rest.split_once(':')?;
            let severity = match severity.split('(').next()? { "info" => "info", "warning" => "warning", "error" => "error", _ => return None };
            Some((severity, (l, c), text.strip_prefix(' ').unwrap_or(text)))
        })();
        match (header, parsed.last_mut()) {
            (Some((severity, at, text)), _) => parsed.push((severity, Some(at), text.to_owned())),
            (None, Some((_, _, last))) => { last.push('\n'); last.push_str(line); }
            (None, None) => parsed.push(("info", None, line.to_owned())),
        }
    }
    parsed.into_iter().map(|(severity, at, text)| (severity, match at {
        Some((l, c)) => format!("{severity}: {file}:{l}:{c}: {}", text.trim()),
        None => text,
    })).collect()
}

/// The user cache's entries of `modules` (an import order of modules over the set `base`), each keyed by its source,
/// settings (`settings`) and its imports' artifacts, the set's or the entries' before it: none unless the cache has
/// every one; with `leap_only`, every one leap's own build ([`crate::build::user_cache::leap_built`]).
fn cached_artifacts(cache: &crate::build::user_cache::UserCache, base: &crate::build::deps::DependencySet,
    modules: &[&crate::build::plan::Module], settings: &std::collections::HashMap<String, Box<serde_json::value::RawValue>>,
    leap_only: bool) -> Option<Vec<(String, crate::build::user_cache::Entry)>>
{
    Some(cached_entries(cache, base, modules, settings, leap_only)?.into_iter().map(|(m, _, entry)| (m, entry)).collect())
}

/// [`cached_artifacts`], with each module's key in the user's cache.
fn cached_entries(cache: &crate::build::user_cache::UserCache, base: &crate::build::deps::DependencySet,
    modules: &[&crate::build::plan::Module], settings: &std::collections::HashMap<String, Box<serde_json::value::RawValue>>,
    leap_only: bool) -> Option<Vec<(String, crate::artifact::Hash, crate::build::user_cache::Entry)>>
{
    let entries = cached_prefix(cache, base, modules, settings, leap_only);
    (entries.len() == modules.len()).then_some(entries)
}

/// The user cache's entries of those of `modules` (an import order over the set `base`) it has with each import's
/// artifact the set's or an entry's before it ([`cached_entries`] of each): a module whose import it lacks, it lacks.
fn cached_prefix(cache: &crate::build::user_cache::UserCache, base: &crate::build::deps::DependencySet,
    modules: &[&crate::build::plan::Module], settings: &std::collections::HashMap<String, Box<serde_json::value::RawValue>>,
    leap_only: bool) -> Vec<(String, crate::artifact::Hash, crate::build::user_cache::Entry)>
{
    let key = base.toolchain_key();
    let mut hashes: rustc_hash::FxHashMap<&str, crate::artifact::Hash> =
        base.modules.iter().map(|m| (m.header.module.as_str(), m.hash)).collect();
    let mut entries = Vec::with_capacity(modules.len());
    for m in modules {
        let Some(imports) = m.imports.iter().map(|i| hashes.get(i.module.as_str()).copied()).collect::<Option<Vec<_>>>() else { continue };
        let Ok(source) = std::fs::read(&m.file) else { continue };
        let module_key = crate::build::user_cache::UserCache::key(&key, &m.name, &source, settings[&m.name].get(), &imports);
        let Some(entry) = cache.lookup(&module_key, &m.file) else { continue };
        if leap_only && !crate::build::user_cache::leap_built(cache, &entry) { continue; }
        hashes.insert(&m.name, entry.artifact);
        entries.push((m.name.clone(), module_key, entry));
    }
    entries
}

/// The build in `out` of modules the user's cache has (`cached_artifacts`): each one's artifact in its store, its
/// messages and its status row, as the build of a plan writes them for a module it takes from the cache.
fn cached_build(cache: &crate::build::user_cache::UserCache, out: &Path, hits: &[(String, crate::build::user_cache::Entry)]) {
    let store = out.join("artifacts");
    std::fs::create_dir_all(&store).unwrap_or_else(|e| fail(&format!("{}: {e}", store.display())));
    let mut status = String::new();
    for (m, entry) in hits {
        cache.fetch(&entry.artifact, &store);
        if !entry.messages.is_empty() {
            let file = out.join(format!("{m}.messages"));
            std::fs::write(&file, &entry.messages).unwrap_or_else(|e| fail(&format!("{}: {e}", file.display())));
        }
        let row = serde_json::json!({"module": m, "status": "built", "artifact": crate::artifact::hex(&entry.artifact),
            "cached": true, "onStandIns": false});
        status.push_str(&format!("{row}\n"));
    }
    let file = out.join("status.jsonl");
    std::fs::write(&file, status).unwrap_or_else(|e| fail(&format!("{}: {e}", file.display())));
}

/// The source of `LakeOptions`, the resolver of Lake workspaces (elab/lean-meta/LakeOptions.lean).
const LAKE_OPTIONS: &str = include_str!("../lean-meta/LakeOptions.lean");

/// The source of `LeapServer`, the LSP request adapter (elab/lean-meta/LeapServer.lean).
const LEAP_SERVER: &str = include_str!("../lean-meta/LeapServer.lean");

/// The reference index's entries of `plan`'s modules.
fn workspace_module_infos(plan: &Plan) -> Vec<crate::lsp::refs::WorkspaceModuleInfo> {
    plan.modules
        .iter()
        .map(|m| {
            let canon = m.file.canonicalize().unwrap_or_else(|_| m.file.clone());
            crate::lsp::refs::WorkspaceModuleInfo {
                name: m.name.clone(),
                uri: crate::lsp::protocol::path_to_uri(&canon),
                direct_imports: crate::lsp::refs::explicit_imports_from_plan(&m.imports),
            }
        })
        .collect()
}

/// The modules of the whole workspace of `file`, for the language server's reference index: the workspace's plan,
/// resolved into a file of its own, as a worker reads `plan.json` meanwhile. Empty outside a workspace or when it does
/// not resolve.
pub(crate) fn lsp_workspace_modules(file: &Path, workspace_dir: &Path, lake_mode: bool) -> Vec<crate::lsp::refs::WorkspaceModuleInfo> {
    let Ok(base) = try_toolchain_set() else { return Vec::new() };
    let Some(dir) = find_lake_workspace(file).or_else(|| if lake_mode { find_lake_workspace(workspace_dir) } else { None }) else {
        return Vec::new();
    };
    let dir = std::path::absolute(&dir).unwrap_or(dir);
    let Ok(prefix) = try_toolchain_prefix() else { return Vec::new() };
    let state = dir.join(".lake/leap");
    let path = state.join("plan-workspace.json");
    let ws = Workspace { dir, prefix, base, state, cached_plan: std::cell::Cell::new(false), plan_entry: Default::default() };
    try_workspace_plan_with_progress(&ws, &[], &path, &mut |_| {}).map_or_else(|_| Vec::new(), |plan| workspace_module_infos(&plan))
}

/// The cached dependency set of `LeapServer` built once over `base` (`~/.cache/leap/lsp-server/KEY`),
/// emitting a progress line when the one-time build is needed.
pub(crate) fn lsp_server_set_with_progress(base: &Path, on_progress: &mut dyn FnMut(&str)) -> PathBuf {
    let cached = program_set_cached(base, "lsp-server", LEAP_SERVER);
    crate::build::lsp_env::lsp_phase(if cached { "server set: cached check (hit)" } else { "server set: cached check (miss)" });
    if !cached {
        on_progress("Preparing language server runtime (one-time)...");
    }
    let on = ("LEAP_TOOLCHAIN", base.display().to_string());
    let r = program_set(base, "lsp-server", "LeapServer", LEAP_SERVER, &[on]);
    crate::build::lsp_env::lsp_phase("server set: program_set");
    r
}

thread_local! {
    /// The dependency sets this command has loaded, by directory ([`load_set`]).
    static LOADED_SETS: std::cell::RefCell<rustc_hash::FxHashMap<PathBuf, std::rc::Rc<crate::build::deps::DependencySet>>> = Default::default();
}

/// The dependency set in `dir`, loaded once by this command: the sets a command reads other than the workspace's own
/// (`.lake/leap/set`, which its build replaces), the toolchain's and those of `~/.cache/leap/sets`, are written once
/// and never rewritten.
fn load_set(dir: &Path) -> std::rc::Rc<crate::build::deps::DependencySet> {
    LOADED_SETS.with_borrow_mut(|loaded| loaded.entry(dir.to_path_buf())
        .or_insert_with(|| std::rc::Rc::new(crate::build::deps::DependencySet::load(dir))).clone())
}

/// Forget the sets [`load_set`] holds: a command that waits for a build process holds none of them meanwhile (a set
/// over Mathlib is a few hundred MiB), and loads a set again if it reads one after.
fn release_loaded_sets() {
    LOADED_SETS.with_borrow_mut(|loaded| loaded.clear());
}

/// The set of the resolver: the base set `base` and leap's build of `LakeOptions` over it ([`program_set`], the build with
/// the environment variables `env`).
fn resolver(base: &Path, env: &[(&str, String)]) -> PathBuf {
    program_set(base, "resolver", "LakeOptions", LAKE_OPTIONS, env)
}

/// The githash the resolver of the set `resolver` runs with (`LEAN_GITHASH`): `leap-KEY`, KEY the resolver's key. Lake's
/// configuration caches (`.lake/config/N/lakefile.olean`) carry it in their trace: the resolver imports only the caches
/// it wrote, and elaborates a lakefile whose cache another toolchain wrote, stock's included.
fn resolver_githash(resolver: &Path) -> String {
    format!("leap-{}", resolver.parent().and_then(Path::file_name).expect("the resolver's key").to_string_lossy())
}

/// The environment a run of `resolver` is given whatever its caller's, as the plan cache observes its runs
/// (`plan_cache::snapshot`): its githash ([`resolver_githash`]), which a build sets in its own environment and the
/// language server in the run's.
fn resolver_given(resolver: &Path) -> [(&'static str, String); 1] {
    [("LEAN_GITHASH", resolver_githash(resolver))]
}

/// The Lake options (`LakeOptions`' `options`, a JSON object by module) of the modules the file `targets` lists, in the
/// workspace `dir`, as a file build resolves its project's (`build::options`): run from leap's build of the resolver
/// over the toolchain set this process runs on (`LEAP_TOOLCHAIN`), or else the installed one ([`toolchain_set`]), on
/// that set (the builds' `LEAP_TOOLCHAIN`; a file build's process has threads, and starts them in no other
/// environment).
pub(crate) fn lake_options(dir: &Path, modules: &[&str]) -> serde_json::Map<String, serde_json::Value> {
    let toolchain = std::env::var_os("LEAP_TOOLCHAIN").map_or_else(toolchain_set, PathBuf::from);
    let on = ("LEAP_TOOLCHAIN", toolchain.display().to_string());
    let resolver = resolver(&toolchain, std::slice::from_ref(&on));
    let leap = std::env::current_exe().expect("this executable");
    let prefix = toolchain_prefix();
    let entry = crate::elab::lean_meta::cache_dir().join("options")
        .join(plan_cache::key(&resolver, &leap, dir, &prefix, &[]));
    let (mut rows, mut observed) = plan_cache::lookup_rows(&entry, &resolver_given(&resolver)).unwrap_or_default();
    let missing: Vec<&str> = modules.iter().copied().filter(|m| !rows.contains_key(*m)).collect();
    if !missing.is_empty() {
        let list = entry.with_extension(format!("modules{}", std::process::id()));
        std::fs::create_dir_all(entry.parent().expect("the options' directory")).expect("create the options' directory");
        std::fs::write(&list, missing.join("\n")).expect("write the modules to resolve");
        let args = [String::from("options"), list.display().to_string(), prefix.display().to_string()];
        let (code, run, output) = run_main(&resolver, "LakeOptions", &args, &leap, dir, &[on, ("LEAN_GITHASH", resolver_githash(&resolver))]);
        let _ = std::fs::remove_file(&list);
        if code != 0 { fail(&format!("Lake option resolution in {} failed: {}", dir.display(), String::from_utf8_lossy(&output))); }
        let resolved: serde_json::Map<String, serde_json::Value> = serde_json::from_slice(&output).expect("resolved Lake module options");
        rows.extend(resolved);
        if let Some(run) = run {
            plan_cache::merge(&mut observed, run);
            plan_cache::store_rows(&entry, &rows, &observed, &resolver_given(&resolver));
        }
    }
    modules.iter().map(|&m| (m.to_owned(), rows[m].clone())).collect()
}

/// `lake-options DIR MODULE...`: the Lake options of the MODULEs in the workspace DIR, as a file build resolves them
/// ([`lake_options`]), printed as a JSON object by module: a run of many file builds in one workspace resolves their
/// modules at once first.
pub fn lake_options_command(args: &[String]) -> i32 {
    let [dir, modules @ ..] = args else { fail("expected `lake-options DIR MODULE...`") };
    let dir = std::fs::canonicalize(dir).unwrap_or_else(|e| fail(&format!("{dir}: {e}")));
    let modules: Vec<&str> = modules.iter().map(String::as_str).collect();
    println!("{}", serde_json::Value::Object(lake_options(&dir, &modules)));
    0
}

/// `bundle-programs DIR`: build leap's built-in helper programs (`LakeOptions` resolver and `LeapServer` LSP adapter)
/// over the active toolchain set and copy their module artifacts and manifests into `DIR/<kind>/<key>/` for release
/// tarballs so first-run `leap build` and `lake serve` do not compile them from source.
pub fn bundle_programs_command(args: &[String]) -> i32 {
    let [out] = args else { fail("expected `bundle-programs DIR`") };
    let out = std::path::absolute(out).expect("bundle-programs output directory");
    let base = std::env::var_os("LEAP_TOOLCHAIN").map_or_else(toolchain_set, PathBuf::from);
    use_toolchain(&base);
    let base_set = load_set(&base);
    let on = ("LEAP_TOOLCHAIN", base.display().to_string());
    let programs = [
        ("resolver", "LakeOptions", LAKE_OPTIONS),
        ("lsp-server", "LeapServer", LEAP_SERVER),
    ];
    for (kind, module, source) in programs {
        let set_dir = program_set(&base, kind, module, source, std::slice::from_ref(&on));
        let built_set = crate::build::deps::DependencySet::load(&set_dir);
        let key = program_set_key(&base_set, source);
        let dest = out.join(kind).join(key);
        let store = dest.join("artifacts");
        std::fs::create_dir_all(&store)
            .unwrap_or_else(|e| fail(&format!("{}: {e}", store.display())));
        let mut modules = Vec::new();
        for m in &built_set.modules[base_set.modules.len()..] {
            let to = crate::artifact::path(&store, &m.hash);
            if let Some(parent) = to.parent() {
                std::fs::create_dir_all(parent)
                    .unwrap_or_else(|e| fail(&format!("{}: {e}", parent.display())));
            }
            std::fs::copy(&m.path, &to)
                .unwrap_or_else(|e| fail(&format!("{}: {e}", to.display())));
            modules.push((m.header.module.clone(), crate::artifact::hex(&m.hash)));
        }
        assert!(!modules.is_empty(), "bundle-programs built no modules for {module}");
        let manifest = BundledProgramManifest {
            format: crate::artifact::hex(&crate::artifact::toolchain()),
            modules,
        };
        let manifest_path = dest.join("built.json");
        std::fs::write(
            &manifest_path,
            serde_json::to_vec(&manifest).expect("serialize bundled program manifest"),
        )
        .unwrap_or_else(|e| fail(&format!("{}: {e}", manifest_path.display())));
    }
    0
}

/// The source of stock's elaboration-data exporter (bench/term-elab/TermElab.lean), whose `meta` mode writes what each
/// module gives its importers.
const TERM_ELAB: &str = include_str!("../../bench/term-elab/TermElab.lean");

/// `meta-export SET OUT MODULE... [-- MODULE...]`: `TermElab.lean meta OUT MODULE... [-- MODULE...]` run by leap over the
/// dependency set SET, from its artifacts: the elaboration data of the MODULEs' import closure (of the modules after
/// `--` if given) as Lean's `importModules` reads it from the modules SET has, in stock's metadata format. The
/// program's exit status.
pub fn meta_export(args: &[String]) -> i32 {
    let [set, out, rest @ ..] = args else { fail("expected `meta-export SET OUT MODULE... [-- MODULE...]`") };
    let set = std::fs::canonicalize(set).unwrap_or_else(|e| fail(&format!("{set}: {e}")));
    let out = std::path::absolute(out).expect("the export's directory");
    use_toolchain(&toolchain_set());
    let program = program_set(&set, "term-elab", "Leap.TermElab", TERM_ELAB, &[]);
    let mut run = vec![String::from("meta"), out.display().to_string()];
    run.extend(rest.iter().cloned());
    let leap = std::env::current_exe().expect("this executable");
    let (code, _, output) = run_main(&program, "Leap.TermElab", &run, &leap, &std::env::current_dir().expect("the current directory"), &[]);
    std::io::Write::write_all(&mut std::io::stdout(), &output).expect("print the exporter's output");
    code
}

fn program_set_key(base_set: &crate::build::deps::DependencySet, source: &str) -> String {
    let mut key = blake3::Hasher::new();
    key.update(&base_set.key());
    key.update(crate::build::deps::Layers::over(base_set).text().as_bytes());
    key.update(source.as_bytes());
    key.finalize().to_hex()[..32].to_owned()
}

fn program_set_dir(base: &Path, kind: &str, source: &str) -> (std::rc::Rc<crate::build::deps::DependencySet>, PathBuf) {
    let base_set = load_set(base);
    let key = program_set_key(&base_set, source);
    let dir = crate::elab::lean_meta::cache_dir().join(kind).join(key);
    (base_set, dir)
}

#[derive(serde::Serialize, serde::Deserialize)]
struct BundledProgramManifest {
    format: String,
    modules: Vec<(String, String)>,
}

fn bundled_program_built(bundled: &Path) -> Option<Vec<(String, crate::artifact::Hash)>> {
    let bytes = std::fs::read(bundled.join("built.json")).ok()?;
    let manifest: BundledProgramManifest = serde_json::from_slice(&bytes).ok()?;
    if manifest.format != crate::artifact::hex(&crate::artifact::toolchain()) || manifest.modules.is_empty() {
        return None;
    }
    let store = bundled.join("artifacts");
    let mut built = Vec::with_capacity(manifest.modules.len());
    for (module, hex) in manifest.modules {
        let hash = crate::artifact::of_hex(&hex).ok()?;
        if !crate::artifact::path(&store, &hash).is_file() {
            return None;
        }
        built.push((module, hash));
    }
    Some(built)
}

fn materialize_bundled_program(
    bundled: &Path,
    base: &Path,
    base_set: &crate::build::deps::DependencySet,
    dir: &Path,
) -> bool {
    let Some(built) = bundled_program_built(bundled) else {
        return false;
    };
    let work = dir.with_extension(format!("{}.tmp", std::process::id()));
    let _ = std::fs::remove_dir_all(&work);
    if std::fs::create_dir_all(&work).is_err() {
        return false;
    }
    crate::build::deps::DependencySet::write(
        &work.join("set"),
        base_set,
        &bundled.join("artifacts"),
        &built,
        &base.join("head.jsonl"),
        Some(crate::build::deps::Layers::over(base_set)),
    );
    if let Some(parent) = dir.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    if std::fs::rename(&work, dir).is_err() {
        let _ = std::fs::remove_dir_all(&work);
    }
    dir.join("set/modules.txt").is_file()
}

fn program_set_cached(base: &Path, kind: &str, source: &str) -> bool {
    let (base_set, dir) = program_set_dir(base, kind, source);
    if dir.join("set/modules.txt").is_file() {
        return true;
    }
    let key = program_set_key(&base_set, source);
    exe_root()
        .map(|root| root.join("programs").join(kind).join(key))
        .is_some_and(|bundled| bundled_program_built(&bundled).is_some())
}

/// The set of the base set `base` and leap's build of the program module `module`, of source `source`, over it, with the
/// environment variables `env` and no stock file (`LEAP_LEAN_PATH`): made once per base set and source, in
/// `~/.cache/leap/KIND/KEY`. When a release bundles the pre-built module artifact under `<root>/programs/KIND/KEY`,
/// materializes the set directly without elaborating from source.
fn program_set(base: &Path, kind: &str, module: &str, source: &str, env: &[(&str, String)]) -> PathBuf {
    let (base_set, dir) = program_set_dir(base, kind, source);
    if dir.join("set/modules.txt").is_file() { return dir.join("set"); }
    let key = program_set_key(&base_set, source);
    if let Some(root) = exe_root() {
        let bundled = root.join("programs").join(kind).join(key);
        if materialize_bundled_program(&bundled, base, &base_set, &dir) {
            return dir.join("set");
        }
    }
    // Built beside its place and renamed into it, so that a program's set exists only complete.
    let work = dir.with_extension(format!("{}.tmp", std::process::id()));
    let _ = std::fs::remove_dir_all(&work);
    std::fs::create_dir_all(&work).unwrap_or_else(|e| fail(&format!("{}: {e}", work.display())));
    let file = work.join(format!("{module}.lean"));
    std::fs::write(&file, source).expect("write the program's source");
    let (is_module, imports) = crate::build::plan::parse_imports(source)
        .unwrap_or_else(|(_, e)| fail(&format!("{module}'s header: {e}")));
    let imports: Vec<serde_json::Value> = imports.iter().map(|i| serde_json::json!({"module": i.module, "importAll": i.import_all,
        "isExported": i.is_exported, "isMeta": i.is_meta})).collect();
    let plan = serde_json::json!({"targets": [], "env": [], "natives": [], "modules": [{"name": module, "file": file, "package": null, "module": is_module,
        "imports": imports, "settings": [], "precompile": false}]});
    std::fs::write(work.join("plan.json"), plan.to_string()).expect("write the program's plan");
    let out = work.join("build");
    let mut build = Command::new(std::env::current_exe().expect("this executable"));
    own_build(&mut build);
    build.arg("build").arg("--plan").arg(work.join("plan.json")).arg(base).arg(&out).arg(module).envs(env.iter().map(|(k, v)| (k, v))).env_remove("LEAP_LEAN_PATH");
    quiet_build(build.stdin(Stdio::null()), &out, &work.join("build.log"), None);
    let built = built_modules(&out);
    if built.is_empty() {
        let messages = std::fs::read_to_string(out.join(format!("{module}.messages"))).unwrap_or_default();
        if !messages.trim().is_empty() {
            fail(&format!("leap's build of {module} failed (log: {}):\n{}", work.join("build.log").display(), messages.trim()));
        }
        fail_with_log(&format!("leap's build of {module} failed"), &work.join("build.log"));
    }
    crate::build::deps::DependencySet::write(&work.join("set"), &base_set, &out.join("artifacts"), &built, &base.join("head.jsonl"),
        Some(crate::build::deps::Layers::over(&base_set)));
    std::fs::create_dir_all(dir.parent().expect("the programs' directory")).expect("create the programs' directory");
    // A concurrent `leap` that made it first leaves its own.
    if std::fs::rename(&work, &dir).is_err() { let _ = std::fs::remove_dir_all(&work); }
    dir.join("set")
}

/// The build in `out` of the command `build` (`leap-elab build`), its output in `log`; it fails when the build did not
/// end (a module's failure is the build's status row, not its exit status).
/// The new bytes of a file another process writes, copied to standard output as they come ([`quiet_build`]).
struct Follow {
    path: PathBuf,
    offset: u64,
}

impl Follow {
    /// Copy what the file holds past what was copied: none while it does not exist yet.
    fn pump(&mut self) {
        use std::io::{Read, Seek, Write};
        let Ok(mut file) = std::fs::File::open(&self.path) else { return };
        if file.seek(std::io::SeekFrom::Start(self.offset)).is_err() { return; }
        let mut new = Vec::new();
        if file.read_to_end(&mut new).is_err() || new.is_empty() { return; }
        self.offset += new.len() as u64;
        let mut stdout = std::io::stdout().lock();
        stdout.write_all(&new).expect("print the program's output");
        stdout.flush().expect("print the program's output");
    }
}

fn quiet_build(build: &mut Command, out: &Path, log: &Path, mut follow: Option<Follow>) {
    check_received_signal();
    prepare_managed_child(build);
    // An internal helper build (`program_set`, `run_main`) can be invoked from inside an outer build
    // (for example `options::resolve` -> `lake_options` during a checkpointed dependency run); isolate it
    // from any outer build's lane/checkpoint/recovery variables so it never joins the outer build's store.
    for v in crate::build::recovery::LANE_VARIABLES { build.env_remove(v); }
    build.env("LEAP_BUILD_LANES", "1");
    let log_file = std::fs::File::create(log).unwrap_or_else(|e| fail(&format!("{}: {e}", log.display())));
    let mut child = build
        .stdout(log_file.try_clone().expect("the build's log"))
        .stderr(log_file)
        .spawn()
        .expect("run the build");
    let mut guard = ActiveChildGuard::arm(child.id());
    let status = loop {
        if RECEIVED_SIGNAL.load(std::sync::atomic::Ordering::Acquire) != 0 {
            #[cfg(unix)]
            if guard.pgid > 0 {
                unsafe { libc::kill(-guard.pgid, libc::SIGKILL); }
            }
            let _ = child.wait();
            guard.disarm();
            check_received_signal();
        }
        if let Some(f) = follow.as_mut() { f.pump(); }
        match child.try_wait().expect("wait for the build") {
            Some(status) => break status,
            None => std::thread::sleep(std::time::Duration::from_millis(25)),
        }
    };
    if let Some(f) = follow.as_mut() { f.pump(); }
    guard.disarm();
    check_received_signal();
    if !status.success() || !out.join("status.jsonl").is_file() {
        fail_with_log(&format!("the build ended with {status}"), log);
    }
}

/// The modules the build in `out` built, in build order, with their artifacts: those with an artifact, whose imports
/// have one too.
fn built_modules(out: &Path) -> Vec<(String, crate::artifact::Hash)> {
    std::fs::read_to_string(out.join("status.jsonl")).expect("the build's status").lines().filter_map(|l| {
        let row: serde_json::Value = serde_json::from_str(l).expect("a status row");
        let hash = crate::artifact::of_hex(row["artifact"].as_str()?).expect("an artifact hash");
        Some((row["module"].as_str().expect("a status row's module").to_owned(), hash))
    }).collect()
}

/// `cmd`, a build of leap's own that this process starts, as a build of its own: without the variables that make a
/// process a lane of a build (`recovery::LANE_VARIABLES`), which this process may have, as a lane or as a build over a
/// dependency run's checkpoint store, and which would make the started build join that build.
fn own_build(cmd: &mut Command) {
    for v in crate::build::recovery::LANE_VARIABLES { cmd.env_remove(v); }
}

/// Module `module`'s `main` run from the dependency set `set` with the arguments `args` in the directory `cwd`, as its
/// executable `app` runs (`IO.appPath`): the build of a module that imports `module` alone over `set` runs it
/// (`--run-main`), `module` from its artifact, with the environment variables `env` and no stock file
/// (`LEAP_LEAN_PATH`). Its exit status, what it observed outside its process when its `main` returned, and its output;
/// standard input is the program's.
pub fn run_main(set: &Path, module: &str, args: &[String], app: &Path, cwd: &Path, env: &[(&str, String)])
    -> (i32, Option<lean_rt::prims::io::Observed>, Vec<u8>)
{
    run_program(set, module, args, app, cwd, env, false)
}

/// [`run_main`] of a program the user runs (`lake update`, a script driver, `lean --run`): its output, standard
/// output and error both, printed to standard output as it writes it. Its exit status.
pub fn run_main_live(set: &Path, module: &str, args: &[String], app: &Path, cwd: &Path, env: &[(&str, String)]) -> i32 {
    run_program(set, module, args, app, cwd, env, true).0
}

/// [`run_main`]'s run, its output followed live when `live` ([`run_main_live`]).
fn run_program(set: &Path, module: &str, args: &[String], app: &Path, cwd: &Path, env: &[(&str, String)], live: bool)
    -> (i32, Option<lean_rt::prims::io::Observed>, Vec<u8>)
{
    let temp = TempDir::new("leap-run");
    let dir = temp.path();
    // The program's module, named apart from every workspace's (`Leap` names leap's own).
    let file = dir.join("RunMain.lean");
    std::fs::write(&file, format!("import {module}\n")).expect("write the run's module");
    // Lean's header of `import MODULE` (`HeaderSyntax.imports`): Init, Init for `meta`, then MODULE.
    let import = |m: &str, meta: bool| serde_json::json!({"module": m, "importAll": false, "isExported": true, "isMeta": meta});
    let plan = serde_json::json!({"targets": [], "env": [], "natives": [], "modules": [{"name": "Leap.RunMain", "file": file, "package": null, "module": false,
        "imports": [import("Init", false), import("Init", true), import(module, false)], "settings": [], "precompile": false}]});
    std::fs::write(dir.join("plan.json"), plan.to_string()).expect("write the run's plan");
    let out = dir.join("build");
    let mut build = Command::new(std::env::current_exe().expect("this executable"));
    own_build(&mut build);
    build.arg("build").arg("--plan").arg(dir.join("plan.json")).arg(set).arg(&out).arg("Leap.RunMain").arg("--app-path").arg(app)
        .arg("--run-main").args(args).envs(env.iter().map(|(k, v)| (k, v))).env_remove("LEAP_LEAN_PATH");
    let follow = live.then(|| Follow { path: out.join("Leap.RunMain.run"), offset: 0 });
    quiet_build(build.current_dir(cwd).stdin(Stdio::inherit()), &out, &dir.join("build.log"), follow);
    let row: serde_json::Value = serde_json::from_str(std::fs::read_to_string(out.join("status.jsonl")).expect("the run's status").trim())
        .expect("the run's status row");
    if row["status"] != "built" {
        fail_with_log(
            &format!("{module}: {}", row["reason"].as_str().unwrap_or("the program's module did not load")),
            &dir.join("build.log"),
        );
    }
    let (code, output) = program_exit(&out, "Leap.RunMain", &dir.join("build.log"));
    let observed = std::fs::read(out.join("Leap.RunMain.observed")).ok()
        .map(|o| serde_json::from_slice(&o).expect("the program's observations"));
    drop(temp);
    (code, observed, output)
}

/// The shared library of a library's link inputs, `objects` (its `moreLinkObjs` and its package's `extern_lib`s) and
/// `libraries` (its `moreLinkLibs`), linked by the system's C compiler as Lake links a library's shared library: kept
/// in the user cache by their contents.
/// Lean v4.35.0's C headers (`include/lean`), which leap's runtime objects and C API follow.
const LEAN_HEADERS: [(&str, &str); 6] = [
    ("lean.h", include_str!("../lean-sysroot/include/lean/lean.h")),
    ("config.h", include_str!("../lean-sysroot/include/lean/config.h")),
    ("mimalloc.h", include_str!("../lean-sysroot/include/lean/mimalloc.h")),
    ("version.h", include_str!("../lean-sysroot/include/lean/version.h")),
    ("lean_gmp.h", include_str!("../lean-sysroot/include/lean/lean_gmp.h")),
    ("lean_libuv.h", include_str!("../lean-sysroot/include/lean/lean_libuv.h")),
];

fn link_natives(objects: &[PathBuf], libraries: &[PathBuf]) -> PathBuf {
    let mut key = blake3::Hasher::new();
    for file in objects.iter().chain(libraries) {
        key.update(&std::fs::read(file).unwrap_or_else(|e| fail(&format!("{}: {e}", file.display()))));
        key.update(&[0]);
    }
    let lib = crate::elab::lean_meta::cache_dir().join("native/libraries").join(format!("{}.so", &key.finalize().to_hex()[..32]));
    if lib.is_file() { return lib; }
    std::fs::create_dir_all(lib.parent().expect("the libraries' directory")).unwrap_or_else(|e| fail(&format!("{}: {e}", lib.display())));
    // Linked beside its place and renamed into it, so that a library exists only complete. The inputs are one group: an
    // archive's members are taken for any input's undefined symbols, whatever their order (lean-cvc5 lists libcadical.a
    // before the libcvc5.a that needs it), as Lean's lld takes them.
    let tmp = lib.with_extension(format!("so.tmp{}", std::process::id()));
    let status = Command::new("cc").arg("-shared").arg("-o").arg(&tmp)
        .arg("-Wl,--start-group").args(objects).args(libraries).arg("-Wl,--end-group")
        .args(cxx_runtime(objects)).status().unwrap_or_else(|e| fail(&format!("cc: {e}")));
    if !status.success() { fail(&format!("linking the natives of {}: cc {status}", objects.iter().chain(libraries).map(|f| f.display().to_string()).collect::<Vec<_>>().join(" "))); }
    std::fs::rename(&tmp, &lib).unwrap_or_else(|e| fail(&format!("{}: {e}", lib.display())));
    lib
}

/// The C++ runtime that the C++ among `objects` needs, as the link's arguments, from their undefined symbols: libc++'s
/// (`-lc++ -lc++abi`, which cvc5's `ffi.o` built with `-stdlib=libc++` takes) for names in its `std::__1`, libstdc++'s
/// for other C++ runtime names, none for C. Stock's shared library has its libc++ from Lean's own; ours links the
/// system's, which comes in as the library's dependency.
fn cxx_runtime(objects: &[PathBuf]) -> Vec<&'static str> {
    let out = Command::new("nm").args(["-u", "--format=just-symbols"]).args(objects).stderr(Stdio::null()).output()
        .unwrap_or_else(|e| fail(&format!("nm: {e}")));
    let symbols = String::from_utf8_lossy(&out.stdout);
    if symbols.lines().any(|s| s.contains("St3__1")) {
        vec!["-lc++", "-lc++abi"]
    } else if symbols.lines().any(|s| s.starts_with("_ZNSt") || s.starts_with("_ZNKSt") || s.starts_with("__cxa_") || s.starts_with("__gxx_personality")) {
        vec!["-lstdc++"]
    } else {
        Vec::new()
    }
}

/// Entry point when invoked under the name `lean`:
/// - `lean --version` / `-v`: version string matching `vscode-lean4`'s `leanVersionRegex`
/// - `lean --help` / `-h`: usage summary (exit 0)
/// - `lean --print-prefix` / `--print-libdir`: toolchain directory queries
/// - `lean --server [ARGS...]`: LSP coordinator
/// - `lean --worker [ARGS...]`: LSP file worker
/// - `lean --run FILE [ARG…]`: builds and runs FILE over the base set (for Lake target helpers)
/// - `lean FILE`: elaborates FILE via leap
pub fn lean_main(args: &[String]) -> i32 {
    if let Some(pos) = args.iter().position(|a| a == "--server") {
        let mut rest = Vec::with_capacity(args.len() - 1);
        rest.extend_from_slice(&args[..pos]);
        rest.extend_from_slice(&args[pos + 1..]);
        return crate::lsp::serve(&rest, false);
    }
    if let Some(pos) = args.iter().position(|a| a == "--worker") {
        let mut rest = Vec::with_capacity(args.len() - 1);
        rest.extend_from_slice(&args[..pos]);
        rest.extend_from_slice(&args[pos + 1..]);
        return crate::lsp::worker(&rest);
    }
    if let [run, file, rest @ ..] = args
        && run == "--run"
    {
        let source = std::fs::read_to_string(file).unwrap_or_else(|e| fail(&format!("{file}: {e}")));
        let module = Path::new(file).file_stem().and_then(|s| s.to_str()).unwrap_or_else(|| fail(&format!("{file}: not a Lean file"))).to_string();
        let base = toolchain_set();
        use_toolchain(&base);
        let set = program_set(&base, "lean-run", &module, &source, &[]);
        let leap = std::env::current_exe().expect("this executable");
        return run_main_live(&set, &module, rest, &leap, &std::env::current_dir().expect("the current directory"), &[]);
    }
    if args.is_empty() || args.iter().any(|a| a == "--help" || a == "-h") {
        print_lean_shim_help();
        return 0;
    }
    if args.iter().any(|a| a == "--version" || a == "-v") {
        println!("Lean (version {LEAN_VERSION_TAG}, x86_64-unknown-linux-gnu, commit {LEAP_COMMIT}, leap)");
        return 0;
    }
    if args.iter().any(|a| a == "--print-prefix") {
        let prefix = exe_root().unwrap_or_else(|| std::env::current_dir().expect("cwd"));
        println!("{}", prefix.display());
        return 0;
    }
    if args.iter().any(|a| a == "--print-libdir") {
        let prefix = exe_root().unwrap_or_else(|| std::env::current_dir().expect("cwd"));
        println!("{}", prefix.join("lib/lean").display());
        return 0;
    }
    if let [file] = args
        && !file.starts_with('-')
    {
        let workspace = std::env::current_dir().expect("cwd");
        let opts = CliOptions::default();
        let cfg = BuildCfg::new(LogStream::Other, &opts);
        return run_leap_lean(&workspace, false, file, cfg);
    }
    fail("expected `--server`, `--version`, `--help`, `--print-prefix`, `--print-libdir`, `--run FILE [ARG…]`, or `FILE`")
}

/// The program's exit status and its output (`--run-main`'s OUT/ROOT.run-exit and OUT/ROOT.run).
fn program_exit(out: &Path, root: &str, log: &Path) -> (i32, Vec<u8>) {
    let output = std::fs::read(out.join(format!("{root}.run"))).unwrap_or_default();
    let code = std::fs::read_to_string(out.join(format!("{root}.run-exit"))).unwrap_or_default();
    let code = code.trim().parse().unwrap_or_else(|_| {
        // The runtime trapped (`trap: MESSAGE`), or the program did not run.
        let tail = std::fs::read_to_string(log)
            .ok()
            .map(|s| extract_log_tail(&s, 20))
            .unwrap_or_default();
        let reason = if code.is_empty() { "the program did not run" } else { code.trim() };
        if tail.is_empty() {
            eprintln!("error: {root}: {reason}");
        } else {
            eprintln!("error: {root}: {reason}\n{tail}");
        }
        1
    });
    if code >= 128 && output.is_empty() {
        if let Ok(text) = std::fs::read_to_string(log) {
            let tail = extract_log_tail(&text, 20);
            if !tail.is_empty() {
                eprintln!("error: {root}: terminated by signal {} (exit {code})\n{tail}", code - 128);
            }
        }
    }
    (code, output)
}

/// Resolved workspace and dependency-set inputs for one open LSP document.
pub(crate) struct LspWorkspaceSetup {
    pub toolchain_dir: PathBuf,
    pub set_dir: PathBuf,
    pub file_path: PathBuf,
    pub module_name: String,
    pub module_settings: Option<String>,
    pub natives: Vec<(String, String)>,
    pub precompiled: Vec<String>,
    pub src_search_path: String,
    /// Canonical `file://` URIs of workspace `.lean` files transitively imported by this document.
    pub import_closure: Vec<String>,
    /// Workspace modules from the Lake `Plan` (for module hierarchy of unopened workspace files).
    pub workspace_modules: Vec<crate::lsp::refs::WorkspaceModuleInfo>,
    pub startup_error: Option<String>,
}

fn default_lean_src_dirs() -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    let mut push_lean_src = |root: &Path| {
        let lean_src = root.join("src/lean");
        let lake_src = lean_src.join("lake");
        if lake_src.is_dir() && !dirs.contains(&lake_src) {
            dirs.push(lake_src);
        }
        if lean_src.is_dir() && !dirs.contains(&lean_src) {
            dirs.push(lean_src);
        }
    };
    if let Some(root) = exe_root() {
        push_lean_src(&root);
    }
    if let Ok(prefix) = try_toolchain_prefix() {
        push_lean_src(&prefix);
    }
    if let Ok(existing) = std::env::var("LEAN_SRC_PATH") {
        for p in std::env::split_paths(&existing) {
            if !p.as_os_str().is_empty() && !dirs.contains(&p) {
                dirs.push(p);
            }
        }
    }
    dirs
}

fn plan_src_search_path(plan: Option<&Plan>) -> String {
    let mut dirs: Vec<PathBuf> = Vec::new();
    let mut seen: rustc_hash::FxHashSet<PathBuf> = Default::default();
    if let Some(plan) = plan {
        for m in &plan.modules {
            let depth = m.name.split('.').count();
            let mut root = m.file.as_path();
            let mut ok = true;
            for _ in 0..depth {
                match root.parent() {
                    Some(p) => root = p,
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok && !root.as_os_str().is_empty() {
                let pb = root.to_path_buf();
                if seen.insert(pb.clone()) {
                    dirs.push(pb);
                }
            }
        }
    }
    for d in default_lean_src_dirs() {
        if seen.insert(d.clone()) {
            dirs.push(d);
        }
    }
    std::env::join_paths(dirs)
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default()
}

fn try_toolchain_prefix() -> Result<PathBuf, String> {
    let name = toolchain_name();
    let elan = std::env::var_os("ELAN_HOME")
        .map_or_else(|| PathBuf::from(std::env::var_os("HOME").unwrap_or_default()).join(".elan"), PathBuf::from);
    let prefix = elan.join("toolchains").join(&name);
    if prefix.is_dir() {
        return Ok(prefix);
    }
    if let Some(root) = exe_root() {
        let bundled = root.join("elan/toolchains").join(&name);
        if bundled.is_dir() {
            return Ok(bundled);
        }
    }
    Err(format!("toolchain {TOOLCHAIN} is not installed at {}", prefix.display()))
}

pub(crate) fn try_toolchain_set() -> Result<PathBuf, String> {
    if let Some(env_set) = std::env::var_os("LEAP_TOOLCHAIN").map(PathBuf::from)
        && env_set.join("modules.txt").is_file()
    {
        let set = std::fs::canonicalize(&env_set).map_err(|e| format!("{}: {e}", env_set.display()))?;
        crate::build::deps::toolchain_programs(&set)?;
        return Ok(set);
    }
    if let Some(root) = exe_root() {
        let bundled = root.join("toolchain");
        if bundled.join("modules.txt").is_file() {
            let set = std::fs::canonicalize(&bundled).map_err(|e| format!("{}: {e}", bundled.display()))?;
            crate::build::deps::toolchain_programs(&set)?;
            return Ok(set);
        }
    }
    let base = crate::elab::lean_meta::cache_dir().join("toolchains").join(toolchain_name());
    if !base.join("modules.txt").is_file() {
        return Err(format!("no base dependency set for {TOOLCHAIN} at {}", base.display()));
    }
    let set = std::fs::canonicalize(&base).map_err(|e| format!("{}: {e}", base.display()))?;
    crate::build::deps::toolchain_programs(&set)?;
    Ok(set)
}

fn find_lake_workspace(start: &Path) -> Option<PathBuf> {
    let mut cur = if start.is_dir() { start.to_path_buf() } else { start.parent()?.to_path_buf() };
    loop {
        if cur.join("lakefile.lean").is_file() || cur.join("lakefile.toml").is_file() {
            return Some(cur);
        }
        if !cur.pop() {
            return None;
        }
    }
}

fn valid_set_modules(dir: &Path) -> Option<rustc_hash::FxHashSet<String>> {
    let format = std::fs::read_to_string(dir.join("format")).ok()?;
    if format.trim() != crate::artifact::hex(&crate::artifact::toolchain()) {
        return None;
    }
    let manifest = std::fs::read_to_string(dir.join("modules.txt")).ok()?;
    Some(
        manifest
            .lines()
            .filter_map(|l| l.split_once(' ').map(|(m, _)| m.to_owned()))
            .collect(),
    )
}

fn standalone_module_name(file_path: &Path) -> String {
    match file_path
        .file_stem()
        .and_then(|s| s.to_str())
        .filter(|s| !s.is_empty() && s.chars().all(|c| c.is_alphanumeric() || c == '_'))
    {
        Some(s) if matches!(s, "Init" | "Std" | "Lean" | "Lake") => format!("_standalone_{s}"),
        Some(s) => s.to_owned(),
        None => "_untitled".to_owned(),
    }
}

fn try_workspace_plan_with_progress(
    ws: &Workspace,
    targets: &[String],
    path: &Path,
    on_progress: &mut dyn FnMut(&str),
) -> Result<Plan, String> {
    let _ = std::fs::remove_file(path);
    let leap = std::env::current_exe().map_err(|e| e.to_string())?;
    let on = ("LEAP_TOOLCHAIN", ws.base.display().to_string());
    if !program_set_cached(&ws.base, "resolver", LAKE_OPTIONS) {
        on_progress("Preparing workspace resolver (one-time)...");
    }
    let resolver = resolver(&ws.base, std::slice::from_ref(&on));
    crate::build::lsp_env::lsp_phase("plan: resolver program set");
    let githash = resolver_githash(&resolver);
    let entry = ws
        .state
        .join("plans")
        .join(plan_cache::key(&resolver, &leap, &ws.dir, &ws.prefix, targets));
    if let Some(plan) = plan_cache::lookup(&entry, path, &resolver_given(&resolver)) {
        crate::build::lsp_env::lsp_phase("plan: cache hit");
        return Ok(plan);
    }
    crate::build::lsp_env::lsp_phase("plan: cache miss");
    on_progress("Resolving workspace...");
    let mut args = vec![
        String::from("plan"),
        path.display().to_string(),
        ws.prefix.display().to_string(),
        ws.kept().display().to_string(),
    ];
    args.extend(targets.iter().cloned());
    let (code, observed, output) = run_main(
        &resolver,
        "LakeOptions",
        &args,
        &leap,
        &ws.dir,
        &[on, ("LEAN_GITHASH", githash)],
    );
    if !output.is_empty() && std::env::var_os("LEAP_VERBOSE").is_some() {
        let _ = std::io::Write::write_all(&mut std::io::stderr(), &output);
    }
    if code != 0 {
        return Err(format!(
            "Lake workspace resolution failed in {}: {}",
            ws.dir.display(),
            format_resolver_output(&output).trim()
        ));
    }
    let plan = Plan::load(&path);
    if let Some(observed) = observed {
        let _ = std::fs::create_dir_all(entry.parent().expect("plans dir"));
        plan_cache::store(&entry, path, &plan, &observed, &resolver_given(&resolver));
    }
    Ok(plan)
}

/// Run a child `leap build --no-ansi` for LSP dependencies, streaming stdout/stderr lines to
/// `on_progress` as they arrive and killing the child process group if `is_cancelled()` fires.
fn run_lsp_dep_build(
    cmd: &mut Command,
    on_progress: &mut dyn FnMut(&str),
    is_cancelled: &dyn Fn() -> bool,
) -> Result<(), String> {
    use std::io::{BufRead, BufReader};
    use std::sync::mpsc;

    prepare_managed_child(cmd);
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("Failed to invoke dependency build: {e}"))?;
    let pgid = child.id() as i32;
    let stdout = child.stdout.take();
    let stderr = child.stderr.take();
    let (tx, rx) = mpsc::channel::<(bool, String)>();

    let spawn_reader = |stream: Option<Box<dyn std::io::Read + Send>>, is_err: bool, tx: mpsc::Sender<(bool, String)>| {
        stream.map(|s| {
            std::thread::spawn(move || {
                let mut reader = BufReader::new(s);
                let mut line = String::new();
                while reader.read_line(&mut line).unwrap_or(0) > 0 {
                    if tx.send((is_err, std::mem::take(&mut line))).is_err() {
                        break;
                    }
                }
            })
        })
    };
    let h_out = spawn_reader(stdout.map(|s| Box::new(s) as Box<dyn std::io::Read + Send>), false, tx.clone());
    let h_err = spawn_reader(stderr.map(|s| Box::new(s) as Box<dyn std::io::Read + Send>), true, tx);

    let mut out_buf = String::new();
    let mut err_buf = String::new();
    let mut cancelled = false;
    loop {
        if is_cancelled() {
            cancelled = true;
            #[cfg(unix)]
            if pgid > 0 {
                unsafe { libc::kill(-pgid, libc::SIGKILL); }
            }
            let _ = child.kill();
            break;
        }
        match rx.recv_timeout(std::time::Duration::from_millis(25)) {
            Ok((is_err, line)) => {
                if is_err {
                    err_buf.push_str(&line);
                } else {
                    out_buf.push_str(&line);
                }
                let trimmed = line.trim();
                if !trimmed.is_empty() {
                    on_progress(trimmed);
                }
            }
            Err(mpsc::RecvTimeoutError::Timeout) => {}
            Err(mpsc::RecvTimeoutError::Disconnected) => break,
        }
    }
    let status = child.wait().map_err(|e| format!("Failed to wait for dependency build: {e}"))?;
    if let Some(h) = h_out { let _ = h.join(); }
    if let Some(h) = h_err { let _ = h.join(); }
    if cancelled {
        return Ok(());
    }
    if !status.success() {
        if std::env::var_os("LEAP_VERBOSE").is_some() {
            let _ = std::io::Write::write_all(&mut std::io::stderr(), out_buf.as_bytes());
            let _ = std::io::Write::write_all(&mut std::io::stderr(), err_buf.as_bytes());
        }
        let detail = if !err_buf.trim().is_empty() {
            err_buf.trim().to_owned()
        } else if !out_buf.trim().is_empty() {
            out_buf.trim().to_owned()
        } else {
            format!("dependency build exited with {status}")
        };
        return Err(format!("Failed to build dependencies:\n{detail}"));
    }
    Ok(())
}

/// Return `true` when `.lake/leap/set` already holds up-to-date artifacts for every module in
/// `visited` (the transitive workspace import closure of an open LSP file) matching the current
/// dependency set and `UserCache` entries for their sources, settings, and imports.
fn ws_imports_up_to_date(
    ws: &Workspace,
    plan: &Plan,
    visited: &rustc_hash::FxHashSet<String>,
) -> bool {
    if !plan.natives.is_empty() && !ws.state.join("natives.json").is_file() {
        return false;
    }
    let ws_set_dir = ws.set();
    let Ok(format) = std::fs::read_to_string(ws_set_dir.join("format")) else {
        return false;
    };
    if format.trim() != crate::artifact::hex(&crate::artifact::toolchain()) {
        return false;
    }
    let Ok(manifest) = std::fs::read_to_string(ws_set_dir.join("modules.txt")) else {
        return false;
    };
    let mut ws_entries: Vec<(&str, crate::artifact::Hash)> = Vec::new();
    for line in manifest.lines() {
        let Some((module, hex)) = line.split_once(' ') else {
            return false;
        };
        let Ok(hash) = crate::artifact::of_hex(hex) else {
            return false;
        };
        ws_entries.push((module, hash));
    }
    let base_dir = if plan.dependencies().is_empty() {
        ws.base.clone()
    } else {
        match ws.dependency_set(plan, false) {
            Some(dir) => dir,
            None => return false,
        }
    };
    let base_set = load_set(&base_dir);
    let n = base_set.modules.len();
    if ws_entries.len() < n
        || ws_entries[..n]
            .iter()
            .zip(&base_set.modules)
            .any(|((name, hash), b)| *name != b.header.module || *hash != b.hash)
    {
        return false;
    }
    let ws_hashes: rustc_hash::FxHashMap<&str, crate::artifact::Hash> =
        ws_entries.into_iter().collect();
    let store = ws_set_dir.join("artifacts");
    for m in visited {
        let Some(hash) = ws_hashes.get(m.as_str()) else {
            return false;
        };
        if !crate::artifact::path(&store, hash).is_file() {
            return false;
        }
    }
    let base_names: rustc_hash::FxHashSet<&str> = base_set.names().collect();
    let needed_own: Vec<&crate::build::plan::Module> = plan
        .modules
        .iter()
        .filter(|m| visited.contains(&m.name) && !base_names.contains(m.name.as_str()))
        .collect();
    if needed_own.is_empty() {
        return true;
    }
    let cache = crate::build::user_cache::UserCache::open();
    let settings = plan.settings();
    let Some(hits) = cached_artifacts(&cache, &base_set, &needed_own, &settings, false) else {
        return false;
    };
    hits.iter()
        .all(|(name, entry)| ws_hashes.get(name.as_str()) == Some(&entry.artifact))
}

fn has_any_cached_artifact(
    cache: &crate::build::user_cache::UserCache,
    base: &crate::build::deps::DependencySet,
    modules: &[&crate::build::plan::Module],
    settings: &std::collections::HashMap<String, Box<serde_json::value::RawValue>>,
) -> bool {
    let key = base.toolchain_key();
    let mut hashes: rustc_hash::FxHashMap<&str, crate::artifact::Hash> =
        base.modules.iter().map(|m| (m.header.module.as_str(), m.hash)).collect();
    for m in modules {
        let Ok(source) = std::fs::read(&m.file) else { continue };
        let Some(imports) = m.imports.iter().map(|i| hashes.get(i.module.as_str()).copied()).collect::<Option<Vec<_>>>() else {
            continue;
        };
        let module_key = crate::build::user_cache::UserCache::key(&key, &m.name, &source, settings[&m.name].get(), &imports);
        if let Some(entry) = cache.lookup(&module_key, &m.file) {
            hashes.insert(&m.name, entry.artifact);
            return true;
        }
    }
    false
}

fn ws_has_any_cached_import(
    ws: &Workspace,
    plan: &Plan,
    visited: &rustc_hash::FxHashSet<String>,
) -> bool {
    let base_dir = if plan.dependencies().is_empty() {
        ws.base.clone()
    } else if let Some(dir) = ws.dependency_set(plan, false) {
        dir
    } else {
        let base_set = load_set(&ws.base);
        let deps: Vec<&crate::build::plan::Module> = plan.modules.iter().filter(|m| m.package != plan.root).collect();
        let cache = crate::build::user_cache::UserCache::open();
        return has_any_cached_artifact(&cache, &base_set, &deps, &plan.settings());
    };
    let base_set = load_set(&base_dir);
    let base_names: rustc_hash::FxHashSet<&str> = base_set.names().collect();
    let needed_own: Vec<&crate::build::plan::Module> = plan
        .modules
        .iter()
        .filter(|m| visited.contains(&m.name) && !base_names.contains(m.name.as_str()))
        .collect();
    if needed_own.is_empty() {
        return true;
    }
    let cache = crate::build::user_cache::UserCache::open();
    has_any_cached_artifact(&cache, &base_set, &needed_own, &plan.settings())
}

/// Resolve dependency set, module name, Lake module settings, and natives for an open LSP document,
/// streaming setup/build progress lines to `on_progress`.
/// Never exits the process; returns any fatal setup error inside `LspWorkspaceSetup::startup_error`.
pub(crate) fn resolve_lsp_document_with_progress(
    uri: &str,
    text: &str,
    workspace_dir: &Path,
    lake_mode: bool,
    build_mode: crate::lsp::protocol::DependencyBuildMode,
    on_progress: &mut dyn FnMut(&str),
    is_cancelled: &dyn Fn() -> bool,
) -> LspWorkspaceSetup {
    let file_path = crate::lsp::protocol::uri_to_path(uri)
        .unwrap_or_else(|| workspace_dir.join("_untitled.lean"));
    let base_toolchain = match try_toolchain_set() {
        Ok(p) => p,
        Err(err) => {
            return LspWorkspaceSetup {
                toolchain_dir: PathBuf::new(),
                set_dir: PathBuf::new(),
                module_name: standalone_module_name(&file_path),
                file_path,
                module_settings: None,
                natives: Vec::new(),
                precompiled: Vec::new(),
                src_search_path: plan_src_search_path(None),
                import_closure: Vec::new(),
                workspace_modules: Vec::new(),
                startup_error: Some(err),
            };
        }
    };

    let ws_root = find_lake_workspace(&file_path)
        .or_else(|| if lake_mode { find_lake_workspace(workspace_dir) } else { None });
    let Some(ws_dir) = ws_root else {
        return LspWorkspaceSetup {
            toolchain_dir: base_toolchain.clone(),
            set_dir: base_toolchain,
            module_name: standalone_module_name(&file_path),
            file_path,
            module_settings: None,
            natives: Vec::new(),
            precompiled: Vec::new(),
            src_search_path: plan_src_search_path(None),
            import_closure: Vec::new(),
            workspace_modules: Vec::new(),
            startup_error: None,
        };
    };

    let ws_dir = std::path::absolute(&ws_dir).unwrap_or(ws_dir);
    let prefix = match try_toolchain_prefix() {
        Ok(p) => p,
        Err(err) => {
            return LspWorkspaceSetup {
                toolchain_dir: base_toolchain.clone(),
                set_dir: base_toolchain,
                module_name: standalone_module_name(&file_path),
                file_path,
                module_settings: None,
                natives: Vec::new(),
                precompiled: Vec::new(),
                src_search_path: plan_src_search_path(None),
                import_closure: Vec::new(),
                workspace_modules: Vec::new(),
                startup_error: Some(err),
            };
        }
    };
    let state = ws_dir.join(".lake/leap");
    if let Err(e) = std::fs::create_dir_all(&state) {
        return LspWorkspaceSetup {
            toolchain_dir: base_toolchain.clone(),
            set_dir: base_toolchain,
            module_name: standalone_module_name(&file_path),
            file_path,
            module_settings: None,
            natives: Vec::new(),
            precompiled: Vec::new(),
            src_search_path: plan_src_search_path(None),
            import_closure: Vec::new(),
            workspace_modules: Vec::new(),
            startup_error: Some(format!("{}: {e}", state.display())),
        };
    }
    let ws = Workspace {
        dir: ws_dir.clone(), prefix, base: base_toolchain.clone(), state, cached_plan: std::cell::Cell::new(false), plan_entry: Default::default(),
    };

    let rel_mod = file_path
        .strip_prefix(&ws.dir)
        .ok()
        .map(module_of)
        .filter(|m| !m.is_empty());
    crate::build::lsp_env::lsp_phase("setup: toolchain and workspace");
    // The open file's own closure first: the build of its imports resolved that plan, and resolving it is cheaper than
    // the whole workspace's, which the watchdog resolves meanwhile for the reference index (`lsp_workspace_modules`).
    let plan_file = ws.state.join("plan.json");
    let file_canon = file_path.canonicalize().unwrap_or_else(|_| file_path.clone());
    let targeted = rel_mod
        .as_ref()
        .and_then(|m| try_workspace_plan_with_progress(&ws, std::slice::from_ref(m), &plan_file, on_progress).ok())
        .filter(|p| p.modules.iter().any(|m| m.file.canonicalize().unwrap_or_else(|_| m.file.clone()) == file_canon));
    let plan = match targeted.map(Ok).unwrap_or_else(|| try_workspace_plan_with_progress(&ws, &[], &plan_file, on_progress)) {
        Ok(p) => p,
        Err(err) => {
            return LspWorkspaceSetup {
                toolchain_dir: base_toolchain.clone(),
                set_dir: base_toolchain,
                module_name: rel_mod.unwrap_or_else(|| standalone_module_name(&file_path)),
                file_path,
                module_settings: None,
                natives: Vec::new(),
                precompiled: Vec::new(),
                src_search_path: plan_src_search_path(None),
                import_closure: Vec::new(),
                workspace_modules: Vec::new(),
                startup_error: Some(err),
            };
        }
    };

    crate::build::lsp_env::lsp_phase("setup: workspace plan");
    let file_canon = file_path.canonicalize().unwrap_or_else(|_| file_path.clone());
    let settings_map = plan.settings();
    let plan_mod = plan.modules.iter().find(|m| {
        m.file.canonicalize().unwrap_or_else(|_| m.file.clone()) == file_canon
    });
    let module_name = plan_mod
        .map(|m| m.name.clone())
        .or(rel_mod)
        .unwrap_or_else(|| standalone_module_name(&file_path));
    let module_settings = settings_map
        .get(&module_name)
        .map(|raw| raw.get().to_owned());
    let precompiled: Vec<String> = plan
        .modules
        .iter()
        .filter(|m| m.precompile)
        .map(|m| m.name.clone())
        .collect();

    // Parse buffer imports to determine which workspace imports must be present in the set.
    let base_modules = valid_set_modules(&base_toolchain).unwrap_or_default();
    let plan_by_name: rustc_hash::FxHashMap<&str, &crate::build::plan::Module> =
        plan.modules.iter().map(|m| (m.name.as_str(), m)).collect();
    let needed_ws_imports: Vec<String> = match crate::build::plan::parse_imports(text) {
        Ok((_, imports)) => imports
            .into_iter()
            .map(|i| i.module)
            .filter(|m| !base_modules.contains(m) && plan_by_name.contains_key(m.as_str()))
            .collect(),
        Err(_) => Vec::new(),
    };

    // Compute transitive workspace import closure as canonical `file://` URIs for stale-dependency tracking.
    let mut import_closure = Vec::new();
    let mut visited: rustc_hash::FxHashSet<String> = Default::default();
    let mut queue: std::collections::VecDeque<String> = needed_ws_imports.iter().cloned().collect();
    while let Some(mod_name) = queue.pop_front() {
        if !visited.insert(mod_name.clone()) {
            continue;
        }
        if let Some(pm) = plan_by_name.get(mod_name.as_str()) {
            let dep_canon = pm.file.canonicalize().unwrap_or_else(|_| pm.file.clone());
            import_closure.push(crate::lsp::protocol::path_to_uri(&dep_canon));
            for imp in &pm.imports {
                if !base_modules.contains(&imp.module) && plan_by_name.contains_key(imp.module.as_str()) {
                    queue.push_back(imp.module.clone());
                }
            }
        }
    }

    crate::build::lsp_env::lsp_phase("setup: import closure");
    let ws_set = ws.set();
    let mut dep_build_error: Option<String> = None;
    let set_dir = if needed_ws_imports.is_empty() {
        base_toolchain
    } else {
        let up_to_date = ws_imports_up_to_date(&ws, &plan, &visited);
        if !up_to_date {
            let never = matches!(build_mode, crate::lsp::protocol::DependencyBuildMode::Never);
            let run_olean_only = never
                && (ws.has_lake_build() || ws_has_any_cached_import(&ws, &plan, &visited));
            if !never || run_olean_only {
                on_progress(if run_olean_only {
                    "Loading prebuilt dependencies..."
                } else {
                    "Building dependencies..."
                });
                // Build (or, under `never`, only convert/restore existing stock `.olean`s and cached
                // artifacts for) ONLY the imported modules (never the open file itself) via a child
                // `leap` build so any failure cannot abort the worker process and progress streams live.
                let mut cmd = Command::new(std::env::current_exe().expect("current exe"));
                own_build(&mut cmd);
                cmd.arg("-d")
                    .arg(&ws.dir)
                    .arg("build")
                    .arg("--no-ansi");
                if run_olean_only {
                    cmd.arg("--olean-only");
                }
                cmd.args(&needed_ws_imports)
                    .env("LEAP_TOOLCHAIN", &ws.base)
                    .env_remove("LEAP_LEAN_PATH")
                    .stdin(Stdio::null())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::piped());
                // Use argv[0] = "leap" so `cli::main` handles `-d DIR build MODULES...`.
                #[cfg(unix)]
                {
                    use std::os::unix::process::CommandExt;
                    cmd.arg0("leap");
                }
                if let Err(err) = run_lsp_dep_build(&mut cmd, on_progress, is_cancelled)
                    && !run_olean_only
                {
                    dep_build_error = Some(err);
                }
            }
        }
        if valid_set_modules(&ws_set).is_some() {
            ws_set
        } else if let Some(dep_set) = ws.dependency_set(&plan, false) {
            dep_set
        } else {
            base_toolchain
        }
    };

    crate::build::lsp_env::lsp_phase("setup: dependency set");
    let plan_path = ws.state.join("plan.json");
    let natives: Vec<(String, String)> = if ws.state.join("natives.json").is_file() {
        plan.native_files(&plan_path)
            .into_iter()
            .map(|(m, p)| (m, p.display().to_string()))
            .collect()
    } else {
        Vec::new()
    };

    crate::build::lsp_env::lsp_phase("setup: natives");
    let src_search_path = plan_src_search_path(Some(&plan));
    let workspace_modules = workspace_module_infos(&plan);
    LspWorkspaceSetup {
        toolchain_dir: ws.base,
        set_dir,
        file_path,
        module_name,
        module_settings,
        natives,
        precompiled,
        src_search_path,
        import_closure,
        workspace_modules,
        startup_error: dep_build_error,
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn lake_messages() {
        let messages = "8:10-8:18: error(lean.unknownIdentifier): Unknown constant `Foo.test`\n9:0: info: f 10\n  (g 10) : Nat\n\
            5:0: warning: \n'M' has been deprecated: please replace this import by\n\n\n";
        assert_eq!(super::lake_messages(messages, "A/B.lean"), [
            ("error", "error: A/B.lean:8:10: Unknown constant `Foo.test`".to_owned()),
            ("info", "info: A/B.lean:9:0: f 10\n  (g 10) : Nat".to_owned()),
            ("warning", "warning: A/B.lean:5:0: 'M' has been deprecated: please replace this import by".to_owned()),
        ]);
    }

    #[test]
    fn module_of() {
        assert_eq!(super::module_of(std::path::Path::new("./Frontend/Main.lean")), "Frontend.Main");
    }

    #[test]
    fn leap_version_line_format() {
        let line = super::leap_version_line();
        let format_short = &crate::artifact::hex(&crate::artifact::toolchain())[..8];
        let expected = format!(
            "leap {} ({}, Lean {}, artifact format {})",
            super::LEAP_VERSION,
            super::LEAP_COMMIT,
            super::LEAN_VERSION,
            format_short,
        );
        assert_eq!(line, expected);
        assert!(line.starts_with("leap "));
        assert!(line.contains(&format!(", Lean {}, artifact format ", super::LEAN_VERSION)));
    }

    #[test]
    fn extract_log_tail_prefers_panic_line() {
        let mut lines: Vec<String> = (0..10).map(|i| format!("startup line {i}")).collect();
        lines.push("thread 'main' panicked at src/foo.rs:42:10:".into());
        lines.push("boom: assertion failed".into());
        for i in 0..30 {
            lines.push(format!("  {i}: frame_{i}"));
        }
        let log = lines.join("\n");
        let tail = super::extract_log_tail(&log, 10);
        assert!(tail.starts_with("thread 'main' panicked at src/foo.rs:42:10:\nboom: assertion failed"));
        assert_eq!(tail.lines().count(), 10);

        let plain = "line 1\n\nline 2\nline 3\nline 4\n";
        assert_eq!(super::extract_log_tail(plain, 2), "line 3\nline 4");
    }


    #[test]
    fn parse_cli_options_lake_compat() {
        let s = |v: &[&str]| v.iter().map(|x| (*x).to_owned()).collect::<Vec<_>>();

        // Leading and trailing options across `build` (matching Lake's CLI).
        let args = s(&["-v", "-d", "/tmp/ws", "build", "--wfail", "-j", "4", "-R", "--no-cache", "Foo", "Bar"]);
        let mut opts = super::CliOptions::default();
        let mut i = 0;
        opts.parse_leading(&args, &mut i).unwrap();
        assert_eq!(args[i], "build");
        i += 1;
        let (targets, extra) = opts.parse_all(&args, &mut i).unwrap();
        assert_eq!(targets, s(&["Foo", "Bar"]));
        assert!(extra.is_empty());
        assert_eq!(opts.dir, Some(std::path::PathBuf::from("/tmp/ws")));
        assert_eq!(opts.verbosity, super::Verbosity::Verbose);
        assert_eq!(opts.out_level(), super::LogLevel::Trace);
        assert_eq!(opts.fail_level, super::LogLevel::Warning);
        assert_eq!(opts.jobs, Some(4));
        assert!(opts.reconfigure);
        assert!(opts.no_cache);

        // `-q`, `--log-level`, `--fail-level`, `--iofail`, `-jN`, `-dDIR`, and benign Lake compat flags.
        let args = s(&["-q", "--log-level=error", "--iofail", "-j8", "-d/opt/proj", "--offline", "--allow-empty", "--no-ansi", "--rehash", "Foo"]);
        let mut opts = super::CliOptions::default();
        let mut i = 0;
        let (targets, _) = opts.parse_all(&args, &mut i).unwrap();
        assert_eq!(targets, s(&["Foo"]));
        assert_eq!(opts.dir, Some(std::path::PathBuf::from("/opt/proj")));
        assert_eq!(opts.verbosity, super::Verbosity::Quiet);
        assert_eq!(opts.out_level(), super::LogLevel::Error);
        assert_eq!(opts.fail_level, super::LogLevel::Info);
        assert_eq!(opts.jobs, Some(8));
        assert!(opts.offline);

        // `--fail-level=trace` and `--try-cache` override earlier settings.
        let args = s(&["--no-cache", "--try-cache", "--fail-level", "trace", "--dir=/a/b"]);
        let mut opts = super::CliOptions::default();
        let mut i = 0;
        opts.parse_all(&args, &mut i).unwrap();
        assert!(!opts.no_cache);
        assert_eq!(opts.fail_level, super::LogLevel::Trace);
        assert_eq!(opts.dir, Some(std::path::PathBuf::from("/a/b")));

        // `exe` leading options stop at NAME so flags after NAME go to the executable untouched.
        let args = s(&["-q", "exe", "-R", "mytool", "--help", "-v", "--bogus"]);
        let mut opts = super::CliOptions::default();
        let mut i = 0;
        opts.parse_leading(&args, &mut i).unwrap();
        assert_eq!(args[i], "exe");
        i += 1;
        opts.parse_leading(&args, &mut i).unwrap();
        assert_eq!(args[i], "mytool");
        assert_eq!(&args[i + 1..], &s(&["--help", "-v", "--bogus"]));
        assert!(!opts.wants_help);
        assert_eq!(opts.verbosity, super::Verbosity::Quiet);
        assert!(opts.reconfigure);

        // `--` stops option parsing and preserves remaining args in `after_dd`.
        let args = s(&["-d", "/tmp", "--", "--stdio", "-x"]);
        let mut opts = super::CliOptions::default();
        let mut i = 0;
        let (pos, after_dd) = opts.parse_all(&args, &mut i).unwrap();
        assert!(pos.is_empty());
        assert_eq!(after_dd, s(&["--stdio", "-x"]));

        // Truly unknown flags and invalid option values still fail.
        for bad in [
            &["--bogus"][..],
            &["-Z"][..],
            &["-j", "0"][..],
            &["-j"][..],
            &["--jobs=abc"][..],
            &["--log-level=bogus"][..],
            &["--fail-level=bogus"][..],
            &["-d"][..],
        ] {
            let mut opts = super::CliOptions::default();
            let mut i = 0;
            assert!(opts.parse_all(&s(bad), &mut i).is_err(), "expected error for {bad:?}");
        }
    }

    #[test]
    fn supported_toolchain_check() {
        let v = super::LEAN_VERSION;
        assert!(super::is_supported_toolchain(&format!("leanprover/lean4:v{v}\n")));
        assert!(super::is_supported_toolchain(&format!("leanprover/lean4:{v}")));
        assert!(super::is_supported_toolchain(&format!("v{v}")));
        assert!(super::is_supported_toolchain(v));
        assert!(super::is_supported_toolchain(&format!("{v}-leap")));
        assert!(super::is_supported_toolchain("leap"));
        assert!(super::is_supported_toolchain("leap-v0.1.1"));
        assert!(super::is_supported_toolchain(""));
        assert!(super::is_supported_toolchain("../../../build/release/stage1\n"));
        assert!(super::is_supported_toolchain(&format!("/opt/lean/v{v}")));
        assert!(!super::is_supported_toolchain("leanprover/lean4:v4.14.0"));
        assert!(!super::is_supported_toolchain("leanprover/lean4:v4.34.0"));
        assert!(!super::is_supported_toolchain(&format!("leanprover/lean4:v{v}-rc1")));
        assert!(!super::is_supported_toolchain("leanprover/lean4:nightly-2026-01-01"));

        // Missing lean-toolchain file is allowed (matching Lake).
        let tmp = super::TempDir::new("leap-tc-test");
        super::check_lean_toolchain(tmp.path());
    }

    #[test]
    fn exe_path_uses_lake_output_location() {
        let ws = std::path::Path::new("/work/hello");
        assert_eq!(
            super::exe_output_path(ws, std::path::Path::new(".lake/build/bin/hello")),
            std::path::PathBuf::from("/work/hello/.lake/build/bin/hello")
        );
        assert_eq!(
            super::exe_output_path(ws, std::path::Path::new("/work/hello/.lake/build/bin/hello")),
            std::path::PathBuf::from("/work/hello/.lake/build/bin/hello")
        );
        assert_eq!(
            super::exe_output_path(ws, std::path::Path::new("custom/out/tool")),
            std::path::PathBuf::from("/work/hello/custom/out/tool")
        );
    }

    #[test]
    fn format_duration_and_resolver_output() {
        assert_eq!(super::format_duration_ms(42), "42ms");
        assert_eq!(super::format_duration_ms(1250), "1.2s");
        assert_eq!(super::format_duration_ms(65_400), "1m5.4s");
        assert_eq!(
            super::format_resolver_output(b"uncaught exception: unknown target `foo`\n"),
            "error: unknown target `foo`\n"
        );
    }

    #[test]
    fn format_bytes_and_cache_clean_preserves_toolchains() {
        assert_eq!(super::format_bytes(0), "0 B");
        assert_eq!(super::format_bytes(1536), "1.5 KB");
        assert_eq!(super::format_bytes(12 * 1024 * 1024), "12.0 MB");
        assert_eq!(super::format_bytes(3 * 1024 * 1024 * 1024), "3.0 GB");

        let tmp = super::TempDir::new("leap-cache-clean-test");
        let tc_file = tmp.path().join(format!("toolchains/v{}/modules.txt", super::LEAN_VERSION));
        let art_file = tmp.path().join("artifacts/aa/bb.oleap");
        let kept_file = tmp.path().join("artifacts/aa/cc.oleap");
        let set_file = tmp.path().join("sets/xyz/bb.oleap");
        let other_file = tmp.path().join("snapshots/s/modules.txt");
        for f in [&tc_file, &art_file, &set_file, &other_file] {
            std::fs::create_dir_all(f.parent().unwrap()).unwrap();
        }
        std::fs::write(&tc_file, "Init 123\n").unwrap();
        std::fs::write(&art_file, vec![1u8; 20000]).unwrap();
        std::fs::write(&kept_file, vec![1u8; 20000]).unwrap();
        std::fs::write(&other_file, vec![1u8; 1024]).unwrap();
        // A set's link to an artifact, and a toolchain's link to another.
        std::fs::hard_link(&art_file, &set_file).unwrap();
        std::fs::remove_file(&tc_file).unwrap();
        std::fs::hard_link(&kept_file, &tc_file).unwrap();
        let disk = |f: &std::path::Path| { use std::os::unix::fs::MetadataExt; std::fs::metadata(f).unwrap().blocks() * 512 };
        let expected = disk(&art_file) + disk(&other_file);

        let freed = super::clean_cache_dir(tmp.path()).unwrap();
        // The artifact once though linked twice; the file the toolchain links to is not freed.
        assert_eq!(freed, expected);
        assert!(tc_file.is_file(), "toolchains must be preserved");
        assert!(!tmp.path().join("artifacts").exists());
        assert!(!tmp.path().join("sets").exists());
    }

    #[test]
    fn targets_file_and_plan_compat() {
        let tmp = super::TempDir::new("leap-targets-file-test");
        let list = tmp.path().join("targets.txt");
        std::fs::write(&list, "Foo.A\n\nFoo.B\n").unwrap();
        let args = vec![String::from("--targets-file"), list.display().to_string(), String::from("Foo.C")];
        let parsed = crate::build::targets(&args);
        assert_eq!(parsed.only, vec!["Foo.A", "Foo.B", "Foo.C"]);

        let legacy_json = r#"{"root":"pkg","targets":[],"modules":[{"name":"M","file":"M.lean","package":"pkg","module":false,"imports":[],"settings":[],"precompile":false}],"env":[],"natives":[]}"#;
        let legacy: crate::build::plan::Plan = serde_json::from_str(legacy_json).unwrap();
        assert!(legacy.custom_targets.is_empty());
        assert!(legacy.modules[0].warnings.is_empty());

        let new_json = r#"{"root":"pkg","targets":[],"modules":[{"name":"M","file":"M.lean","package":"pkg","module":false,"imports":[],"settings":[],"precompile":false,"warnings":["warning: M.lean: test"]}],"env":[],"natives":[],"customTargets":[{"package":"pkg","target":"auditModules"}]}"#;
        let new_plan: crate::build::plan::Plan = serde_json::from_str(new_json).unwrap();
        assert_eq!(new_plan.custom_targets.len(), 1);
        assert_eq!(new_plan.custom_targets[0].target, "auditModules");
        assert_eq!(new_plan.modules[0].warnings, vec!["warning: M.lean: test"]);
    }

    #[test]
    fn self_update_version_helpers_and_prune() {
        assert!(super::is_valid_release_tag("v0.1.0"));
        assert!(super::is_valid_release_tag("v0.1.1-rc1"));
        assert!(!super::is_valid_release_tag("0.1.0"));
        assert!(!super::is_valid_release_tag("dev"));
        assert!(!super::is_valid_release_tag("v0.1.0;rm -rf /"));

        assert!(super::is_newer_release("v0.1.1", "v0.1.0"));
        assert!(super::is_newer_release("v0.2.0", "v0.1.9"));
        assert!(super::is_newer_release("v0.1.1", "v0.1.1-rc1"));
        assert!(!super::is_newer_release("v0.1.0", "v0.1.0"));
        assert!(!super::is_newer_release("v0.1.0", "v0.1.1"));

        let s = |v: &[&str]| v.iter().map(|x| (*x).to_owned()).collect::<Vec<_>>();
        let parsed = super::parse_update_args(&s(&["--check", "--prune", "v0.1.2"])).unwrap();
        assert_eq!(
            parsed,
            super::UpdateArgs { help: false, check: true, force: false, prune: true, tag: Some("v0.1.2".into()) }
        );
        assert!(super::parse_update_args(&s(&["--bogus"])).is_err());
        assert!(super::parse_update_args(&s(&["not-a-tag"])).is_err());
        assert!(super::parse_update_args(&s(&["v0.1.0", "v0.1.1"])).is_err());

        let tmp = super::TempDir::new("leap-update-unit");
        let r0 = tmp.path().join("releases/v0.1.0");
        let r1 = tmp.path().join("releases/v0.1.1");
        std::fs::create_dir_all(&r0).unwrap();
        std::fs::create_dir_all(&r1).unwrap();
        std::fs::write(r0.join("bin"), vec![0u8; 512]).unwrap();
        std::fs::write(r1.join("metadata.json"), r#"{"tag":"v0.1.1"}"#).unwrap();
        #[cfg(unix)]
        std::os::unix::fs::symlink("releases/v0.1.1", tmp.path().join("current")).unwrap();

        assert_eq!(super::installed_release_tag(tmp.path()), Some("v0.1.1".into()));
        // What the old release occupies on disk: its file's blocks, whatever the filesystem's block size.
        let on_disk = { use std::os::unix::fs::MetadataExt; std::fs::metadata(r0.join("bin")).unwrap().blocks() * 512 };
        let links = tmp.path().join("cache-toolchains");
        std::fs::create_dir_all(&links).unwrap();
        let (removed, freed) = super::prune_old_releases_in(tmp.path(), "v0.1.1", &links).unwrap();
        assert_eq!(removed, 1);
        assert_eq!(freed, on_disk);
        assert!(!r0.exists());
        assert!(r1.exists());
    }

    /// `--prune` in the layout with the Lean version in it keeps the release `current` points to, whatever the tag
    /// the update targeted, removes the others across Lean versions (and the old layout's `releases/`), a Lean version
    /// left empty, and the cache's toolchain links that pointed into a removed release.
    #[cfg(unix)]
    #[test]
    fn prune_keeps_the_release_current_points_to() {
        let tmp = super::TempDir::new("leap-prune-versions");
        let home = tmp.path();
        let release = |rel: &str| {
            let dir = home.join(rel);
            std::fs::create_dir_all(dir.join("toolchain")).unwrap();
            std::fs::write(dir.join("metadata.json"), "{}").unwrap();
            dir
        };
        let old = release("toolchains/4.35.0/v0.1.3");
        let active = release("toolchains/4.35.0/v0.1.4");
        let other_line = release("toolchains/4.37.0/v0.2.0");
        let legacy = release("releases/v0.1.2");
        std::os::unix::fs::symlink("toolchains/4.35.0/v0.1.4", home.join("current")).unwrap();
        let links = home.join("cache-toolchains");
        std::fs::create_dir_all(&links).unwrap();
        std::os::unix::fs::symlink(active.join("toolchain"), links.join("leanprover--lean4---v4.35.0")).unwrap();
        std::os::unix::fs::symlink(other_line.join("toolchain"), links.join("leanprover--lean4---v4.37.0")).unwrap();
        std::os::unix::fs::symlink(home.join("elsewhere"), links.join("leanprover--lean4---v4.34.0")).unwrap();

        assert_eq!(super::installed_release_tag(home), Some("v0.1.4".into()));
        // The update's target tag does not decide what stays: `current` does.
        let (removed, _) = super::prune_old_releases_in(home, "v9.9.9", &links).unwrap();
        assert_eq!(removed, 3);
        assert!(active.exists());
        assert!(!old.exists() && !other_line.exists() && !legacy.exists());
        assert!(!home.join("toolchains/4.37.0").exists() && !home.join("releases").exists());
        assert!(links.join("leanprover--lean4---v4.35.0").exists());
        assert!(std::fs::symlink_metadata(links.join("leanprover--lean4---v4.37.0")).is_err());
        // A link that pointed elsewhere is not the pruning's.
        assert!(std::fs::symlink_metadata(links.join("leanprover--lean4---v4.34.0")).is_ok());
        assert_eq!(super::prune_old_releases_in(home, "v0.1.4", &links).unwrap().0, 0);
    }

    #[test]
    fn ansi_mode_options_and_status_headers() {
        let s = |v: &[&str]| v.iter().map(|x| (*x).to_owned()).collect::<Vec<_>>();
        let mut opts = super::CliOptions::default();
        assert_eq!(opts.ansi, super::AnsiMode::Auto);
        let mut i = 0;
        let args = s(&["--ansi"]);
        opts.parse_all(&args, &mut i).unwrap();
        assert_eq!(opts.ansi, super::AnsiMode::Ansi);
        assert!(super::BuildCfg::new(super::LogStream::Build, &opts).use_ansi);

        let mut i = 0;
        let args = s(&["--no-ansi"]);
        opts.parse_all(&args, &mut i).unwrap();
        assert_eq!(opts.ansi, super::AnsiMode::NoAnsi);
        assert!(!super::BuildCfg::new(super::LogStream::Build, &opts).use_ansi);

        // Non-ANSI emits plain text with no escape sequences.
        let plain = super::format_status_header("✔ [1/2] Built Foo (1.2s)", false, false, false, None);
        assert_eq!(plain, "✔ [1/2] Built Foo (1.2s)");
        assert!(!plain.contains('\x1B'));

        // ANSI styles clean rows green, warnings yellow, info blue, errors red.
        let green = super::format_status_header("✔ [1/2] Built Foo (1.2s)", true, false, false, None);
        assert_eq!(green, "\x1B[1;32m✔ [1/2] Built Foo (1.2s)\x1B[m");
        let warn = super::format_status_header("⚠ [1/2] Built Foo (1.2s)", true, false, true, Some(super::LogLevel::Warning));
        assert_eq!(warn, "\x1B[1;33m⚠ [1/2] Built Foo (1.2s)\x1B[m");
        let err = super::format_status_header("✖ [1/2] Building Foo", true, true, true, Some(super::LogLevel::Error));
        assert_eq!(err, "\x1B[1;31m✖ [1/2] Building Foo\x1B[m");
    }

    #[test]
    fn lean_shim_help_and_lake_env_dispatch() {
        let s = |v: &[&str]| v.iter().map(|x| (*x).to_owned()).collect::<Vec<_>>();
        assert_eq!(super::lean_main(&s(&["--help"])), 0);
        assert_eq!(super::lean_main(&s(&["-h"])), 0);
        assert_eq!(super::lean_main(&s(&["--version"])), 0);
        assert_eq!(super::lake_main(&s(&["env", "--help"])), 0);
        assert_eq!(super::lake_main(&s(&["env", "lean", "--help"])), 0);
        assert_eq!(super::lake_main(&s(&["env", "lean", "--version"])), 0);
        assert_eq!(super::lake_main(&s(&["env", "true"])), 0);
    }

    #[test]
    fn bundled_program_manifest_validation() {
        let tmp = super::TempDir::new("leap-bundled-program");
        let hash = [0xabu8; 32];
        let hex = crate::artifact::hex(&hash);
        let artifact_path = crate::artifact::path(&tmp.path().join("artifacts"), &hash);
        std::fs::create_dir_all(artifact_path.parent().unwrap()).unwrap();
        std::fs::write(&artifact_path, b"placeholder").unwrap();

        let valid = super::BundledProgramManifest {
            format: crate::artifact::hex(&crate::artifact::toolchain()),
            modules: vec![("LeapServer".into(), hex.clone())],
        };
        std::fs::write(tmp.path().join("built.json"), serde_json::to_vec(&valid).unwrap()).unwrap();
        assert_eq!(
            super::bundled_program_built(tmp.path()),
            Some(vec![("LeapServer".into(), hash)])
        );

        // Wrong artifact format is rejected.
        let wrong_fmt = super::BundledProgramManifest {
            format: "0000".into(),
            modules: vec![("LeapServer".into(), hex)],
        };
        std::fs::write(tmp.path().join("built.json"), serde_json::to_vec(&wrong_fmt).unwrap()).unwrap();
        assert_eq!(super::bundled_program_built(tmp.path()), None);

        // Missing artifact file is rejected even with matching format.
        std::fs::write(tmp.path().join("built.json"), serde_json::to_vec(&valid).unwrap()).unwrap();
        std::fs::remove_file(&artifact_path).unwrap();
        assert_eq!(super::bundled_program_built(tmp.path()), None);
    }

    #[test]
    fn restrict_plan_keeps_external_deps_and_target_closure_only() {
        let mk = |name: &str, pkg: &str, imports: &[&str]| crate::build::plan::Module {
            name: name.into(),
            file: std::path::PathBuf::from(format!("{name}.lean")),
            package: Some(pkg.into()),
            module: false,
            imports: imports
                .iter()
                .map(|m| crate::build::plan::Import {
                    module: (*m).into(),
                    import_all: false,
                    is_exported: true,
                    is_meta: false,
                })
                .collect(),
            settings: serde_json::value::RawValue::from_string("[]".into()).unwrap(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
        };
        let mut plan = super::Plan {
            root: Some("foo".into()),
            targets: Vec::new(),
            modules: vec![
                mk("Mathlib.Dep", "mathlib", &[]),
                mk("Foo.Util", "foo", &[]),
                mk("Foo.Basic", "foo", &["Foo.Util"]),
                mk("Foo", "foo", &["Foo.Basic", "Mathlib.Dep"]),
            ],
            env: Vec::new(),
            natives: Vec::new(),
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
        };
        super::restrict_plan_to_module(&mut plan, "Foo.Basic");
        let names: Vec<&str> = plan.modules.iter().map(|m| m.name.as_str()).collect();
        assert_eq!(names, vec!["Mathlib.Dep", "Foo.Util", "Foo.Basic"]);
    }

    #[test]
    fn find_cached_exe_target_matches_plain_and_escaped_names() {
        let exe = crate::build::plan::Exe {
            root: "Main".into(),
            file: std::path::PathBuf::from(".lake/build/bin/cli-test"),
        };
        let plan = super::Plan {
            root: Some("cli-test".into()),
            targets: vec![
                crate::build::plan::Target {
                    target: "CliTest".into(),
                    modules: vec!["CliTest".into()],
                    exe: None,
                },
                crate::build::plan::Target {
                    target: "«cli-test»".into(),
                    modules: vec!["Main".into()],
                    exe: Some(exe.clone()),
                },
            ],
            modules: Vec::new(),
            env: Vec::new(),
            natives: Vec::new(),
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
        };
        assert_eq!(super::find_cached_exe_target(&plan, "cli-test"), Some(&exe));
        assert_eq!(super::find_cached_exe_target(&plan, "«cli-test»"), Some(&exe));
        assert_eq!(super::find_cached_exe_target(&plan, "CliTest"), None);
        assert_eq!(super::find_cached_exe_target(&plan, "other"), None);
    }

    #[test]
    fn write_kept_dependencies_avoids_creating_empty_file_when_missing() {
        let dir = super::TempDir::new("leap-kept-deps");
        let path = dir.path().join("dependencies.txt");
        super::write_kept_dependencies(&path, &[]);
        assert!(!path.exists(), "empty deps must not create dependencies.txt and invalidate plan cache");

        let dep = crate::build::plan::Module {
            name: "Dep.Basic".into(),
            file: std::path::PathBuf::from("Dep/Basic.lean"),
            package: Some("dep".into()),
            module: false,
            imports: Vec::new(),
            settings: serde_json::value::RawValue::from_string("[]".into()).unwrap(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
        };
        super::write_kept_dependencies(&path, &[&dep]);
        assert_eq!(std::fs::read_to_string(&path).unwrap(), "Dep.Basic\n");

        super::write_kept_dependencies(&path, &[]);
        assert_eq!(std::fs::read_to_string(&path).unwrap(), "");
    }

    #[test]
    fn cli_parses_olean_only_flag() {
        let mut opts = super::CliOptions::default();
        let args = vec!["--olean-only".to_string(), "Tiny.A".to_string()];
        let mut i = 0;
        assert!(opts.parse_one(&args, &mut i).unwrap());
        assert_eq!(i, 1);
        assert!(opts.olean_only);
        assert!(!opts.no_olean);
    }
}
