//! `leap-launch`: serves two roles without shell glue:
//!
//! 1. **Program executable launcher**: when a [`format::Payload`] trailer is appended by `leap build`,
//!    execs `payload.runtime run-program <exe> <args...>`.
//! 2. **Version-free front**: installed as `$LEAP_HOME/bin/leap` and symlinked from
//!    `$LEAP_HOME/front/bin/{leap,lean,lake,leanchecker}`. Reads the nearest `lean-toolchain` (respecting `-d`/`--dir`),
//!    selects the newest installed release under `$LEAP_HOME/toolchains/<version>/`, installs it on first use
//!    via `$LEAP_HOME/current/bin/leap toolchain install <version>` under an exclusive lock, and execs its
//!    `bin/<name>` directly.
#[path = "../commands.rs"]
mod commands;
#[path = "../launch/format.rs"]
mod format;

use std::ffi::{OsStr, OsString};
use std::fs::{self, OpenOptions};
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::PermissionsExt;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

fn main() {
    let exe = std::env::current_exe().expect("this executable");
    match format::try_read(&exe) {
        Ok(Some(payload)) => {
            let error = Command::new(&payload.runtime)
                .arg("run-program")
                .arg(&exe)
                .args(std::env::args_os().skip(1))
                .exec();
            eprintln!("error: {}: {error}", payload.runtime);
            std::process::exit(1);
        }
        Ok(None) => run_front(),
        Err(e) => {
            eprintln!("error: {e}");
            std::process::exit(1);
        }
    }
}

fn fail(msg: &str) -> ! {
    eprintln!("leap: {msg}");
    std::process::exit(1);
}

fn leap_home() -> PathBuf {
    if let Some(h) = std::env::var_os("LEAP_HOME")
        && !h.is_empty()
    {
        return PathBuf::from(h);
    }
    PathBuf::from(std::env::var_os("HOME").unwrap_or_default()).join(".leap")
}

fn invoked_name(arg0: &OsStr) -> &'static str {
    commands::lookup_shipped(arg0).unwrap_or("leap")
}

#[derive(Debug, PartialEq, Eq)]
enum FrontAction {
    CurrentLeap,
    Resolve { dir: PathBuf, untrusted: bool },
}

/// Determine whether a `leap` invocation is version-free (`update`, `self-update`, `toolchain`) or
/// which directory's `lean-toolchain` selects the toolchain (`-d`/`--dir` before `--` and before
/// `exe`/`exec`/`env` arguments).
fn parse_front_args(name: &str, args: &[OsString]) -> FrontAction {
    let mut dir = PathBuf::from(".");
    let mut untrusted = false;
    if !matches!(name, "leap" | "lake") {
        return FrontAction::Resolve { dir, untrusted };
    }
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum NextValue {
        None,
        Dir,
        Other,
    }
    let mut command_seen = false;
    let mut next = NextValue::None;
    for arg in args {
        match next {
            NextValue::Dir => {
                dir = PathBuf::from(arg);
                next = NextValue::None;
                continue;
            }
            NextValue::Other => {
                next = NextValue::None;
                continue;
            }
            NextValue::None => {}
        }
        let bytes = arg.as_bytes();
        if bytes == b"--" {
            break;
        }
        if bytes == b"-d" || bytes == b"--dir" {
            next = NextValue::Dir;
            continue;
        }
        if matches!(bytes, b"-j" | b"--jobs" | b"--log-level" | b"--fail-level") {
            next = NextValue::Other;
            continue;
        }
        if let Some(rest) = bytes.strip_prefix(b"-d=") {
            dir = PathBuf::from(OsStr::from_bytes(rest));
            continue;
        }
        if let Some(rest) = bytes.strip_prefix(b"--dir=") {
            dir = PathBuf::from(OsStr::from_bytes(rest));
            continue;
        }
        if let Some(rest) = bytes.strip_prefix(b"-d")
            && !rest.is_empty()
        {
            dir = PathBuf::from(OsStr::from_bytes(rest));
            continue;
        }
        if bytes.starts_with(b"-") {
            continue;
        }
        if command_seen {
            continue;
        }
        command_seen = true;
        if name == "leap" && matches!(bytes, b"update" | b"self-update" | b"toolchain") {
            return FrontAction::CurrentLeap;
        }
        if bytes == b"check" {
            untrusted = true;
        }
        if matches!(bytes, b"exe" | b"exec" | b"env") {
            break;
        }
    }
    FrontAction::Resolve { dir, untrusted }
}

fn parse_toolchain_line(line: &str) -> Option<String> {
    let cleaned: String = line.chars().filter(|c| !c.is_ascii_whitespace()).collect();
    let after_colon = match cleaned.split_once(':') {
        Some((_, rhs)) => rhs,
        None => cleaned.as_str(),
    };
    let ver = after_colon.strip_prefix('v').unwrap_or(after_colon);
    if ver.len() > 64 || ver.contains("..") {
        return None;
    }
    let (core, pre) = match ver.split_once('-') {
        Some((c, p)) => (c, Some(p)),
        None => (ver, None),
    };
    let mut parts = core.split('.');
    let major = parts.next()?;
    let minor = parts.next()?;
    if major.is_empty()
        || minor.is_empty()
        || !major.bytes().all(|b| b.is_ascii_digit())
        || !minor.bytes().all(|b| b.is_ascii_digit())
    {
        return None;
    }
    for part in parts {
        if part.is_empty() || !part.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
    }
    if let Some(p) = pre
        && (p.is_empty()
            || !p.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_')))
    {
        return None;
    }
    Some(ver.to_owned())
}

/// Read the Lean version from the nearest `lean-toolchain` at or above `dir`, bounding the read
/// to 4 KiB and rejecting non-regular files (such as FIFOs or device nodes). When `nofollow` is set
/// (`leap check` / `lake check`), symlinks are refused via `O_NOFOLLOW`.
/// Returns `None` if no readable regular `lean-toolchain` exists or the nearest one names no numeric
/// Lean version (such as `leap`).
fn read_toolchain_version(dir: &Path, nofollow: bool) -> Option<String> {
    use std::io::Read;
    use std::os::unix::fs::OpenOptionsExt;

    const MAX_TOOLCHAIN_BYTES: u64 = 4096;
    let flags = libc::O_NONBLOCK | libc::O_CLOEXEC | if nofollow { libc::O_NOFOLLOW } else { 0 };
    let mut cur = fs::canonicalize(dir).ok()?;
    loop {
        let candidate = cur.join("lean-toolchain");
        match OpenOptions::new().read(true).custom_flags(flags).open(&candidate) {
            Ok(file) => {
                let meta = file.metadata().ok()?;
                if !meta.is_file() {
                    return None;
                }
                let mut bytes = Vec::new();
                file.take(MAX_TOOLCHAIN_BYTES).read_to_end(&mut bytes).ok()?;
                let text = String::from_utf8(bytes).ok()?;
                let first_line = text.lines().next().unwrap_or("");
                return parse_toolchain_line(first_line);
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(_) => return None,
        }
        if !cur.pop() {
            return None;
        }
    }
}

/// Parse a release tag into a sortable key matching `cli::parse_release_tag`:
/// legacy `v<major>.<minor>.<patch>[-<pre>]` (epoch 0) sorts before `<lean>-<leap>[-<pre>]` (epoch 1),
/// and stable releases sort after prereleases of the same version.
fn parse_release_tag(tag: &str) -> Option<(u8, Vec<u64>, Vec<u64>, bool, String)> {
    let valid_pre = |p: &str| {
        !p.is_empty() && p.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_'))
    };
    let parse_nums = |s: &str, min_parts: usize| -> Option<Vec<u64>> {
        let parts: Vec<u64> = s
            .split('.')
            .map(|p| (!p.is_empty() && p.bytes().all(|b| b.is_ascii_digit())).then(|| p.parse().ok()).flatten())
            .collect::<Option<Vec<_>>>()?;
        (parts.len() >= min_parts).then_some(parts)
    };
    if let Some(rest) = tag.strip_prefix('v') {
        let (core, pre) = match rest.split_once('-') {
            Some((c, p)) if valid_pre(p) => (c, p.to_owned()),
            Some(_) => return None,
            None => (rest, String::new()),
        };
        let nums = parse_nums(core, 3)?;
        if nums.len() != 3 {
            return None;
        }
        return Some((0, Vec::new(), nums, pre.is_empty(), pre));
    }
    let (lean, rest) = tag.split_once('-')?;
    let lean_nums = parse_nums(lean, 2)?;
    let (leap, pre) = match rest.split_once('-') {
        Some((c, p)) if valid_pre(p) => (c, p.to_owned()),
        Some(_) => return None,
        None => (rest, String::new()),
    };
    let leap_nums = parse_nums(leap, 2)?;
    Some((1, lean_nums, leap_nums, pre.is_empty(), pre))
}

fn is_executable_file(path: &Path) -> bool {
    fs::metadata(path).is_ok_and(|m| m.is_file() && (m.permissions().mode() & 0o111) != 0)
}

fn newest_installed(home: &Path, version: &str, name: &str) -> Option<PathBuf> {
    let dir = home.join("toolchains").join(version);
    let entries = fs::read_dir(&dir).ok()?;
    let mut best: Option<((u8, Vec<u64>, Vec<u64>, bool, String), PathBuf)> = None;
    for entry in entries.flatten() {
        let tag_os = entry.file_name();
        let Some(tag) = tag_os.to_str() else {
            continue;
        };
        let Some(key) = parse_release_tag(tag) else {
            continue;
        };
        let bin = entry.path().join("bin").join(name);
        if !is_executable_file(&bin) {
            continue;
        }
        if best.as_ref().is_none_or(|(best_key, _)| key > *best_key) {
            best = Some((key, bin));
        }
    }
    best.map(|(_, bin)| bin)
}

fn exec_target(target: &Path, args: &[OsString]) -> ! {
    let error = Command::new(target).args(args).exec();
    fail(&format!("{}: {error}", target.display()));
}

fn run_front() -> ! {
    let args: Vec<OsString> = std::env::args_os().collect();
    let home = leap_home();
    let name = invoked_name(args.first().map_or(OsStr::new("leap"), OsString::as_os_str));
    let rest = if args.len() > 1 { &args[1..] } else { &[] };

    let (dir, untrusted) = match parse_front_args(name, rest) {
        FrontAction::CurrentLeap => {
            let target = home.join("current/bin/leap");
            if !is_executable_file(&target) {
                fail(&format!("no leap toolchain installed in {} (run the installer again)", home.display()));
            }
            exec_target(&target, rest);
        }
        FrontAction::Resolve { dir, untrusted } => (dir, untrusted),
    };

    let Some(version) = read_toolchain_version(&dir, untrusted) else {
        let target = home.join("current/bin").join(name);
        if !is_executable_file(&target) {
            fail(&format!("no leap toolchain installed in {} (run the installer again)", home.display()));
        }
        exec_target(&target, rest);
    };

    if let Some(target) = newest_installed(&home, &version, name) {
        exec_target(&target, rest);
    }

    let current_leap = home.join("current/bin/leap");
    if !is_executable_file(&current_leap) {
        fail(&format!("no leap toolchain installed in {} (run the installer again)", home.display()));
    }
    if let Err(e) = fs::create_dir_all(&home) {
        fail(&format!("{}: {e}", home.display()));
    }
    let lock_path = home.join(".toolchain-install.lock");
    let lock_file = OpenOptions::new()
        .create(true)
        .write(true)
        .truncate(false)
        .open(&lock_path)
        .unwrap_or_else(|e| fail(&format!("{}: {e}", lock_path.display())));
    lock_file
        .lock()
        .unwrap_or_else(|e| fail(&format!("locking {}: {e}", lock_path.display())));

    // Another concurrent process (e.g. editor + build) may have installed the toolchain while we waited.
    if let Some(target) = newest_installed(&home, &version, name) {
        drop(lock_file);
        exec_target(&target, rest);
    }

    eprintln!("leap: this project is on Lean {version}; installing its leap toolchain");
    let mut child = Command::new(&current_leap)
        .args(["toolchain", "install", &version])
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .unwrap_or_else(|e| fail(&format!("{}: {e}", current_leap.display())));
    if let Some(mut child_stdout) = child.stdout.take() {
        let _ = io::copy(&mut child_stdout, &mut io::stderr());
    }
    let status = child
        .wait()
        .unwrap_or_else(|e| fail(&format!("waiting for {}: {e}", current_leap.display())));
    if !status.success() {
        std::process::exit(status.code().unwrap_or(1));
    }

    let target = newest_installed(&home, &version, name)
        .unwrap_or_else(|| fail(&format!("no leap toolchain for Lean {version} after installing it")));
    drop(lock_file);
    exec_target(&target, rest);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn os(args: &[&str]) -> Vec<OsString> {
        args.iter().map(OsString::from).collect()
    }

    #[test]
    fn invoked_name_dispatch() {
        for cmd in commands::shipped() {
            assert_eq!(invoked_name(OsStr::new(cmd)), cmd);
            assert_eq!(invoked_name(OsStr::new(&format!("/home/u/.leap/front/bin/{cmd}"))), cmd);
        }
        assert_eq!(invoked_name(OsStr::new("/home/u/.leap/bin/leap")), "leap");
        assert_eq!(invoked_name(OsStr::new("/opt/bin/leap-launch")), "leap");
    }

    #[test]
    fn parse_front_args_handles_dir_and_version_free_commands() {
        assert_eq!(parse_front_args("leap", &os(&["build", "X"])), FrontAction::Resolve { dir: PathBuf::from("."), untrusted: false });
        assert_eq!(parse_front_args("leap", &os(&["-d", "p35", "build"])), FrontAction::Resolve { dir: PathBuf::from("p35"), untrusted: false });
        assert_eq!(parse_front_args("leap", &os(&["-q", "--dir=p35/sub", "build"])), FrontAction::Resolve { dir: PathBuf::from("p35/sub"), untrusted: false });
        assert_eq!(parse_front_args("leap", &os(&["-j", "4", "-d", "../p36", "build"])), FrontAction::Resolve { dir: PathBuf::from("../p36"), untrusted: false });
        assert_eq!(parse_front_args("leap", &os(&["-dp35", "build"])), FrontAction::Resolve { dir: PathBuf::from("p35"), untrusted: false });
        assert_eq!(parse_front_args("leap", &os(&["-d=p35", "build"])), FrontAction::Resolve { dir: PathBuf::from("p35"), untrusted: false });
        assert_eq!(parse_front_args("leap", &os(&["--", "-d", "p35"])), FrontAction::Resolve { dir: PathBuf::from("."), untrusted: false });
        assert_eq!(parse_front_args("leap", &os(&["exe", "foo", "-d", "bar"])), FrontAction::Resolve { dir: PathBuf::from("."), untrusted: false });
        assert_eq!(parse_front_args("leap", &os(&["env", "lean", "-d", "bar"])), FrontAction::Resolve { dir: PathBuf::from("."), untrusted: false });
        assert_eq!(parse_front_args("leap", &os(&["check", "-d", "untrusted"])), FrontAction::Resolve { dir: PathBuf::from("untrusted"), untrusted: true });
        assert_eq!(parse_front_args("lake", &os(&["-d", "untrusted", "check"])), FrontAction::Resolve { dir: PathBuf::from("untrusted"), untrusted: true });
        assert_eq!(parse_front_args("leap", &os(&["update"])), FrontAction::CurrentLeap);
        assert_eq!(parse_front_args("leap", &os(&["self-update", "--check"])), FrontAction::CurrentLeap);
        assert_eq!(parse_front_args("leap", &os(&["toolchain", "list"])), FrontAction::CurrentLeap);
        assert_eq!(parse_front_args("lake", &os(&["--dir", "p35", "serve"])), FrontAction::Resolve { dir: PathBuf::from("p35"), untrusted: false });
        assert_eq!(parse_front_args("lean", &os(&["-d", "p35", "--version"])), FrontAction::Resolve { dir: PathBuf::from("."), untrusted: false });
        assert_eq!(parse_front_args("leanchecker", &os(&["-d", "p35", "--fresh", "Foo"])), FrontAction::Resolve { dir: PathBuf::from("."), untrusted: false });
    }

    #[test]
    fn parse_toolchain_line_variants() {
        assert_eq!(parse_toolchain_line("leanprover/lean4:v4.36.0\r\n"), Some("4.36.0".into()));
        assert_eq!(parse_toolchain_line("v4.35.0"), Some("4.35.0".into()));
        assert_eq!(parse_toolchain_line(" 4.36.0-rc1 "), Some("4.36.0-rc1".into()));
        assert_eq!(parse_toolchain_line("leap"), None);
        assert_eq!(parse_toolchain_line(""), None);
        // Reject path traversal and unexpected characters so `lean-toolchain` cannot escape
        // `$LEAP_HOME/toolchains/<version>` or inject flags into `toolchain install`.
        assert_eq!(parse_toolchain_line("4.37.0/../../../../tmp/evil"), None);
        assert_eq!(parse_toolchain_line("4.37.0\\..\\evil"), None);
        assert_eq!(parse_toolchain_line("4.37.0-.."), None);
        assert_eq!(parse_toolchain_line("4.37."), None);
        assert_eq!(parse_toolchain_line("4.37.0-"), None);
    }

    #[test]
    fn read_toolchain_version_walks_ancestors_and_stops_at_non_numeric() {
        let root = std::env::temp_dir().join(format!("leap-launch-tc-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let outer = root.join("outer");
        let sub = outer.join("a/b");
        let inner_leap = outer.join("inner_leap/sub");
        fs::create_dir_all(&sub).unwrap();
        fs::create_dir_all(&inner_leap).unwrap();
        fs::write(outer.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(outer.join("inner_leap/lean-toolchain"), "leap\n").unwrap();

        assert_eq!(read_toolchain_version(&sub, false), Some("4.36.0".into()));
        assert_eq!(read_toolchain_version(&inner_leap, false), None);

        // Under `nofollow` (`leap check` / `lake check`), a symlinked `lean-toolchain` is rejected.
        let sym_dir = root.join("sym_check");
        fs::create_dir_all(&sym_dir).unwrap();
        std::os::unix::fs::symlink(outer.join("lean-toolchain"), sym_dir.join("lean-toolchain")).unwrap();
        assert_eq!(read_toolchain_version(&sym_dir, true), None);
        assert_eq!(read_toolchain_version(&sym_dir, false), Some("4.36.0".into()));
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn newest_installed_orders_tags_and_follows_symlinks() {
        let root = std::env::temp_dir().join(format!("leap-launch-tags-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        for (tag, exec) in [
            ("v0.1.5", true),
            ("4.35-0.6", true),
            ("4.35-0.9-rc1", true),
            ("4.35-0.9", true),
            ("4.35-0.10", true),
            ("4.35-0.11", false),
        ] {
            let bin_dir = root.join("toolchains/4.35.0").join(tag).join("bin");
            fs::create_dir_all(&bin_dir).unwrap();
            let elab = bin_dir.join("leap-elab");
            fs::write(&elab, b"#!/bin/sh\n").unwrap();
            let mode = if exec { 0o755 } else { 0o644 };
            fs::set_permissions(&elab, fs::Permissions::from_mode(mode)).unwrap();
            std::os::unix::fs::symlink("leap-elab", bin_dir.join("leap")).unwrap();
        }
        let chosen = newest_installed(&root, "4.35.0", "leap").unwrap();
        assert_eq!(chosen, root.join("toolchains/4.35.0/4.35-0.10/bin/leap"));
        let _ = fs::remove_dir_all(&root);
    }
}
