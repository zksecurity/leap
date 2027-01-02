//! The release builds of packages: a dependency that asks for it (`preferReleaseBuild`) has its build published with the GitHub release of
//! its revision, an archive of its build directory. Stock Lake unpacks it in place of a build of its own (`Lake.Package.optGitHubRelease`),
//! and leap converts the `.olean` files in it like those of a build that stock made here, each checked by its own kernel.
//!
//! Lake tells where the archive is (`LakeOptions`' `release-builds`). Its content is whatever the release's author put there, so that it is
//! unpacked by rules of its own ([`unpack`]) into a directory that nothing reads, which is the build directory once it is whole.

use std::fs::{self, File};
use std::io::{self, Read};
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Component, Path, PathBuf};
use std::process::Stdio;

use serde::Deserialize;

use super::cache::lock_exclusive_path;
use super::partial::curl;

/// A package's release build, as `LakeOptions`' `release-builds` writes it.
#[derive(Deserialize, Debug)]
#[serde(rename_all = "camelCase")]
pub(crate) struct ReleaseBuild {
    /// The package's name, for messages.
    pub name: String,
    pub build_dir: PathBuf,
    /// The archive, or why the package's revision has none.
    pub url: Result<String, String>,
}

/// The most that an archive may hold: far more than any package's build.
const MOST_BYTES: u64 = 64 << 30;
const MOST_ENTRIES: usize = 4_000_000;

/// Whether the configuration of the package in `dir` can ask for its release build: whether it names the setting. One whose configuration
/// file is none of Lake's own two is taken to.
pub(crate) fn may_ask(dir: &Path) -> bool {
    let texts: Vec<Vec<u8>> = ["lakefile.lean", "lakefile.toml"].iter().filter_map(|name| fs::read(dir.join(name)).ok()).collect();
    texts.is_empty() || texts.iter().any(|text| memchr::memmem::find(text, b"preferReleaseBuild").is_some())
}

impl ReleaseBuild {
    /// Make the package's build directory from its archive, unless there is one: another process's, or one that the package's build made.
    pub(crate) fn fetch(&self) -> Result<(), String> {
        let url = self.url.as_ref().map_err(Clone::clone)?;
        let at = |path: &Path, e: io::Error| format!("{}: {e}", path.display());
        let parent = self.build_dir.parent().ok_or("its build directory has no parent")?;
        fs::create_dir_all(parent).map_err(|e| at(parent, e))?;
        let lock = parent.join("leap-release-build.lock");
        let _lock = lock_exclusive_path(&lock, false).map_err(|e| at(&lock, e))?;
        if self.build_dir.symlink_metadata().is_ok() { return Ok(()); }
        // Of a process that was killed.
        let staging = parent.join("leap-release-build");
        if staging.symlink_metadata().is_ok() { fs::remove_dir_all(&staging).map_err(|e| at(&staging, e))?; }
        let made = self.stage(url, &staging)
            .and_then(|content| fs::rename(&content, &self.build_dir).map_err(|e| at(&self.build_dir, e)));
        let _ = fs::remove_dir_all(&staging);
        made
    }

    /// The archive's content, unpacked under `staging`.
    fn stage(&self, url: &str, staging: &Path) -> Result<PathBuf, String> {
        let (archive, content) = (staging.join("archive"), staging.join("content"));
        fs::create_dir(staging).and_then(|()| fs::create_dir(&content)).map_err(|e| format!("{}: {e}", staging.display()))?;
        let out = curl().args(["--silent", "--fail", "--retry", "3", "--output"]).arg(&archive).args(["--", url])
            .stdin(Stdio::null()).output().map_err(|e| format!("curl: {e}"))?;
        if !out.status.success() { return Err(format!("{url}: {} ({})", String::from_utf8_lossy(&out.stderr).trim(), out.status)); }
        let compressed = File::open(&archive).map_err(|e| format!("{}: {e}", archive.display()))?;
        let mut gzip = std::process::Command::new("gzip").args(["--decompress", "--stdout"]).stdin(compressed).stdout(Stdio::piped())
            .stderr(Stdio::null()).spawn().map_err(|e| format!("gzip: {e}"))?;
        let unpacked = unpack(gzip.stdout.take().expect("gzip's output"), &content);
        // One that the unpacking gave up on ends on its closed output.
        let status = gzip.wait().map_err(|e| format!("gzip: {e}"))?;
        unpacked.map_err(|e| format!("{url}: {e}"))?;
        if !status.success() { return Err(format!("{url}: gzip: {status}")); }
        Ok(content)
    }
}

/// Unpack the tar archive `input` into the empty directory `dest`: its directories and regular files, each once and below `dest`. An archive
/// with anything else in it, as a link, is refused. A file keeps its time, as of `tar`, and of its mode whether it is a program.
fn unpack(input: impl Read, dest: &Path) -> io::Result<()> {
    let refused = |path: &Path, why: &str| io::Error::new(io::ErrorKind::InvalidData, format!("its entry {} {why}", path.display()));
    let mut archive = tar::Archive::new(input);
    let (mut bytes, mut entries) = (0u64, 0usize);
    for entry in archive.entries()? {
        let mut entry = entry?;
        let named = entry.path()?.into_owned();
        let mut path = PathBuf::new();
        for part in named.components() {
            match part {
                Component::Normal(part) => path.push(part),
                Component::CurDir => {}
                _ => return Err(refused(&named, "is not below the build directory")),
            }
        }
        bytes = bytes.saturating_add(entry.size());
        entries += 1;
        if bytes > MOST_BYTES || entries > MOST_ENTRIES { return Err(refused(&named, "is one too many: the archive is too large")); }
        let kind = entry.header().entry_type();
        // Each directory above it is one that was made here: nothing here is a link.
        let out = dest.join(&path);
        if kind.is_dir() {
            fs::create_dir_all(&out)?;
        } else if kind.is_file() {
            let parent = path.parent().ok_or_else(|| refused(&named, "has no name"))?;
            fs::create_dir_all(dest.join(parent))?;
            let header = entry.header();
            let (program, time) = (header.mode()? & 0o100 != 0, header.mtime()?);
            let mut file = File::options().write(true).create_new(true).mode(if program { 0o755 } else { 0o644 }).open(&out)?;
            if io::copy(&mut entry, &mut file)? != entry.size() { return Err(refused(&named, "is cut short")); }
            if let Some(time) = std::time::UNIX_EPOCH.checked_add(std::time::Duration::from_secs(time)) { file.set_modified(time)?; }
        } else {
            return Err(refused(&named, "is neither a file nor a directory"));
        }
    }
    // What follows the archive's end is read, so that its compression is checked to the end.
    io::copy(&mut archive.into_inner(), &mut io::sink())?;
    if entries == 0 { return Err(io::Error::new(io::ErrorKind::InvalidData, "it is empty")); }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::{MetadataExt, PermissionsExt};

    struct Dir(PathBuf);
    impl Dir {
        fn new(name: &str) -> Dir {
            let dir = std::env::temp_dir().join(format!("leap-release-build-{name}-{}", std::process::id()));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap();
            Dir(dir)
        }
    }
    impl Drop for Dir { fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); } }

    /// An entry of a test's archive, its name written as it is.
    fn entry(tar: &mut tar::Builder<Vec<u8>>, name: &str, kind: tar::EntryType, link: &str, mode: u32, content: &[u8]) {
        let mut header = tar::Header::new_gnu();
        header.as_gnu_mut().unwrap().name[..name.len()].copy_from_slice(name.as_bytes());
        header.as_gnu_mut().unwrap().linkname[..link.len()].copy_from_slice(link.as_bytes());
        header.set_entry_type(kind);
        header.set_mode(mode);
        header.set_mtime(1_700_000_000);
        header.set_size(content.len() as u64);
        header.set_cksum();
        tar.append(&header, content).unwrap();
    }

    fn archive(entries: &[(&str, tar::EntryType, &str, u32, &[u8])]) -> Vec<u8> {
        let mut tar = tar::Builder::new(Vec::new());
        for (name, kind, link, mode, content) in entries { entry(&mut tar, name, *kind, link, *mode, content); }
        tar.into_inner().unwrap()
    }

    const FILE: tar::EntryType = tar::EntryType::Regular;
    const DIR: tar::EntryType = tar::EntryType::Directory;

    #[test]
    fn a_build_directory_is_unpacked_with_times_and_programs() {
        let dir = Dir::new("whole");
        unpack(&archive(&[
            (".", DIR, "", 0o755, b""), ("./lib/", DIR, "", 0o700, b""), ("./lib/lean/A.olean", FILE, "", 0o444, b"olean"),
            ("bin/solver", FILE, "", 0o6755, b"program"),
        ])[..], &dir.0).unwrap();
        let (olean, solver) = (dir.0.join("lib/lean/A.olean"), dir.0.join("bin/solver"));
        assert_eq!((fs::read(&olean).unwrap(), fs::read(&solver).unwrap()), (b"olean".to_vec(), b"program".to_vec()));
        let mode = |path: &Path| path.metadata().unwrap().permissions().mode() & 0o7777;
        assert_eq!(mode(&olean) & 0o7111, 0);
        assert_eq!(mode(&solver) & 0o7100, 0o100, "a program, without another user's rights");
        assert_eq!(olean.metadata().unwrap().mtime(), 1_700_000_000);
    }

    #[test]
    fn an_archive_that_reaches_out_of_its_directory_is_refused() {
        let outside = Dir::new("outside");
        let link = outside.0.to_str().unwrap();
        for (name, entries) in [
            ("parent", vec![("../evil", FILE, "", 0o644, &b"x"[..])]),
            ("below", vec![("lib/../../evil", FILE, "", 0o644, b"x")]),
            ("absolute", vec![("/tmp/evil", FILE, "", 0o644, b"x")]),
            ("symlink", vec![("lib", tar::EntryType::Symlink, link, 0o777, b""), ("lib/evil", FILE, "", 0o644, b"x")]),
            ("hard-link", vec![("lib", tar::EntryType::Link, "/etc/passwd", 0o644, b"")]),
            ("fifo", vec![("lib", tar::EntryType::Fifo, "", 0o644, b"")]),
            ("device", vec![("lib", tar::EntryType::Char, "", 0o644, b"")]),
            ("twice", vec![("a", FILE, "", 0o644, b"x"), ("./a", FILE, "", 0o644, b"y")]),
            ("file-as-directory", vec![("a", FILE, "", 0o644, b"x"), ("a/b", FILE, "", 0o644, b"y")]),
            ("no-name", vec![(".", FILE, "", 0o644, b"x")]),
            ("nothing", vec![]),
        ] {
            let dir = Dir::new(name);
            let content = dir.0.join("content");
            fs::create_dir(&content).unwrap();
            assert!(unpack(&archive(&entries)[..], &content).is_err(), "{name}");
            assert_eq!(fs::read_dir(&dir.0).unwrap().count(), 1, "{name}");
            assert_eq!(fs::read_dir(&outside.0).unwrap().count(), 0, "{name}");
        }
        let dir = Dir::new("cut");
        let whole = archive(&[("a", FILE, "", 0o644, &[7; 4000])]);
        assert!(unpack(&whole[..2000], &dir.0).is_err());
    }

    /// A release on a server of the test's own, which answers as many requests as there are `answers`.
    fn serve(answers: Vec<(&'static str, Vec<u8>)>) -> (String, std::thread::JoinHandle<()>) {
        use std::io::{BufRead, Write};
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}/releases/download/v1/p.tar.gz", listener.local_addr().unwrap());
        let server = std::thread::spawn(move || for (status, body) in answers {
            let (mut stream, _) = listener.accept().unwrap();
            let mut lines = io::BufReader::new(stream.try_clone().unwrap()).lines();
            while lines.next().is_some_and(|line| !line.unwrap().is_empty()) {}
            write!(stream, "HTTP/1.1 {status}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n", body.len()).unwrap();
            stream.write_all(&body).unwrap();
        });
        (url, server)
    }

    fn gzip(bytes: &[u8]) -> Vec<u8> {
        use std::io::Write;
        let mut child = std::process::Command::new("gzip").arg("-c").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        child.stdin.take().unwrap().write_all(bytes).unwrap();
        child.wait_with_output().unwrap().stdout
    }

    #[test]
    fn a_release_build_is_the_build_directory_or_nothing_is() {
        let package = |dir: &Dir, url: Result<String, String>| ReleaseBuild { name: "p".into(), build_dir: dir.0.join(".lake/build"), url };
        let left = |dir: &Dir| {
            let mut names: Vec<_> = fs::read_dir(dir.0.join(".lake")).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).collect();
            names.sort();
            names
        };
        let whole = gzip(&archive(&[("lib/lean/A.olean", FILE, "", 0o644, b"olean")]));
        let dir = Dir::new("release");
        let (url, server) = serve(vec![("200 OK", whole.clone())]);
        // What a killed process left goes.
        fs::create_dir_all(dir.0.join(".lake/leap-release-build/content/lib")).unwrap();
        package(&dir, Ok(url.clone())).fetch().unwrap();
        server.join().unwrap();
        assert_eq!(fs::read(dir.0.join(".lake/build/lib/lean/A.olean")).unwrap(), b"olean");
        assert_eq!(left(&dir), ["build", "leap-release-build.lock"]);
        // One that is there stays, and nothing is asked for.
        fs::write(dir.0.join(".lake/build/mine"), "").unwrap();
        package(&dir, Ok(url)).fetch().unwrap();
        assert!(dir.0.join(".lake/build/mine").exists());

        let link = gzip(&archive(&[("lib", tar::EntryType::Symlink, "/etc", 0o777, b"")]));
        for (name, answer) in [("missing", ("404 Not Found", Vec::new())), ("no-gzip", ("200 OK", b"<html>".to_vec())), ("cut-gzip", ("200 OK", whole[..whole.len() - 9].to_vec())), ("link", ("200 OK", link))] {
            let dir = Dir::new(name);
            let (url, server) = serve(vec![answer]);
            assert!(package(&dir, Ok(url)).fetch().is_err(), "{name}");
            server.join().unwrap();
            assert_eq!(left(&dir), ["leap-release-build.lock"], "{name}");
        }
        let dir = Dir::new("no-release");
        assert_eq!(package(&dir, Err("no release tag".into())).fetch(), Err("no release tag".into()));
        assert!(!dir.0.join(".lake").exists());
    }

    #[test]
    fn only_a_configuration_that_names_the_setting_asks() {
        let dir = Dir::new("asks");
        assert!(may_ask(&dir.0), "its configuration has another name");
        fs::write(dir.0.join("lakefile.toml"), "name = \"p\"\n").unwrap();
        assert!(!may_ask(&dir.0));
        fs::write(dir.0.join("lakefile.toml"), "name = \"p\"\npreferReleaseBuild = true\n").unwrap();
        assert!(may_ask(&dir.0));
    }
}
