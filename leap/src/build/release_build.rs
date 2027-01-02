//! The release builds of packages: a dependency that asks for it (`preferReleaseBuild`) has its build published with the GitHub release of
//! its revision, an archive of its build directory. Stock Lake unpacks it in place of a build of its own (`Lake.Package.optGitHubRelease`),
//! and leap converts the `.olean` files in it like those of a build that stock made here, each checked by its own kernel.
//!
//! Lake tells where the archive is (`LakeOptions`' `release-builds`). Its content is whatever the release's author put there, so that it is
//! unpacked by rules of its own ([`unpack`]) into a directory that nothing reads, which is the build directory once it is whole.

use std::fs::{self, File};
use std::io::{self, Read};
use std::os::unix::ffi::OsStringExt;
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

/// The most that an archive may be, compressed and not, in bytes, and the most files and directories it may have: several times the
/// largest package's.
const MOST_COMPRESSED: u64 = 4 << 30;
const MOST_BYTES: u64 = 16 << 30;
const MOST_ENTRIES: usize = 1_000_000;
/// The most bytes that an entry's long name or its other attributes may have.
const MOST_ATTRIBUTES: u64 = 1 << 20;

/// Whether the configuration of the package in `dir` can ask for its release build: whether it names the setting. One whose configuration
/// file is none of Lake's own two is taken to.
pub(crate) fn may_ask(dir: &Path) -> bool {
    let texts: Vec<Vec<u8>> = ["lakefile.lean", "lakefile.toml"].iter().filter_map(|name| fs::read(dir.join(name)).ok()).collect();
    texts.is_empty() || texts.iter().any(|text| memchr::memmem::find(text, b"preferReleaseBuild").is_some())
}

impl ReleaseBuild {
    /// Make the package's build directory from its archive, unless there is one: another process's, or one that the package's build made.
    /// Whether it did.
    pub(crate) fn fetch(&self) -> Result<bool, String> {
        let url = self.url.as_ref().map_err(Clone::clone)?;
        let (parent, staging) = self.staging()?;
        fs::create_dir_all(parent).map_err(|e| at(parent, e))?;
        let _lock = self.lock()?;
        if self.build_dir.symlink_metadata().is_ok() { return Ok(false); }
        // Of a process that was killed.
        remove(&staging)?;
        let made = self.stage(url, &staging).and_then(|content| match leap_sys::fs::rename_if_new(&content, &self.build_dir) {
            Ok(()) => Ok(true),
            // A build directory that stock Lake made meanwhile, which knows nothing of the lock, is its own.
            Err(libc::EEXIST | libc::ENOTEMPTY) => Ok(false),
            Err(e) => Err(at(&self.build_dir, io::Error::from_raw_os_error(e))),
        });
        let _ = fs::remove_dir_all(&staging);
        made
    }

    /// The build directory's parent, and where a build is unpacked or set aside there.
    fn staging(&self) -> Result<(&Path, PathBuf), String> {
        let parent = self.build_dir.parent().ok_or("its build directory has no parent")?;
        Ok((parent, parent.join("leap-release-build")))
    }

    fn lock(&self) -> Result<super::cache::ExclusiveLock, String> {
        let lock = self.staging()?.0.join("leap-release-build.lock");
        lock_exclusive_path(&lock, false).map_err(|e| at(&lock, e))
    }

    /// Take the build directory that [`ReleaseBuild::fetch`] made away, until [`ReleaseBuild::put_back`]. Whether it is there.
    pub(crate) fn set_aside(&self) -> Result<bool, String> {
        let (_, staging) = self.staging()?;
        let _lock = self.lock()?;
        remove(&staging)?;
        match fs::rename(&self.build_dir, &staging) {
            Ok(()) => Ok(true),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(at(&self.build_dir, e)),
        }
    }

    /// Give the build directory what it lacks of the one that was set aside.
    pub(crate) fn put_back(&self) -> Result<(), String> {
        let (_, staging) = self.staging()?;
        let _lock = self.lock()?;
        add_missing(&staging, &self.build_dir)?;
        remove(&staging)
    }

    /// The archive's content, unpacked under `staging`.
    fn stage(&self, url: &str, staging: &Path) -> Result<PathBuf, String> {
        let (archive, content) = (staging.join("archive"), staging.join("content"));
        fs::create_dir(staging).and_then(|()| fs::create_dir(&content)).map_err(|e| format!("{}: {e}", staging.display()))?;
        // By HTTPS alone, as nothing else tells whose the archive is, but for a server of this machine's own. What brings nearly nothing is
        // given up, and so is a server that says to come back much later.
        let scheme = if is_local(url) { "=http" } else { "=https" };
        let out = curl().args(["--proto", scheme, "--proto-redir", scheme, "--speed-limit", "5000", "--speed-time", super::partial::stalled_after(),
                "--max-time", "1800", "--max-filesize", &MOST_COMPRESSED.to_string(), "--silent", "--fail", "--retry", "3", "--retry-max-time", "60", "--output"])
            .arg(&archive).args(["--", url]).stdin(Stdio::null()).output().map_err(|e| format!("curl: {e}"))?;
        if !out.status.success() { return Err(format!("{url}: {} ({})", String::from_utf8_lossy(&out.stderr).trim(), out.status)); }
        // Its space is free again when it is unpacked, however this process ends.
        let compressed = File::open(&archive).and_then(|file| fs::remove_file(&archive).map(|()| file)).map_err(|e| format!("{}: {e}", archive.display()))?;
        let mut gzip = std::process::Command::new("gzip").args(["--decompress", "--stdout"]).stdin(compressed).stdout(Stdio::piped())
            .stderr(Stdio::null()).spawn().map_err(|e| format!("gzip: {e}"))?;
        let unpacked = unpack(gzip.stdout.take().expect("gzip's output"), &content);
        if unpacked.is_err() { let _ = gzip.kill(); }
        let status = gzip.wait().map_err(|e| format!("gzip: {e}"))?;
        unpacked.map_err(|e| format!("{url}: {e}"))?;
        if !status.success() { return Err(format!("{url}: gzip: {status}")); }
        Ok(content)
    }
}

fn at(path: &Path, e: io::Error) -> String { format!("{}: {e}", path.display()) }

/// Remove what is at `path`, if anything is.
fn remove(path: &Path) -> Result<(), String> {
    let removed = match path.symlink_metadata() {
        Ok(left) if left.is_dir() => fs::remove_dir_all(path),
        Ok(_) => fs::remove_file(path),
        Err(_) => Ok(()),
    };
    removed.map_err(|e| at(path, e))
}

/// Move the files below the directory `from` that `to` lacks there.
fn add_missing(from: &Path, to: &Path) -> Result<(), String> {
    fs::create_dir_all(to).map_err(|e| at(to, e))?;
    for entry in fs::read_dir(from).map_err(|e| at(from, e))? {
        let entry = entry.map_err(|e| at(from, e))?;
        let (from, to) = (entry.path(), to.join(entry.file_name()));
        match leap_sys::fs::rename_if_new(&from, &to) {
            Ok(()) => {}
            Err(libc::EEXIST | libc::ENOTEMPTY) => if from.is_dir() && to.is_dir() { add_missing(&from, &to)?; },
            Err(e) => return Err(at(&to, io::Error::from_raw_os_error(e))),
        }
    }
    Ok(())
}

/// Whether `url` is of an HTTP server of this machine's own: nothing but a port between its address and the path.
fn is_local(url: &str) -> bool {
    url.strip_prefix("http://127.0.0.1:").and_then(|rest| rest.split_once('/'))
        .is_some_and(|(port, _)| !port.is_empty() && port.bytes().all(|b| b.is_ascii_digit()))
}

/// The first `left` bytes of `input`, and an error if it has more.
struct Within<R> { input: R, left: u64 }

impl<R: Read> Read for Within<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.input.read(buf)?;
        self.left = self.left.checked_sub(n as u64).ok_or_else(|| invalid("it is too large".into()))?;
        Ok(n)
    }
}

fn invalid(why: String) -> io::Error { io::Error::new(io::ErrorKind::InvalidData, why) }

/// Unpack the tar archive `input` into the empty directory `dest`: its directories and regular files, each file once and below `dest`. An
/// archive with anything else in it, as a link, is refused. A file keeps its time, as of `tar`, and of its mode whether it is a program.
///
/// The entries are read as they are in the archive (`raw`): the `tar` crate would read an entry's long name, its attributes and the map of a
/// sparse file into memory, however large.
fn unpack(input: impl Read, dest: &Path) -> io::Result<()> {
    let mut archive = tar::Archive::new(Within { input, left: MOST_BYTES });
    let (mut entries, mut kept) = (0usize, 0usize);
    // What the archive says of the next entry before it.
    let mut long_name: Option<Vec<u8>> = None;
    for entry in archive.entries()?.raw(true) {
        let mut entry = entry?;
        entries += 1;
        if entries > MOST_ENTRIES { return Err(invalid("it has too many entries".into())); }
        let kind = entry.header().entry_type();
        if kind.is_gnu_longname() || kind.is_pax_local_extensions() {
            if entry.size() > MOST_ATTRIBUTES { return Err(invalid("an entry's name is too long".into())); }
            let mut text = Vec::new();
            entry.read_to_end(&mut text)?;
            if text.len() as u64 != entry.size() { return Err(invalid("it is cut short".into())); }
            if kind.is_gnu_longname() {
                if text.last() == Some(&0) { text.pop(); }
                long_name = Some(text);
            } else {
                for attribute in tar::PaxExtensions::new(&text) {
                    let attribute = attribute?;
                    match attribute.key_bytes() {
                        b"path" => long_name = Some(attribute.value_bytes().to_vec()),
                        b"size" => return Err(invalid("an entry has a size beside its own".into())),
                        key if key.starts_with(b"GNU.sparse.") => return Err(invalid("an entry is a sparse file".into())),
                        _ => {}
                    }
                }
            }
            continue;
        }
        // Of the archive as a whole, such as the commit it was made from.
        if kind.is_pax_global_extensions() { continue; }
        let named = match long_name.take() {
            Some(name) => PathBuf::from(std::ffi::OsString::from_vec(name)),
            None => entry.path()?.into_owned(),
        };
        let refused = |why: &str| invalid(format!("its entry {} {why}", named.display()));
        let mut path = PathBuf::new();
        for part in named.components() {
            match part {
                Component::Normal(part) => path.push(part),
                Component::CurDir => {}
                _ => return Err(refused("is not below the build directory")),
            }
        }
        // Each directory above it is one that was made here: nothing here is a link.
        let out = dest.join(&path);
        if kind.is_dir() {
            fs::create_dir_all(&out)?;
        } else if kind.is_file() {
            let parent = path.parent().ok_or_else(|| refused("has no name"))?;
            fs::create_dir_all(dest.join(parent))?;
            let header = entry.header();
            let (program, time) = (header.mode()? & 0o100 != 0, header.mtime()?);
            let mut file = File::options().write(true).create_new(true).mode(if program { 0o755 } else { 0o644 }).open(&out)?;
            if io::copy(&mut entry, &mut file)? != entry.size() { return Err(refused("is cut short")); }
            if let Some(time) = std::time::UNIX_EPOCH.checked_add(std::time::Duration::from_secs(time)) { file.set_modified(time)?; }
        } else {
            return Err(refused("is neither a file nor a directory"));
        }
        kept += 1;
    }
    // What follows the archive's end is read, so that its compression is checked to the end.
    io::copy(&mut archive.into_inner(), &mut io::sink())?;
    if kept == 0 || long_name.is_some() { return Err(invalid("it is empty or cut short".into())); }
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

    #[test]
    fn a_long_name_is_read_as_the_archive_has_it_and_held_to_the_same_rules() {
        const LONG: tar::EntryType = tar::EntryType::GNULongName;
        const PAX: tar::EntryType = tar::EntryType::XHeader;
        let long = format!("lib/{}/A.olean", "a".repeat(120));
        let pax = |key: &str, value: &str| {
            let rest = format!(" {key}={value}\n");
            let len = (1..).find(|len: &usize| len.to_string().len() + rest.len() == *len).unwrap();
            format!("{len}{rest}").into_bytes()
        };
        for (name, entries) in [
            ("gnu", vec![("././@LongLink", LONG, "", 0o644, [long.as_bytes(), b"\0"].concat()), ("short", FILE, "", 0o644, b"x".to_vec())]),
            ("pax", vec![("global", tar::EntryType::XGlobalHeader, "", 0o644, pax("comment", "c")), ("attributes", PAX, "", 0o644, pax("path", &long)), ("short", FILE, "", 0o644, b"x".to_vec())]),
        ] {
            let dir = Dir::new(name);
            let entries: Vec<_> = entries.iter().map(|(n, k, l, m, c)| (*n, *k, *l, *m, &c[..])).collect();
            unpack(&archive(&entries)[..], &dir.0).unwrap();
            assert_eq!(fs::read(dir.0.join(&long)).unwrap(), b"x", "{name}");
            assert!(!dir.0.join("short").exists());
        }
        let file = ("short", FILE, "", 0o644, b"x".to_vec());
        for (name, before) in [
            ("gnu-out", ("././@LongLink", LONG, "", 0o644, b"../../evil\0".to_vec())),
            ("pax-out", ("attributes", PAX, "", 0o644, pax("path", "/tmp/evil"))),
            ("pax-size", ("attributes", PAX, "", 0o644, pax("size", "5"))),
            ("pax-sparse", ("attributes", PAX, "", 0o644, pax("GNU.sparse.major", "1"))),
            ("sparse", ("sparse", tar::EntryType::GNUSparse, "", 0o644, Vec::new())),
            ("name-too-long", ("././@LongLink", LONG, "", 0o644, vec![b'a'; MOST_ATTRIBUTES as usize + 1])),
        ] {
            let dir = Dir::new(name);
            let content = dir.0.join("content");
            fs::create_dir(&content).unwrap();
            let entries: Vec<_> = [&before, &file].into_iter().map(|(n, k, l, m, c)| (*n, *k, *l, *m, &c[..])).collect();
            assert!(unpack(&archive(&entries)[..], &content).is_err(), "{name}");
            assert_eq!(fs::read_dir(&content).unwrap().count(), 0, "{name}");
        }
    }

    #[test]
    fn an_archive_without_a_file_or_directory_is_no_build() {
        for (name, entry) in [("global", ("g", tar::EntryType::XGlobalHeader)), ("name", ("././@LongLink", tar::EntryType::GNULongName))] {
            let dir = Dir::new(&format!("no-file-{name}"));
            assert!(unpack(&archive(&[(entry.0, entry.1, "", 0o644, b"")])[..], &dir.0).is_err(), "{name}");
        }
        let dir = Dir::new("dangling");
        assert!(unpack(&archive(&[("a", FILE, "", 0o644, b"x"), ("././@LongLink", tar::EntryType::GNULongName, "", 0o644, b"b\0")])[..], &dir.0).is_err());
    }

    #[test]
    fn only_a_server_of_this_machine_speaks_http() {
        assert!(is_local("http://127.0.0.1:8080/releases/download/v1/p.tar.gz"));
        for url in ["https://github.com/a/b", "http://github.com/a/b", "http://127.0.0.1:@evil.com/a", "http://127.0.0.1:80@evil.com/a", "http://127.0.0.1:80",
            "http://127.0.0.1.evil.com:80/a", "http://127.0.0.1:/a"] { assert!(!is_local(url), "{url}"); }
    }

    /// An archive is read to its last byte, also behind its end, and no further than the most it may have.
    #[test]
    fn what_follows_the_end_of_an_archive_counts_too() {
        let mut read = Vec::new();
        assert!(Within { input: io::repeat(0).take(11), left: 10 }.read_to_end(&mut read).is_err());
        read.clear();
        Within { input: io::repeat(0).take(10), left: 10 }.read_to_end(&mut read).unwrap();
        struct Counted<'a, R>(R, &'a std::cell::Cell<u64>);
        impl<R: Read> Read for Counted<'_, R> {
            fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> { let n = self.0.read(buf)?; self.1.set(self.1.get() + n as u64); Ok(n) }
        }
        let dir = Dir::new("trailing");
        let (whole, count) = (archive(&[("a", FILE, "", 0o644, b"x")]), std::cell::Cell::new(0));
        unpack(Counted((&whole[..]).chain(io::repeat(0).take(1 << 20)), &count), &dir.0).unwrap();
        assert_eq!(count.get(), whole.len() as u64 + (1 << 20));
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
        // What a killed process left goes, whatever it is.
        fs::create_dir(dir.0.join(".lake")).unwrap();
        fs::write(dir.0.join(".lake/leap-release-build"), "").unwrap();
        assert_eq!(package(&dir, Ok(url.clone())).fetch(), Ok(true));
        server.join().unwrap();
        assert_eq!(fs::read(dir.0.join(".lake/build/lib/lean/A.olean")).unwrap(), b"olean");
        assert_eq!(left(&dir), ["build", "leap-release-build.lock"]);
        // One that is there stays, and nothing is asked for.
        fs::write(dir.0.join(".lake/build/mine"), "").unwrap();
        assert_eq!(package(&dir, Ok(url.clone())).fetch(), Ok(false));
        assert!(dir.0.join(".lake/build/mine").exists());
        // Set aside, it gives back what the build that was made meanwhile lacks, and no more.
        let build = package(&dir, Ok(url));
        fs::create_dir(dir.0.join(".lake/build/ffi")).unwrap();
        fs::write(dir.0.join(".lake/build/ffi/released.o"), "released").unwrap();
        assert_eq!((build.set_aside(), build.build_dir.exists()), (Ok(true), false));
        fs::create_dir_all(dir.0.join(".lake/build/ffi")).unwrap();
        for (file, content) in [("ffi/made.o", "made"), ("mine", "made")] { fs::write(dir.0.join(".lake/build").join(file), content).unwrap(); }
        build.put_back().unwrap();
        for (file, content) in [("ffi/made.o", "made"), ("mine", "made"), ("ffi/released.o", "released"), ("lib/lean/A.olean", "olean")] {
            assert_eq!(fs::read_to_string(dir.0.join(".lake/build").join(file)).unwrap(), content, "{file}");
        }
        assert_eq!(left(&dir), ["build", "leap-release-build.lock"]);
        fs::remove_dir_all(dir.0.join(".lake/build")).unwrap();
        assert_eq!(build.set_aside(), Ok(false));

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
