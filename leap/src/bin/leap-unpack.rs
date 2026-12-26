//! Extract one published leap tar.zst into a private, empty staging directory.
#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::fs::{self, File};
use std::io::{self, BufRead, Read};
use std::os::unix::fs::{OpenOptionsExt, symlink};
use std::path::{Component, Path, PathBuf};

fn invalid(reason: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, reason)
}

fn relative(path: &Path) -> bool {
    !path.as_os_str().is_empty() && path.components().all(|c| matches!(c, Component::Normal(_)))
}

fn unpack(input: impl Read, dest: &Path) -> io::Result<()> {
    if !dest.symlink_metadata()?.is_dir() || fs::read_dir(dest)?.next().is_some() {
        return Err(invalid("expected an empty staging directory"));
    }
    let mut decoder = zstd::Decoder::new(input)?.single_frame();
    decoder.window_log_max(27)?;
    let mut archive = tar::Archive::new(decoder);
    // GNU tar emits the release directory and each parent before its children.
    // Only descend into directories we made. No write can follow a link.
    let mut dirs = HashSet::new();
    let mut files = HashSet::new();
    let mut links = Vec::new();
    for entry in archive.entries()? {
        let mut entry = entry?;
        let path = entry.path()?.into_owned();
        if !relative(&path) {
            return Err(invalid("invalid release path"));
        }
        let parent = path.parent().unwrap();
        let kind = entry.header().entry_type();
        if dirs.is_empty() {
            if !kind.is_dir() || !parent.as_os_str().is_empty() {
                return Err(invalid("expected a release directory"));
            }
        } else if !dirs.contains(parent) {
            return Err(invalid("unknown parent directory"));
        }
        let out = dest.join(&path);
        if kind.is_dir() {
            fs::create_dir(out)?;
            dirs.insert(path);
        } else if kind.is_file() {
            let mode = entry.header().mode()? & 0o755;
            let mut file = File::options().create_new(true).write(true).mode(mode).open(out)?;
            if io::copy(&mut entry, &mut file)? != entry.size() {
                return Err(invalid("short release file"));
            }
            files.insert(path);
        } else if kind.is_hard_link() || kind.is_symlink() {
            let target = entry.link_name()?.ok_or_else(|| invalid("missing link target"))?.into_owned();
            if !relative(&target) {
                return Err(invalid("invalid link target"));
            }
            if kind.is_hard_link() {
                if !files.contains(&target) {
                    return Err(invalid("hard link must refer to an earlier file"));
                }
                fs::hard_link(dest.join(target), out)?;
                files.insert(path);
            } else {
                // bin/lake, bin/lean and bin/leap can precede bin/leap-elab.
                links.push((path, target));
            }
        } else {
            return Err(invalid("unexpected release entry type"));
        }
    }
    // tar stops after the first zero block. Require the second and consume
    // all padding, including the zstd frame checksum, before reporting success.
    let mut decoder = archive.into_inner();
    let mut padding = 0;
    let mut buf = [0; 8192];
    loop {
        let n = decoder.read(&mut buf)?;
        if n == 0 { break; }
        if buf[..n].iter().any(|&b| b != 0) {
            return Err(invalid("data after tar end"));
        }
        padding += n;
    }
    if files.is_empty() || padding < 512 || padding % 512 != 0 || !decoder.finish().fill_buf()?.is_empty() {
        return Err(invalid("incomplete or trailing release data"));
    }
    for (path, target) in links {
        if !files.contains(&path.parent().unwrap().join(&target)) {
            return Err(invalid("symbolic link must refer to a release file"));
        }
        symlink(target, dest.join(path))?;
    }
    Ok(())
}

fn run() -> io::Result<()> {
    let args: Vec<PathBuf> = std::env::args_os().skip(1).map(PathBuf::from).collect();
    let [archive, dest] = args.as_slice() else {
        return Err(invalid("usage: leap-unpack ARCHIVE DIRECTORY"));
    };
    unpack(File::open(archive)?, dest)
}

fn main() -> std::process::ExitCode {
    match run() {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("leap-unpack: {e}");
            std::process::ExitCode::FAILURE
        }
    }
}
