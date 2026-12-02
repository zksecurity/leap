//! Module artifacts ([design](../../ideas/module-artifacts.md)): one file per module the build made, the only form in
//! which another process imports it. A header (the module, its origin, its import closure with each import's artifact
//! hash), a directory of sections (kind, offset, length, BLAKE3 of the bytes) and the sections, each at a 64-byte
//! boundary, the Lean entries region at a page boundary so that it maps in place. The artifact's hash is BLAKE3 over
//! the header and the directory, which name every section's hash: it pins every byte of the artifact and, through the
//! manifest, its imports' artifacts. Artifacts are named by their hash in a store directory and replaced only by
//! rename, so a mapped artifact never changes. A store's files are checked against their hashes where they enter it
//! from elsewhere ([`Artifact::verify`]: a dependency set's write, a checkpoint's restore); readers of a store take
//! its files as named, so a build maps its dependencies' sections without reading them, and the kernel checks its own
//! section when it imports one.
use std::{io::{self, Write}, path::{Path, PathBuf}};

const MAGIC: &[u8; 8] = b"leapmod\0";
/// The layout of the container and of every section's encoding.
const VERSION: u32 = 2;
/// The Lean version (`elab/lean-meta/lean-toolchain`), NUL-padded.
const LEAN: &[u8; 8] = &{
    let (v, mut a, mut i) = (env!("LEAN_VERSION").as_bytes(), [0u8; 8], 0);
    while i < v.len() {
        a[i] = v[i];
        i += 1;
    }
    a
};
const ALIGN: usize = 64;
const PAGE: usize = 4096;

pub type Hash = [u8; 32];

/// What each encoding of an artifact's content writes for its fixtures, as BLAKE3 hashes of the bytes: the container
/// (header, manifest, directory), the Lean entries region, the constants, the records, the module data and the kernel
/// section. Each encoding's test (`build::format_fixtures`'s, and the kernel section's beside the kernel worker) writes its
/// fixtures and fails until its hash here is the bytes'; the fixtures cover every case of their encoding. The hashes
/// are the artifacts' format: a change that keeps the bytes keeps it, one that changes them makes every dependency set
/// of the old format unreadable (`bench/remote/artifact-format.py`).
pub const FORMAT: [(&str, &str); 6] = [
    ("container", "5c7f930415bba2c82c8bb532445c462c5ec871eb7bd2b8f773c09ee6a3b84b78"),
    ("entries", "00778030c8f12cc250dce4f23ba9e33ad61487d35c75132ee057ee85d5bcb682"),
    ("constants", "e7308e45322134fd0d0abaa24f05c8ce169a811ac3c9c531e708da1ec3d12542"),
    ("records", "8d8056c5b0352dd7b53f964329715c3f4c177a931988395eee91a5d8d73bc57d"),
    ("module", "ef773ea0d975e4f35e3d6f1e4966c662c4589a7a18b37389994b9e0d5d015f7e"),
    ("kernel", "389a12c32fa3478993641e9f211e2392efef3d4accb12577918bf8c8fa28f113"),
];

/// The digest of the artifacts' format: the Lean version the stack implements, the container's version and [`FORMAT`].
fn format_digest() -> blake3::Hash {
    let mut h = blake3::Hasher::new();
    h.update(b"leap module artifacts");
    h.update(LEAN);
    h.update(&VERSION.to_le_bytes());
    for (encoding, bytes) in FORMAT {
        h.update(encoding.as_bytes());
        h.update(bytes.as_bytes());
    }
    h.finalize()
}

/// The format's digest ([`format_digest`], which a test checks): what tools without BLAKE3 read of a revision's format
/// (`bench/remote/artifact-format.py`).
pub const FORMAT_DIGEST: &str = "c7ea616e7a8814dac4f360776280012033016616275cbd141bca090efd553e78";

/// The toolchain identity every kernel section of the build names and every dependency set records: its format's
/// digest.
pub fn toolchain() -> Hash {
    *format_digest().as_bytes()
}

#[test]
fn the_format_digest_is_recorded() {
    let digest = format_digest().to_hex().to_string();
    assert_eq!(FORMAT_DIGEST, digest, "FORMAT changed: set FORMAT_DIGEST to {digest}");
}

/// Check the fixture bytes of `encoding` against [`FORMAT`].
pub fn assert_format(encoding: &str, bytes: &[u8]) {
    let recorded = FORMAT.iter().find(|(e, _)| *e == encoding).unwrap_or_else(|| panic!("no format entry {encoding}")).1;
    let actual = blake3::hash(bytes).to_hex().to_string();
    assert_eq!(recorded, actual, "the {encoding} encoding writes other bytes for its fixtures: a format change; set its FORMAT entry to {actual}");
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
#[repr(u32)]
pub enum Section {
    /// The module's constants with their recursion data (`build::write::Writer::checkpoint`).
    Constants = 1,
    /// The elaboration-data records (`record_bin` binary format).
    Records = 2,
    /// The compacted region of Lean objects the meta layer exports for `.olean` parts: extension entries without records.
    Entries = 3,
    /// The module's parser entries, visibility, auxiliary renaming and recursion metadata.
    Module = 4,
    /// The kernel's section: the module's committed declarations, which leap-kernel writes and reads.
    Kernel = 5,
    /// The compacted region of Lean objects the meta layer exports for IR (`.ir` extension entries, page-aligned so it maps lazily).
    Ir = 6,
    /// Reserved optional page-aligned section for shared imported extension states (ignored by readers when absent).
    States = 7,
}

const SECTIONS: [Section; 7] = [
    Section::Constants, Section::Records, Section::Entries, Section::Module, Section::Kernel,
    Section::Ir, Section::States,
];

impl Section {
    fn of(code: u32) -> Option<Section> {
        SECTIONS.into_iter().find(|&s| s as u32 == code)
    }
    fn align(self) -> usize {
        if matches!(self, Section::Entries | Section::Ir | Section::States) { PAGE } else { ALIGN }
    }
}

/// How the module's content came to be.
#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
#[repr(u8)]
pub enum Origin {
    /// Elaborated from source and checked by the kernel.
    Built = 0,
    /// Stock's declarations, records and extension entries, standing in for a module the stack failed to build; the
    /// kernel checked the declarations.
    StandIn = 1,
    /// Stock's declarations of a dependency the build does not make, which the kernel took as trusted.
    Bootstrap = 2,
}

/// An import in a module's closure.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Import {
    pub module: String,
    pub hash: Hash,
    /// The import's artifact is a stand-in's ([`Origin::StandIn`]).
    pub stand_in: bool,
}

/// One source import, in declaration order, with its visibility and phase.
#[derive(Clone, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub struct DirectImport {
    pub module: String,
    pub public: bool,
    pub all: bool,
    pub meta: bool,
}

/// What an artifact says about its module, before its manifest and sections.
#[derive(Clone, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub struct Header {
    pub module: String,
    pub origin: Origin,
    /// The identity of the environment of modules the build did not make, which every module of the build imports.
    pub base: Hash,
    pub direct: Vec<DirectImport>,
}

/// The module's import closure among the build's modules, in canonical order (Kahn's topological order of the import
/// graph, ties broken by module name): the artifact's manifest, after its header.
pub type Manifest = Vec<Import>;

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
struct Entry {
    section: Section,
    offset: usize,
    len: usize,
    hash: Hash,
}

struct W(Vec<u8>);

impl W {
    fn u32(&mut self, x: u32) { self.0.extend_from_slice(&x.to_le_bytes()); }
    fn u64(&mut self, x: u64) { self.0.extend_from_slice(&x.to_le_bytes()); }
    fn bytes(&mut self, b: &[u8]) { self.0.extend_from_slice(b); }
    fn str(&mut self, s: &str) {
        self.u32(u32::try_from(s.len()).expect("a module name below 4 GiB"));
        self.bytes(s.as_bytes());
        self.pad(8);
    }
    fn pad(&mut self, align: usize) {
        let n = self.0.len().next_multiple_of(align);
        self.0.resize(n, 0);
    }
}

/// The header, manifest and directory. Payloads can be written from their producer buffers.
fn directory(header: &Header, manifest: &[Import], sections: &[(Section, &[u8])]) -> (Vec<u8>, Vec<Entry>) {
    let mut w = W(Vec::new());
    w.bytes(MAGIC);
    w.u32(VERSION);
    w.u32(0); // the header length, below
    w.bytes(LEAN);
    w.bytes(&[header.origin as u8, 0, 0, 0, 0, 0, 0, 0]);
    w.bytes(&header.base);
    w.str(&header.module);
    w.u32(u32::try_from(header.direct.len()).expect("direct import count"));
    for i in &header.direct {
        w.u32(u32::from(i.public) | u32::from(i.all) << 1 | u32::from(i.meta) << 2);
        w.str(&i.module);
    }
    w.u32(u32::try_from(manifest.len()).expect("import closure length"));
    for i in manifest {
        w.bytes(&i.hash);
        w.u32(u32::from(i.stand_in));
        w.str(&i.module);
    }
    w.u32(sections.len() as u32);
    w.u32(0);
    let directory = w.0.len();
    let header_len = directory + sections.len() * 56;
    let mut offset = header_len;
    let mut entries = Vec::with_capacity(sections.len());
    for &(section, bytes) in sections {
        assert!(entries.iter().all(|e: &Entry| e.section != section), "section {section:?} twice");
        offset = offset.next_multiple_of(section.align());
        entries.push(Entry { section, offset, len: bytes.len(), hash: *blake3::hash(bytes).as_bytes() });
        offset += bytes.len();
    }
    for e in &entries {
        w.u32(e.section as u32);
        w.u32(0);
        w.u64(e.offset as u64);
        w.u64(e.len as u64);
        w.bytes(&e.hash);
    }
    assert_eq!(w.0.len(), header_len);
    w.0[12..16].copy_from_slice(&u32::try_from(header_len).expect("module header below 4 GiB").to_le_bytes());
    (w.0, entries)
}

fn write_image(out: &mut impl Write, header: &[u8], entries: &[Entry], sections: &[(Section, &[u8])]) -> io::Result<()> {
    out.write_all(header)?;
    let mut end = header.len();
    for (entry, (_, bytes)) in entries.iter().zip(sections) {
        out.write_all(&[0; PAGE][..entry.offset - end])?;
        out.write_all(bytes)?;
        end = entry.offset + entry.len;
    }
    out.flush()
}

/// The path of the artifact with hash `hash` in the store `dir`.
pub fn path(dir: &Path, hash: &Hash) -> PathBuf {
    dir.join(format!("{}.oleap", hex(hash)))
}

pub fn hex(hash: &Hash) -> String {
    blake3::Hash::from_bytes(*hash).to_hex().to_string()
}

pub fn of_hex(s: &str) -> Result<Hash, String> {
    blake3::Hash::from_hex(s).map(|h| *h.as_bytes()).map_err(|e| format!("artifact hash {s}: {e}"))
}

/// Store the artifact of `header` and `manifest` with `sections` in `dir` under its hash, which it returns. An
/// artifact of that hash already there has these bytes and stays.
pub fn store(dir: &Path, header: &Header, manifest: &[Import], sections: &[(Section, &[u8])]) -> std::io::Result<Hash> {
    let (header, entries) = directory(header, manifest, sections);
    let hash = *blake3::hash(&header).as_bytes();
    let path = path(dir, &hash);
    if path.try_exists()? { return Ok(hash); }
    std::fs::create_dir_all(dir)?;
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let (temp, file) = loop {
        let i = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let temp = dir.join(format!(".module-{}-{i}", std::process::id()));
        match std::fs::File::create_new(&temp) {
            Ok(file) => break (temp, file),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    };
    let result = write_image(&mut io::BufWriter::new(file), &header, &entries, sections)
        .and_then(|()| std::fs::rename(&temp, path));
    if let Err(e) = result {
        let _ = std::fs::remove_file(&temp);
        return Err(e);
    }
    Ok(hash)
}

/// A mapped artifact.
pub struct Artifact {
    pub path: PathBuf,
    pub file: std::fs::File,
    map: memmap2::Mmap,
    /// The hash it is named by.
    pub hash: Hash,
    pub header: Header,
    directory: Directory,
}

/// Where an artifact's manifest begins, where its header and directory end, and its directory: read once, so that a
/// reader that keeps it maps the artifact again without reading its header ([`Artifact::remap`]).
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Directory {
    manifest_at: usize,
    header_len: usize,
    entries: Vec<Entry>,
}

struct R<'a> {
    b: &'a [u8],
    at: usize,
}

impl<'a> R<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let end = self.at.checked_add(n).filter(|&e| e <= self.b.len()).ok_or("artifact header truncated")?;
        let s = &self.b[self.at..end];
        self.at = end;
        Ok(s)
    }
    fn u32(&mut self) -> Result<u32, String> { Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap())) }
    fn u64(&mut self) -> Result<u64, String> { Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap())) }
    fn hash(&mut self) -> Result<Hash, String> { Ok(self.take(32)?.try_into().unwrap()) }
    fn str(&mut self) -> Result<String, String> {
        let n = self.u32()? as usize;
        let s = std::str::from_utf8(self.take(n)?).map_err(|e| format!("artifact name: {e}"))?.to_string();
        self.take(self.at.next_multiple_of(8) - self.at)?;
        Ok(s)
    }
}

/// An artifact's mapping reads only the pages its readers touch: a build maps a dependency's artifact to read a few of
/// its sections, so readahead around each fault would read most of the artifact into the page cache. A section read
/// whole is requested whole ([`Artifact::section`]).
fn advise(map: &memmap2::Mmap) -> io::Result<()> {
    map.advise(memmap2::Advice::Random)
}

impl Artifact {
    /// Map the artifact with hash `hash` in the store `dir`.
    pub fn open(dir: &Path, hash: &Hash) -> Result<Artifact, String> {
        Self::map(&path(dir, hash), hash)
    }

    /// Map the artifact at `path`, named by `hash`, checking that its header parses and that every section lies in the
    /// file; its bytes are taken as named ([`Artifact::verify`] checks them).
    pub fn map(path: &Path, hash: &Hash) -> Result<Artifact, String> {
        let fail = |e: String| format!("{}: {e}", path.display());
        let file = std::fs::File::open(path).map_err(|e| fail(e.to_string()))?;
        // SAFETY: artifacts are replaced only by rename, never written in place.
        let map = unsafe { memmap2::Mmap::map(&file) }.map_err(|e| fail(e.to_string()))?;
        advise(&map).map_err(|e| fail(e.to_string()))?;
        let (header, manifest_at, entries, header_len) = Self::read_header(&map, &map, 0, map.len()).map_err(fail)?;
        Ok(Artifact { path: path.to_path_buf(), file, map, hash: *hash, header, directory: Directory { manifest_at, header_len, entries } })
    }

    /// The header and directory of the artifact at `path`, read without mapping it, for [`Artifact::remap`]: a build
    /// reads every dependency's header and maps the few artifacts whose sections it reads.
    pub fn header(path: &Path) -> Result<(Header, Directory), String> {
        use std::os::unix::fs::FileExt;
        use std::os::fd::AsRawFd;
        let fail = |e: String| format!("{}: {e}", path.display());
        let file = std::fs::File::open(path).map_err(|e| fail(e.to_string()))?;
        // Only the pages read: readahead around them would read the artifact's first sections into the page cache.
        let advice = unsafe { libc::posix_fadvise(file.as_raw_fd(), 0, 0, libc::POSIX_FADV_RANDOM) };
        if advice != 0 { return Err(fail(io::Error::from_raw_os_error(advice).to_string())); }
        let len = file.metadata().map_err(|e| fail(e.to_string()))?.len() as usize;
        let read = |at: usize, n: usize| -> Result<Vec<u8>, String> {
            let mut b = vec![0; n];
            file.read_exact_at(&mut b, at as u64).map_err(|e| fail(e.to_string()))?;
            Ok(b)
        };
        // The header's first page and the directory at its end; the manifest between them, a module's import closure,
        // is not read. The header's length follows the magic and the format version.
        let mut head = read(0, len.min(PAGE))?;
        let header_len = head.get(12..16).map_or(0, |l| u32::from_le_bytes(l.try_into().unwrap()) as usize).min(len);
        if head.len() < header_len && Self::read_head(&head).is_err() {
            // Direct imports past the first page.
            head = read(0, header_len)?;
        }
        let tail_at = header_len.saturating_sub(8 + 56 * SECTIONS.len());
        let tail = if header_len <= head.len() { head[tail_at..header_len].to_vec() } else { read(tail_at, header_len - tail_at)? };
        let (header, manifest_at, entries, header_len) = Self::read_header(&head, &tail, tail_at, len).map_err(fail)?;
        Ok((header, Directory { manifest_at, header_len, entries }))
    }

    /// Map the artifact at `path`, named by `hash`, whose header and directory an earlier read took ([`Artifact::header`],
    /// [`Artifact::directory`]).
    pub fn remap(path: &Path, hash: &Hash, header: &Header, directory: &Directory) -> Result<Artifact, String> {
        let fail = |e: String| format!("{}: {e}", path.display());
        let file = std::fs::File::open(path).map_err(|e| fail(e.to_string()))?;
        // SAFETY: artifacts are replaced only by rename, never written in place.
        let map = unsafe { memmap2::Mmap::map(&file) }.map_err(|e| fail(e.to_string()))?;
        advise(&map).map_err(|e| fail(e.to_string()))?;
        let end = directory.entries.last().map_or(directory.header_len, |e| e.offset + e.len);
        if map.len() != end { return Err(fail(format!("{} bytes, not the {end} its directory names", map.len()))); }
        Ok(Artifact { path: path.to_path_buf(), file, map, hash: *hash, header: header.clone(), directory: directory.clone() })
    }

    /// The artifact's directory, for [`Artifact::remap`].
    pub fn directory(&self) -> &Directory {
        &self.directory
    }

    /// Check that the header and directory hash to the artifact's name and every section to its directory entry.
    pub fn verify(&self) -> Result<(), String> {
        let hash = *blake3::hash(&self.map[..self.directory.header_len]).as_bytes();
        if hash != self.hash {
            return Err(format!("{}: its header hashes to {}", self.path.display(), hex(&hash)));
        }
        for e in &self.directory.entries {
            if blake3::hash(&self.map[e.offset..e.offset + e.len]).as_bytes() != &e.hash {
                return Err(format!("{}: {:?} content hash mismatch", self.path.display(), e.section));
            }
        }
        Ok(())
    }

    /// The artifact's manifest.
    pub fn manifest(&self) -> Result<Manifest, String> {
        let mut r = R { b: &self.map[..self.directory.header_len], at: self.directory.manifest_at };
        let n = r.u32()?;
        let manifest = (0..n).map(|_| {
            let hash = r.hash()?;
            let flags = r.u32()?;
            if flags > 1 { return Err(format!("import flags {flags}")); }
            Ok(Import { module: r.str()?, hash, stand_in: flags != 0 })
        }).collect::<Result<Manifest, String>>()?;
        let directory_at = self.directory.header_len - 8 - 56 * self.directory.entries.len();
        if r.at != directory_at { return Err(format!("{}: its manifest ends at {}, not at the directory, {directory_at}", self.path.display(), r.at)); }
        Ok(manifest)
    }

    /// The header, where its manifest begins, the directory and the header's length, of the file of `len` bytes that
    /// `head` begins, `tail` holding its bytes from `tail_at` to at least the header's end. The directory ends the header,
    /// so it is read from the header's end and the manifest between them is not touched: a module's import closure is
    /// large, and a build reads its dependencies' headers alone ([`Artifact::manifest`] reads it).
    fn read_header(head: &[u8], tail: &[u8], tail_at: usize, len: usize) -> Result<(Header, usize, Vec<Entry>, usize), String> {
        let (header, manifest_at, header_len) = Self::read_head(head)?;
        if header_len > len { return Err("artifact header length exceeds file".into()); }
        // The directory: its section count and a reserved word, then 56 bytes per section, up to the header's end. Of the
        // section counts the format allows, exactly one reads back as a directory that lays out the whole file.
        let directories: Vec<Vec<Entry>> = (1..=SECTIONS.len())
            .filter_map(|n| Self::read_directory(tail, tail_at, len, header_len, n, manifest_at).ok()).collect();
        let [entries] = <[Vec<Entry>; 1]>::try_from(directories).map_err(|d| format!("{} readings of the section directory", d.len()))?;
        Ok((header, manifest_at, entries, header_len))
    }

    /// The header up to its manifest, where the manifest begins and the header's length, from `b`, which begins the
    /// file and holds at least that much of it.
    fn read_head(b: &[u8]) -> Result<(Header, usize, usize), String> {
        let mut r = R { b, at: 0 };
        if r.take(8)? != MAGIC { return Err("not a module artifact".into()); }
        let version = r.u32()?;
        if version != VERSION { return Err(format!("artifact format {version}, not {VERSION}")); }
        let header_len = r.u32()? as usize;
        r.b = &b[..header_len.min(b.len())];
        if r.take(8)? != LEAN { return Err("an artifact of another Lean version".into()); }
        let origin = match r.take(8)?[0] {
            0 => Origin::Built,
            1 => Origin::StandIn,
            2 => Origin::Bootstrap,
            o => return Err(format!("artifact origin {o}")),
        };
        let base = r.hash()?;
        let module = r.str()?;
        let mut direct = Vec::new();
        for _ in 0..r.u32()? {
            let flags = r.u32()?;
            if flags > 7 { return Err(format!("direct import flags {flags}")); }
            direct.push(DirectImport { module: r.str()?, public: flags & 1 != 0, all: flags & 2 != 0, meta: flags & 4 != 0 });
        }
        Ok((Header { module, origin, base, direct }, r.at, header_len))
    }

    /// The directory of `n` sections that ends the header of `header_len` bytes of a file of `len` bytes, after the
    /// manifest at `manifest_at`, from `tail`, the file's bytes from `tail_at`: when it reads back as one, its sections
    /// lie in order from the header to the file's end.
    fn read_directory(tail: &[u8], tail_at: usize, len: usize, header_len: usize, n: usize, manifest_at: usize) -> Result<Vec<Entry>, String> {
        let at = header_len.checked_sub(8 + 56 * n).filter(|&at| at >= manifest_at + 4 && at >= tail_at).ok_or("no room for the directory")?;
        let mut r = R { b: tail.get(..header_len - tail_at).ok_or("artifact header truncated")?, at: at - tail_at };
        if r.u32()? as usize != n || r.u32()? != 0 { return Err("not the directory's count".into()); }
        let mut entries: Vec<Entry> = Vec::new();
        let mut end = header_len;
        for _ in 0..n {
            let code = r.u32()?;
            let section = Section::of(code).ok_or_else(|| format!("section kind {code}"))?;
            if r.u32()? != 0 { return Err("a directory entry's reserved word".into()); }
            let offset = usize::try_from(r.u64()?).map_err(|_| "section offset overflow")?;
            let size = usize::try_from(r.u64()?).map_err(|_| "section length overflow")?;
            let hash = r.hash()?;
            if Some(offset) != end.checked_next_multiple_of(section.align()) || offset.checked_add(size).is_none_or(|end| end > len) {
                return Err(format!("section {section:?} at {offset}+{size} outside the file"));
            }
            if entries.iter().any(|e| e.section == section) { return Err(format!("section {section:?} twice")); }
            end = offset + size;
            entries.push(Entry { section, offset, len: size, hash });
        }
        if end != len { return Err("trailing module artifact bytes".into()); }
        Ok(entries)
    }

    fn entry(&self, section: Section) -> Result<&Entry, String> {
        self.directory.entry(section).map_err(|e| format!("{}: {e}", self.path.display()))
    }

    /// The bytes of `section`, requesting the whole section into page cache.
    pub fn section(&self, section: Section) -> Result<&[u8], String> {
        let e = self.entry(section)?;
        // Its caller reads it whole: one request for its pages, as the mapping reads no further than a fault.
        if e.len > 0 {
            let start = e.offset - e.offset % PAGE;
            self.map.advise_range(memmap2::Advice::WillNeed, start, e.offset + e.len - start).map_err(|err| err.to_string())?;
        }
        Ok(&self.map[e.offset..e.offset + e.len])
    }

    /// The bytes of `section` without requesting the whole section into page cache (for sparse header/index reads).
    pub fn section_lazy(&self, section: Section) -> Result<&[u8], String> {
        let e = self.entry(section)?;
        Ok(&self.map[e.offset..e.offset + e.len])
    }

    /// Where `section` lies in the file, and its hash.
    pub fn place(&self, section: Section) -> Result<(usize, usize, Hash), String> {
        self.directory.place(section).map_err(|e| format!("{}: {e}", self.path.display()))
    }

    /// Whether the artifact contains `section`.
    pub fn has_section(&self, section: Section) -> bool {
        self.directory.has_section(section)
    }
}

impl Directory {
    fn entry(&self, section: Section) -> Result<&Entry, String> {
        self.entries.iter().find(|e| e.section == section).ok_or_else(|| format!("no {section:?} section"))
    }

    /// Whether the directory contains `section`.
    pub fn has_section(&self, section: Section) -> bool {
        self.entries.iter().any(|e| e.section == section)
    }

    /// Where `section` lies in the artifact's file, and its hash.
    pub fn place(&self, section: Section) -> Result<(usize, usize, Hash), String> {
        let e = self.entry(section)?;
        Ok((e.offset, e.len, e.hash))
    }
}

/// The canonical order of the modules `closure` (indices into `imports`, whose entries are a module's imports):
/// Kahn's topological order, the ready module first by `name`.
pub fn canonical_order(closure: &[usize], imports: &dyn Fn(usize) -> Vec<usize>, name: &dyn Fn(usize) -> String) -> Vec<usize> {
    let set: rustc_hash::FxHashSet<usize> = closure.iter().copied().collect();
    let mut pending: rustc_hash::FxHashMap<usize, usize> = rustc_hash::FxHashMap::default();
    let mut importers: rustc_hash::FxHashMap<usize, Vec<usize>> = rustc_hash::FxHashMap::default();
    for &k in closure {
        let is: Vec<usize> = imports(k).into_iter().filter(|j| set.contains(j)).collect();
        pending.insert(k, is.len());
        for j in is { importers.entry(j).or_default().push(k); }
    }
    let mut ready: std::collections::BTreeSet<(String, usize)> =
        closure.iter().filter(|k| pending[k] == 0).map(|&k| (name(k), k)).collect();
    let mut order = Vec::with_capacity(closure.len());
    while let Some((_, k)) = ready.pop_first() {
        order.push(k);
        for &d in importers.get(&k).into_iter().flatten() {
            let p = pending.get_mut(&d).expect("an importer in the closure");
            *p -= 1;
            if *p == 0 { ready.insert((name(d), d)); }
        }
    }
    assert_eq!(order.len(), closure.len(), "an import cycle");
    order
}

#[cfg(test)]
mod tests {
    use super::*;

    fn encode(header: &Header, manifest: &[Import], sections: &[(Section, &[u8])]) -> (Vec<u8>, Hash) {
        let (header, entries) = directory(header, manifest, sections);
        let mut bytes = Vec::new();
        write_image(&mut bytes, &header, &entries, sections).unwrap();
        (bytes, *blake3::hash(&header).as_bytes())
    }

    fn header() -> Header {
        Header { module: "A.B".into(), origin: Origin::Built, base: [7; 32],
            // One module imported twice, as `public import A` and `import all A`: both occurrences stay, in order.
            direct: vec![DirectImport { module: "A".into(), public: true, all: false, meta: false },
                DirectImport { module: "A".into(), public: false, all: true, meta: true }] }
    }

    fn manifest() -> Manifest {
        vec![Import { module: "A".into(), hash: [1; 32], stand_in: false }, Import { module: "Z.Y".into(), hash: [2; 32], stand_in: true }]
    }

    #[test]
    fn an_artifact_maps_back_to_its_header_and_sections() {
        let dir = std::env::temp_dir().join(format!("leap-artifact-test-{}", std::process::id()));
        let region = vec![3u8; 5000];
        let ir = vec![7u8; 100];
        let states = vec![9u8; 64];
        let sections: [(Section, &[u8]); 5] = [
            (Section::Constants, b"consts"), (Section::Entries, &region), (Section::Records, b""),
            (Section::Ir, &ir), (Section::States, &states),
        ];
        let hash = store(&dir, &header(), &manifest(), &sections).unwrap();
        assert_eq!(store(&dir, &header(), &manifest(), &sections).unwrap(), hash);
        assert!(path(&dir, &hash).extension().is_some_and(|e| e == "oleap"));
        let a = Artifact::open(&dir, &hash).unwrap();
        a.verify().unwrap();
        assert_eq!(a.header, header());
        assert_eq!(a.manifest().unwrap(), manifest());
        assert_eq!(a.section(Section::Constants).unwrap(), b"consts");
        assert_eq!(a.section(Section::Entries).unwrap(), &region[..]);
        assert_eq!(a.section(Section::Records).unwrap(), b"");
        assert_eq!(a.section(Section::Ir).unwrap(), &ir[..]);
        assert_eq!(a.section(Section::States).unwrap(), &states[..]);
        assert_eq!(a.place(Section::Entries).unwrap().0 % PAGE, 0);
        assert_eq!(a.place(Section::Ir).unwrap().0 % PAGE, 0);
        assert_eq!(a.place(Section::States).unwrap().0 % PAGE, 0);
        assert!(a.has_section(Section::Ir));
        assert!(a.has_section(Section::States));
        assert!(!a.has_section(Section::Module));
        assert!(a.section(Section::Module).is_err());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn the_hash_covers_every_section_and_import() {
        let (_, h) = encode(&header(), &manifest(), &[(Section::Constants, b"x")]);
        let (_, other_section) = encode(&header(), &manifest(), &[(Section::Constants, b"y")]);
        let mut m2 = manifest();
        m2[1].hash = [3; 32];
        let (_, other_import) = encode(&header(), &m2, &[(Section::Constants, b"x")]);
        assert_ne!(h, other_section);
        assert_ne!(h, other_import);
    }

    #[test]
    fn truncated_or_foreign_files_are_refused() {
        let (bytes, _) = encode(&header(), &manifest(), &[(Section::Constants, b"consts")]);
        for cut in [0, 7, 20, bytes.len() - 1] {
            assert!(Artifact::read_header(&bytes[..cut], &bytes[..cut], 0, cut).is_err(), "cut at {cut}");
        }
        let mut other = bytes.clone();
        other[8] = 9;
        assert!(Artifact::read_header(&other, &other, 0, other.len()).is_err());
    }

    #[test]
    fn a_header_read_without_mapping_is_the_mapping_s() {
        let dir = std::env::temp_dir().join(format!("leap-artifact-header-{}", std::process::id()));
        // A header within a page; a manifest longer than a page, which is not read; and direct imports past the first
        // page, which a second read takes.
        let long: Manifest = (0..200u8).map(|i| Import { module: format!("Some.Long.Module.Name.{i}"), hash: [i; 32], stand_in: false }).collect();
        let mut wide = header();
        wide.direct = (0..200u8).map(|i| DirectImport { module: format!("Some.Long.Module.Name.{i}"), public: i % 2 == 0, all: false, meta: i % 3 == 0 }).collect();
        for (header, manifest) in [(header(), manifest()), (header(), long.clone()), (wide, long)] {
            let sections: [(Section, &[u8]); 2] = [(Section::Constants, b"consts"), (Section::Entries, &[3; 5000])];
            let hash = store(&dir, &header, &manifest, &sections).unwrap();
            let a = Artifact::open(&dir, &hash).unwrap();
            let (h, d) = Artifact::header(&path(&dir, &hash)).unwrap();
            assert_eq!(h, a.header);
            assert_eq!(format!("{d:?}"), format!("{:?}", a.directory()));
            assert_eq!(Artifact::remap(&a.path, &hash, &h, &d).unwrap().manifest().unwrap(), manifest);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn verification_refuses_a_section_whose_bytes_do_not_match_its_digest() {
        let dir = std::env::temp_dir().join(format!("leap-artifact-corrupt-{}", std::process::id()));
        let sections: [(Section, &[u8]); 1] = [(Section::Entries, b"entries")];
        let hash = store(&dir, &header(), &manifest(), &sections).unwrap();
        let path = path(&dir, &hash);
        let mut bytes = std::fs::read(&path).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        std::fs::write(&path, bytes).unwrap();
        let artifact = Artifact::open(&dir, &hash).unwrap();
        assert!(artifact.verify().is_err());
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn canonical_order_is_topological_with_ties_by_name() {
        let names = ["M", "B", "A", "C"];
        let imports = |k: usize| match k { 0 => vec![1, 2, 3], 3 => vec![1], _ => vec![] };
        let order = canonical_order(&[0, 1, 2, 3], &imports, &|k| names[k].to_string());
        assert_eq!(order, [2, 1, 3, 0]);
    }
}
