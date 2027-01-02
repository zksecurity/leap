//! Module artifacts ([design](../../ideas/module-artifacts.md)): one file per module the build made, the only form in
//! which another process imports it. A header (the module, its origin, its import closure with each import's artifact
//! hash), a directory of sections (kind, offset, length, BLAKE3 of the bytes) and the sections, each at a 64-byte
//! boundary, the Lean entries region at a page boundary so that it maps in place. The artifact's hash is BLAKE3 over
//! the header and the directory, which name every section's hash: it pins every byte of the artifact and, through the
//! imports' artifacts ([`Imports`]). Artifacts are named by their hash in a store directory and replaced only by
//! rename, so a mapped artifact never changes. A store's files are checked against their hashes where they enter it
//! from elsewhere ([`Artifact::verify`]: a dependency set's write, a checkpoint's restore); readers of a store take
//! its files as named, so a build maps its dependencies' sections without reading them, and the kernel checks its own
//! section when it imports one. The sections lie in one order ([`FILE_ORDER`]), whatever order their writer gives.
use std::{io::{self, Write}, path::{Path, PathBuf}};

const MAGIC: &[u8; 8] = b"leapmod\0";
/// The version of the container and of every section's encoding. Raised also where an artifact written before must not be
/// read although its layout is the same, since a reader refuses every file of another version.
const VERSION: u32 = 9;
/// The Lean version (`leap/lean-meta/lean-toolchain`), NUL-padded.
const LEAN: &[u8; 32] = &{
    let (v, mut a, mut i) = (env!("LEAN_VERSION").as_bytes(), [0u8; 32], 0);
    assert!(v.len() < 32);
    while i < v.len() {
        a[i] = v[i];
        i += 1;
    }
    a
};
const ALIGN: usize = 64;
/// Page alignment of mapped `.oleap` sections (`4096` bytes). Hosts with a larger OS page size
/// (such as Apple Silicon macOS at 16 KiB) cannot fixed-map individual sections at 4 KiB boundaries
/// without CoW relocation, and instead use a shared region pack (`lean_meta::prepare_startup_pack`).
pub const PAGE: usize = 4096;

pub type Hash = [u8; 32];

/// What each encoding of an artifact's content writes for its fixtures, as BLAKE3 hashes of the bytes: the container
/// (header, imports, directory), the Lean entries region, the constants, the records, the module data, the kernel
/// section and the rows. Each encoding's test (`build::format_fixtures`'s, and the kernel section's beside the kernel worker) writes its
/// fixtures and fails until its hash here is the bytes'; the fixtures cover every case of their encoding. The hashes
/// are the artifacts' format: a change that keeps the bytes keeps it, one that changes them makes every dependency set
/// of the old format unreadable (`bench/artifact-format.py`).
pub const FORMAT: [(&str, &str); 7] = [
    ("container", "7a2495ade3abec13f1cf28d0d99f8674ce998854bf9e212ac31273c47e9d6b90"),
    ("entries", "4462302d1a39a5da6399034d2e3884b9138276ba161ee562fa94c250ef401766"),
    ("constants", "9028a060340d482e11e18cff9b917dcb2cd8a54d835bf8781a77f573e0f7df2d"),
    ("records", "c5bbd43c92d5b90603275ead7d0da0c92c7c900e7c28e3147984fca24d47e837"),
    ("module", "ef773ea0d975e4f35e3d6f1e4966c662c4589a7a18b37389994b9e0d5d015f7e"),
    ("kernel", "389a12c32fa3478993641e9f211e2392efef3d4accb12577918bf8c8fa28f113"),
    ("rows", "33ff013154fc8c871ef40ae40e6f3212a9be4c3cadc2b1a1fcfc8f84649718d1"),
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

/// `bench/artifact-format.py` reads this digest to compare revisions without running BLAKE3.
/// A test checks it against [`format_digest`].
pub const FORMAT_DIGEST: &str = "8dd4e6bb6c34eb7edfeae0264411d43e32764bf1604257b0723480c5ea4c8545";

/// Derive the toolchain identity for a format digest on `(os, arch)`.
fn toolchain_for(digest: &Hash, os: &str, arch: &str) -> Hash {
    if os == "linux" {
        if arch == "x86_64" { return *digest; }
        let mut h = blake3::Hasher::new_derive_key("leap artifact format of an architecture");
        h.update(digest);
        h.update(arch.as_bytes());
        return *h.finalize().as_bytes();
    }
    let mut h = blake3::Hasher::new_derive_key("leap artifact format of a platform");
    h.update(digest);
    h.update(os.as_bytes());
    h.update(b"-");
    h.update(arch.as_bytes());
    *h.finalize().as_bytes()
}

/// The toolchain identity every kernel section of the build names and every dependency set records: on Linux, its
/// format's digest on x86-64 and that digest keyed with the architecture on other Linux architectures; on non-Linux
/// platforms, keyed with `OS-ARCH` (e.g. `macos-aarch64`), so that no artifact, set or server directory
/// (`build::dependency_cache`) of one platform is another's, whatever they hold.
pub fn toolchain() -> Hash {
    let digest = format_digest();
    if cfg!(target_os = "linux") {
        if cfg!(target_arch = "x86_64") { return *digest.as_bytes(); }
        return toolchain_for(digest.as_bytes(), "linux", std::env::consts::ARCH);
    }
    toolchain_for(digest.as_bytes(), std::env::consts::OS, std::env::consts::ARCH)
}

#[test]
fn the_format_digest_is_recorded() {
    let digest = format_digest().to_hex().to_string();
    assert_eq!(FORMAT_DIGEST, digest, "FORMAT changed: set FORMAT_DIGEST to {digest}");
}

#[test]
fn toolchain_key_preserves_linux_values_and_separates_platforms() {
    let sample = [0x42u8; 32];
    let linux_x86_64 = toolchain_for(&sample, "linux", "x86_64");
    let linux_aarch64 = toolchain_for(&sample, "linux", "aarch64");
    let macos_aarch64 = toolchain_for(&sample, "macos", "aarch64");
    // Pin both Linux values and macOS aarch64 as fixed bytes so existing caches cannot drift silently.
    assert_eq!(hex(&linux_x86_64), "4242424242424242424242424242424242424242424242424242424242424242");
    assert_eq!(hex(&linux_aarch64), "4f192130357ccd5d7b1f0268cb277894a040cedd7b545b86da51353f6092c9e4");
    assert_eq!(hex(&macos_aarch64), "24b6370cd66418708f7f54df94bc784b2fb8071cec4c0c51f3e137daeebebdcd");
    assert_eq!(toolchain(), toolchain_for(format_digest().as_bytes(), std::env::consts::OS, std::env::consts::ARCH));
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
    /// The compacted region of cold compiler and LSP/documentation extension entries (`.olean` parts, page-aligned so it maps lazily).
    ColdEntries = 8,
    /// Which constant of the Constants section each row of the Kernel section is (`kernel::recorded`).
    Rows = 9,
    /// The module's references for the language server: the JSON of Lean's `.ilean` file, compressed (`build::ilean`).
    Ilean = 10,
}

/// The order of an artifact's sections in its file: what an importing build reads, then the Constants section, whose
/// theorem-proof nodes end it, then the Kernel, ColdEntries and Ilean sections. A prefix of the file ending at the first
/// proof node thus holds everything an importing build reads but proofs, the kernel's declarations, cold entries and
/// references (`build::dependency_cache`'s deferred tier).
const FILE_ORDER: [Section; 10] = [
    Section::Records, Section::Module, Section::Entries, Section::Ir, Section::States,
    Section::Rows, Section::Constants, Section::Kernel, Section::ColdEntries, Section::Ilean,
];

/// Whether `section` follows the cut of a partial artifact whole (`build::partial`).
fn is_deferred(section: Section) -> bool { file_position(section) > file_position(Section::Constants) }

/// Where `section` lies in [`FILE_ORDER`].
fn file_position(section: Section) -> usize {
    FILE_ORDER.iter().position(|&s| s == section).expect("a section in the file order")
}

/// `sections` in [`FILE_ORDER`].
fn in_file_order<'a>(sections: &[(Section, &'a [u8])]) -> Vec<(Section, &'a [u8])> {
    let mut ordered = sections.to_vec();
    ordered.sort_by_key(|&(section, _)| file_position(section));
    ordered
}

const SECTIONS: [Section; 10] = [
    Section::Constants, Section::Records, Section::Entries, Section::Module, Section::Kernel,
    Section::Ir, Section::States, Section::ColdEntries, Section::Rows, Section::Ilean,
];

/// One more than the largest code of a section.
const SECTION_CODES: usize = Section::Ilean as usize + 1;

impl Section {
    #[inline]
    fn of(code: u32) -> Option<Section> {
        match code {
            1 => Some(Section::Constants),
            2 => Some(Section::Records),
            3 => Some(Section::Entries),
            4 => Some(Section::Module),
            5 => Some(Section::Kernel),
            6 => Some(Section::Ir),
            7 => Some(Section::States),
            8 => Some(Section::ColdEntries),
            9 => Some(Section::Rows),
            10 => Some(Section::Ilean),
            _ => None,
        }
    }
    fn align(self) -> usize {
        if matches!(self, Section::Entries | Section::Ir | Section::States | Section::ColdEntries) { PAGE } else { ALIGN }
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

/// Borrowed view of an [`Import`], avoiding `String` clones for a whole import closure.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ImportRef<'a> {
    pub module: &'a str,
    pub hash: Hash,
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

/// What an artifact says about its module, before what it was built over and its sections.
#[derive(Clone, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub struct Header {
    pub module: String,
    pub origin: Origin,
    /// The identity of the environment of modules the build did not make, which every module of the build imports.
    pub base: Hash,
    pub direct: Vec<DirectImport>,
}

/// What a module was built over: its direct imports outside the toolchain, each with its artifact; one hash that binds every module of its
/// import closure outside the toolchain, each with its artifact and whether that is a stand-in's; and whether any of them is. An artifact is
/// one of a module over given imports when its `Imports` equal those made of them ([`Imports::over`]), all three parts.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Imports {
    /// Each distinct module once, in the order in which the header first names it.
    direct: Vec<Import>,
    closure: Hash,
    stand_ins: bool,
}

impl Imports {
    /// Those of a module whose header names the imports `direct`, in order, and whose import closure outside the toolchain is `closure`,
    /// sorted by module name: an order that the toolchain's modules have no part in, so that everyone who knows the closure makes the same
    /// hash.
    pub fn over<'a>(direct: impl Iterator<Item = &'a str>, closure: impl ExactSizeIterator<Item = ImportRef<'a>>) -> Self {
        // The distinct direct imports by name, each with its place among them and what is found of it.
        let mut wanted: Vec<(&str, usize, Option<Import>)> = direct.enumerate().map(|(place, module)| (module, place, None)).collect();
        wanted.sort_unstable_by_key(|(module, place, _)| (*module, *place));
        wanted.dedup_by_key(|(module, ..)| *module);
        let mut next = 0;
        // Hashed in one go: a closure can have thousands of modules, and a build makes this for each module.
        let mut bytes = Vec::with_capacity(8 + 96 * closure.len());
        bytes.extend_from_slice(&(closure.len() as u64).to_le_bytes());
        let (mut stand_ins, mut before) = (false, None);
        for i in closure {
            assert!(before.is_none_or(|b| b < i.module), "an import closure sorted by name, each module once: {} after {before:?}", i.module);
            before = Some(i.module);
            bytes.extend_from_slice(&i.hash);
            bytes.push(u8::from(i.stand_in));
            bytes.extend_from_slice(&(i.module.len() as u64).to_le_bytes());
            bytes.extend_from_slice(i.module.as_bytes());
            stand_ins |= i.stand_in;
            while wanted.get(next).is_some_and(|(module, ..)| *module < i.module) { next += 1; }
            if let Some((_, _, found)) = wanted.get_mut(next).filter(|(module, ..)| *module == i.module) {
                *found = Some(Import { module: i.module.to_owned(), hash: i.hash, stand_in: i.stand_in });
            }
        }
        wanted.sort_unstable_by_key(|(_, place, _)| *place);
        let direct = wanted.into_iter().filter_map(|(.., found)| found).collect();
        Imports { direct, closure: blake3::derive_key("leap module artifact: import closure", &bytes), stand_ins }
    }

    /// [`Imports::over`] of the header's imports `direct` and `closure` in any order.
    pub fn over_unsorted(direct: &[DirectImport], mut closure: Vec<ImportRef<'_>>) -> Self {
        closure.sort_unstable_by_key(|i| i.module);
        Self::over(direct.iter().map(|d| d.module.as_str()), closure.into_iter())
    }

    /// The direct imports outside the toolchain, each distinct module once, in the order in which the header first names it.
    pub fn direct(&self) -> &[Import] { &self.direct }

    /// Whether the artifact of any module of the import closure is a stand-in's.
    pub fn stand_ins(&self) -> bool { self.stand_ins }
}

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

/// The header with what the module was built over, and the directory. Payloads can be written from their producer buffers.
#[cfg(test)]
fn directory(header: &Header, imports: &Imports, sections: &[(Section, &[u8])]) -> (Vec<u8>, Vec<Entry>) {
    let sections: Vec<(Section, &[u8], Option<Hash>)> = sections.iter().map(|&(s, b)| (s, b, None)).collect();
    directory_prehashed(header, imports, &sections)
}

fn directory_prehashed(header: &Header, imports: &Imports, sections: &[(Section, &[u8], Option<Hash>)]) -> (Vec<u8>, Vec<Entry>) {
    let mut w = W(Vec::with_capacity(1024 + (header.direct.len() + imports.direct.len()) * 80));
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
    w.bytes(&imports.closure);
    w.u32(u32::from(imports.stand_ins));
    w.u32(u32::try_from(imports.direct.len()).expect("direct import count"));
    for i in &imports.direct {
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
    for &(section, bytes, prehashed) in sections {
        assert!(entries.iter().all(|e: &Entry| e.section != section), "section {section:?} twice");
        offset = offset.next_multiple_of(section.align());
        let hash = match prehashed {
            Some(h) => {
                debug_assert_eq!(h, *blake3::hash(bytes).as_bytes(), "precomputed hash mismatch for {section:?}");
                h
            }
            None => *blake3::hash(bytes).as_bytes(),
        };
        entries.push(Entry { section, offset, len: bytes.len(), hash });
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

fn write_image_prehashed(out: &mut impl Write, header: &[u8], entries: &[Entry], sections: &[(Section, &[u8], Option<Hash>)]) -> io::Result<()> {
    out.write_all(header)?;
    let mut end = header.len();
    for (entry, (_, bytes, _)) in entries.iter().zip(sections) {
        out.write_all(&[0; PAGE][..entry.offset - end])?;
        out.write_all(bytes)?;
        end = entry.offset + entry.len;
    }
    out.flush()
}

fn write_image(out: &mut impl Write, header: &[u8], entries: &[Entry], sections: &[(Section, &[u8])]) -> io::Result<()> {
    let sections: Vec<(Section, &[u8], Option<Hash>)> = sections.iter().map(|&(s, b)| (s, b, None)).collect();
    write_image_prehashed(out, header, entries, &sections)
}

/// The path of the artifact with hash `hash` in the store `dir`.
pub fn path(dir: &Path, hash: &Hash) -> PathBuf {
    let hex = blake3::Hash::from_bytes(*hash).to_hex();
    let mut name = [0u8; 70];
    name[..64].copy_from_slice(hex.as_bytes());
    name[64..].copy_from_slice(b".oleap");
    let name = std::str::from_utf8(&name).expect("ASCII hex artifact filename");
    let mut out = PathBuf::with_capacity(dir.as_os_str().len() + 1 + name.len());
    out.push(dir);
    out.push(name);
    out
}

pub fn hex(hash: &Hash) -> String {
    blake3::Hash::from_bytes(*hash).to_hex().to_string()
}

/// The hash that names the artifact at `path` in a store ([`path`]), if one does.
pub fn hash_of(path: &Path) -> Option<Hash> {
    path.file_stem().and_then(|s| s.to_str()).and_then(|s| of_hex(s).ok())
}

pub fn of_hex(s: &str) -> Result<Hash, String> {
    const HEX_LUT: [u8; 256] = {
        let mut t = [0xffu8; 256];
        let mut i = 0u8;
        while i < 10 {
            t[(b'0' + i) as usize] = i;
            i += 1;
        }
        let mut j = 0u8;
        while j < 6 {
            t[(b'a' + j) as usize] = 10 + j;
            t[(b'A' + j) as usize] = 10 + j;
            j += 1;
        }
        t
    };
    let b = s.as_bytes();
    if b.len() != 64 {
        return Err(format!("artifact hash {s}: expected 64 hex bytes, got {}", b.len()));
    }
    let mut out = [0u8; 32];
    let mut bad = 0u8;
    for i in 0..32 {
        let hi = HEX_LUT[b[2 * i] as usize];
        let lo = HEX_LUT[b[2 * i + 1] as usize];
        bad |= hi | lo;
        out[i] = (hi << 4) | lo;
    }
    if bad >= 16 {
        return Err(format!("artifact hash {s}: invalid hex digit"));
    }
    Ok(out)
}

/// Bytes with their BLAKE3.
#[derive(Clone, Copy, Debug)]
pub struct Hashed<'a> {
    bytes: &'a [u8],
    hash: Hash,
}

impl<'a> Hashed<'a> {
    pub fn of(bytes: &'a [u8]) -> Self {
        Self { bytes, hash: *blake3::hash(bytes).as_bytes() }
    }
    pub fn hash(&self) -> Hash { self.hash }
    /// The hash, of `bytes`: the same ones, where they are.
    pub fn of_these(&self, bytes: &[u8]) -> Hash {
        assert!(std::ptr::eq(self.bytes, bytes), "a hash of other bytes");
        self.hash
    }
}

/// Store the artifact of `header`, over `imports`, with `sections`, each with its BLAKE3 when the caller has it, in `dir` under
/// its hash, which it returns. An artifact of that hash already there has these bytes and stays. Nothing compares the
/// sections here: leap-elab stores a module's through `kernel::recorded`, which does.
pub fn store_raw(dir: &Path, header: &Header, imports: &Imports, sections: &[(Section, &[u8], Option<Hash>)]) -> std::io::Result<Hash> {
    let mut ordered = sections.to_vec();
    ordered.sort_by_key(|&(section, _, _)| file_position(section));
    let (header, entries) = directory_prehashed(header, imports, &ordered);
    let hash = *blake3::hash(&header).as_bytes();
    let path = path(dir, &hash);
    if path.try_exists()? { return Ok(hash); }
    std::fs::create_dir_all(dir)?;
    let temp = dir.join(format!(".module-{}", leap_sys::fs::unique_name()));
    let file = std::fs::File::create_new(&temp)?;
    let result = write_image_prehashed(&mut io::BufWriter::with_capacity(256 << 10, file), &header, &entries, &ordered)
        .and_then(|()| std::fs::rename(&temp, path));
    if let Err(e) = result {
        let _ = std::fs::remove_file(&temp);
        return Err(e);
    }
    Ok(hash)
}

/// The user's cache of what leap builds and downloads: `~/.cache/leap`.
pub fn user_cache() -> PathBuf {
    PathBuf::from(std::env::var("HOME").expect("HOME")).join(".cache/leap")
}

/// The record of the partial artifact `hash` in the user's cache `cache` (`build::partial`): `partial/HASH.json`.
pub fn partial_record(cache: &Path, hash: &Hash) -> PathBuf {
    cache.join("partial").join(format!("{}.json", hex(hash)))
}

/// Where the file of the artifact `hash` ends when it is partial: the cut the user's cache records for it. A partial
/// artifact is a prefix of its file, which the record admits wherever the prefix lies (the user's store, a build's, a
/// dependency set's); none for an artifact the cache has no record of.
pub fn recorded_cut(hash: &Hash) -> Result<Option<usize>, String> {
    recorded_cut_by(hash, leap_sys::mmap::unless_limit)
}

/// [`recorded_cut`], an error of reading the record passed through `met`.
pub fn recorded_cut_by(hash: &Hash, met: fn(io::Error) -> io::Error) -> Result<Option<usize>, String> {
    #[derive(serde::Deserialize)]
    struct Cut { cut: u64 }
    let path = partial_record(&user_cache(), hash);
    let bytes = match std::fs::read(&path) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(format!("{}: {}", path.display(), met(e))),
    };
    let Cut { cut } = serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", path.display()))?;
    usize::try_from(cut).map(Some).map_err(|_| format!("{}: cut {cut}", path.display()))
}

/// How much of an artifact's file there is to read: all of it, a partial artifact's prefix up to its cut, or its header with its directory alone.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Extent {
    Whole(usize),
    Cut(usize),
    Header(usize),
}

impl Extent {
    fn len(self) -> usize {
        match self { Extent::Whole(len) | Extent::Cut(len) | Extent::Header(len) => len }
    }
}

/// A mapped artifact: its file whole, or a partial artifact's prefix ([`Artifact::is_partial`]), whose sections past the
/// cut are not there to read.
pub struct Artifact {
    pub path: PathBuf,
    pub file: std::fs::File,
    /// The file's bytes: all of them, or a partial artifact's prefix.
    map: memmap2::Mmap,
    /// The hash it is named by.
    pub hash: Hash,
    pub header: Header,
    directory: Directory,
}

/// Where an artifact's [`Imports`] begin, where its header and directory end, and its directory: read once, so that a
/// reader that keeps it maps the artifact again without reading its header ([`Artifact::remap`]).
#[derive(Clone, Debug, Default, serde::Serialize)]
pub struct Directory {
    imports_at: usize,
    header_len: usize,
    entries: Vec<Entry>,
    /// 1-based index into `entries` by `Section as usize` (`0` = absent), for O(1) section lookup.
    #[serde(skip)]
    section_idx: [u8; SECTION_CODES],
}

impl<'de> serde::Deserialize<'de> for Directory {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(serde::Deserialize)]
        struct Raw {
            imports_at: usize,
            header_len: usize,
            entries: Vec<Entry>,
        }
        let raw = Raw::deserialize(deserializer)?;
        Ok(Self::new(raw.imports_at, raw.header_len, raw.entries))
    }
}

impl Directory {
    /// What the module was built over, from the artifact's header with this directory, `header`.
    pub fn imports(&self, header: &[u8]) -> Result<Imports, String> {
        let mut r = R { b: header.get(..self.header_len).ok_or("artifact header truncated")?, at: self.imports_at };
        let flag = |r: &mut R<'_>| match r.u32()? { x @ 0..=1 => Ok(x != 0), x => Err(format!("import flags {x}")) };
        let closure = r.hash()?;
        let stand_ins = flag(&mut r)?;
        let direct = (0..r.u32()?).map(|_| {
            let hash = r.hash()?;
            let stand_in = flag(&mut r)?;
            Ok(Import { module: r.str()?, hash, stand_in })
        }).collect::<Result<Vec<Import>, String>>()?;
        let directory_at = self.header_len - 8 - 56 * self.entries.len();
        if !stand_ins && direct.iter().any(|i| i.stand_in) { return Err("it is over no stand-in, and a direct import is one".into()); }
        if r.at != directory_at { return Err(format!("its imports end at {}, not at the directory, {directory_at}", r.at)); }
        Ok(Imports { direct, closure, stand_ins })
    }

    fn new(imports_at: usize, header_len: usize, entries: Vec<Entry>) -> Self {
        let mut section_idx = [0u8; SECTION_CODES];
        for (i, e) in entries.iter().enumerate() {
            let slot = &mut section_idx[e.section as usize];
            if *slot == 0 && i < u8::MAX as usize {
                *slot = (i + 1) as u8;
            }
        }
        Self { imports_at, header_len, entries, section_idx }
    }

    pub fn clear(&mut self) {
        self.entries = Vec::new();
        self.section_idx = [0; SECTION_CODES];
    }

    pub fn encode_flat(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&(self.imports_at as u64).to_le_bytes());
        out.extend_from_slice(&(self.header_len as u64).to_le_bytes());
        let count = u8::try_from(self.entries.len()).expect("artifact section count fits in u8");
        out.push(count);
        for e in &self.entries {
            out.push(e.section as u8);
            out.extend_from_slice(&(e.offset as u64).to_le_bytes());
            out.extend_from_slice(&(e.len as u64).to_le_bytes());
            out.extend_from_slice(&e.hash);
        }
    }

    /// `cur` past a directory that [`Directory::encode_flat`] wrote, if [`Directory::decode_flat`] reads it.
    pub fn skip_flat(cur: &mut &[u8]) -> Option<()> {
        let (sections, rest) = cur.get(17..)?.split_at_checked(*cur.get(16)? as usize * 49)?;
        for section in sections.chunks_exact(49) { Section::of(section[0] as u32)?; }
        *cur = rest;
        Some(())
    }

    pub fn decode_flat(cur: &mut &[u8]) -> Option<Self> {
        fn take<'a>(cur: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
            let (head, tail) = cur.split_at_checked(n)?;
            *cur = tail;
            Some(head)
        }
        let imports_at = usize::try_from(u64::from_le_bytes(take(cur, 8)?.try_into().ok()?)).ok()?;
        let header_len = usize::try_from(u64::from_le_bytes(take(cur, 8)?.try_into().ok()?)).ok()?;
        let count = take(cur, 1)?[0] as usize;
        let raw = take(cur, count.checked_mul(49)?)?;
        let mut entries = Vec::with_capacity(count);
        for rec in raw.chunks_exact(49) {
            let section = Section::of(rec[0] as u32)?;
            let offset = usize::try_from(u64::from_le_bytes(rec[1..9].try_into().unwrap())).ok()?;
            let len = usize::try_from(u64::from_le_bytes(rec[9..17].try_into().unwrap())).ok()?;
            let hash: Hash = rec[17..49].try_into().unwrap();
            entries.push(Entry { section, offset, len, hash });
        }
        Some(Directory::new(imports_at, header_len, entries))
    }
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
    fn str_slice(&mut self) -> Result<&'a str, String> {
        let n = self.u32()? as usize;
        let s = std::str::from_utf8(self.take(n)?).map_err(|e| format!("artifact name: {e}"))?;
        self.take(self.at.next_multiple_of(8) - self.at)?;
        Ok(s)
    }
    fn str(&mut self) -> Result<String, String> {
        self.str_slice().map(str::to_owned)
    }
}

/// Map an immutable file read-only: callers only pass files that are written atomically by rename and never mutated
/// in place.
pub fn map_immutable(file: &std::fs::File) -> io::Result<memmap2::Mmap> {
    leap_sys::mmap::map_immutable(file)
}

/// Map a file of a snapshot: an optional one for a caller that goes on without it, also at a limit.
pub fn map_snapshot(file: &std::fs::File, is_optional: bool) -> io::Result<memmap2::Mmap> {
    if is_optional { leap_sys::mmap::try_map_immutable(file) } else { leap_sys::mmap::map_immutable(file) }
}

/// Map a byte range of an immutable file read-only from the host page it starts in, returning `(mmap, prefix)`
/// where `&mmap[prefix..prefix + len]` is the requested slice.
pub fn map_immutable_range(file: &std::fs::File, offset: usize, len: usize) -> io::Result<(memmap2::Mmap, usize)> {
    leap_sys::mmap::map_immutable_range(file, offset, len)
}

/// A build maps a dependency's artifact to read a few of its sections: their pages, and those around them when memory
/// allows. A section read whole is requested whole ([`Artifact::section`]).
fn advise(map: &memmap2::Mmap) -> io::Result<()> {
    map.advise(leap_sys::mmap::scattered_reads())
}

/// Reusable buffer size for streaming artifact verification (sequential kernel readahead without mmap page faults).
pub const VERIFY_BUF: usize = 256 * 1024;

fn read_at_retry(file: &std::fs::File, buf: &mut [u8], offset: u64) -> io::Result<usize> {
    use std::os::unix::fs::FileExt;
    loop {
        match file.read_at(buf, offset) {
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            other => return other,
        }
    }
}

impl Artifact {
    /// Map the artifact with hash `hash` in the store `dir`.
    pub fn open(dir: &Path, hash: &Hash) -> Result<Artifact, String> {
        Self::map(&path(dir, hash), hash)
    }

    /// Map the artifact at `path`, named by `hash`, checking that its header parses and that every section lies in the
    /// file, or, for a partial artifact the user's cache records, that the file is the prefix the record's cut ends; its
    /// bytes are taken as named ([`Artifact::verify`] checks them).
    pub fn map(path: &Path, hash: &Hash) -> Result<Artifact, String> {
        let fail = |e: String| format!("{}: {e}", path.display());
        let file = std::fs::File::open(path).map_err(|e| fail(leap_sys::mmap::unless_limit(e).to_string()))?;
        Self::map_file(path, file, hash)
    }

    /// Map an already-opened artifact file descriptor (avoiding a second open after caller-side checks).
    pub fn map_file(path: &Path, file: std::fs::File, hash: &Hash) -> Result<Artifact, String> {
        let fail = |e: String| format!("{}: {e}", path.display());
        let map = map_immutable(&file).map_err(|e| fail(e.to_string()))?;
        advise(&map).map_err(|e| fail(e.to_string()))?;
        let (header, imports_at, entries, header_len) = Self::read_header_of(hash, &map, &map, 0, map.len()).map_err(fail)?;
        Ok(Artifact { path: path.to_path_buf(), file, map, hash: *hash, header, directory: Directory::new(imports_at, header_len, entries) })
    }

    /// Read only the [`Origin`] byte from an artifact's fixed header prefix without mapping the file or parsing
    /// its import list and section directory.
    pub fn read_origin(path: &Path) -> Result<Origin, String> {
        use std::io::Read;
        let fail = |e: String| format!("{}: {e}", path.display());
        let mut file = std::fs::File::open(path).map_err(|e| fail(leap_sys::mmap::unless_limit(e).to_string()))?;
        let file_len = file.metadata().map_err(|e| fail(e.to_string()))?.len() as usize;
        let prefix_len = 16 + LEAN.len() + 8;
        let mut buf = vec![0u8; prefix_len];
        file.read_exact(&mut buf).map_err(|e| fail(e.to_string()))?;
        let mut r = R { b: &buf, at: 0 };
        if r.take(8).map_err(fail)? != MAGIC { return Err(fail("not a module artifact".into())); }
        let version = r.u32().map_err(fail)?;
        if version != VERSION { return Err(fail(format!("artifact format {version}, not {VERSION}"))); }
        let header_len = r.u32().map_err(fail)? as usize;
        if header_len < prefix_len || header_len > file_len {
            return Err(fail("artifact header length invalid".into()));
        }
        if r.take(LEAN.len()).map_err(fail)? != LEAN { return Err(fail("an artifact of another Lean version".into())); }
        match r.take(8).map_err(fail)?[0] {
            0 => Ok(Origin::Built),
            1 => Ok(Origin::StandIn),
            2 => Ok(Origin::Bootstrap),
            o => Err(fail(format!("artifact origin {o}"))),
        }
    }

    /// The header and directory of the artifact at `path`, named by `hash`, read without mapping it, for
    /// [`Artifact::remap`]: a build reads every dependency's header and maps the few artifacts whose sections it reads.
    pub fn header(path: &Path, hash: &Hash) -> Result<(Header, Directory), String> {
        let (header, directory, _) = Self::header_file(path, hash)?;
        Ok((header, directory))
    }

    /// Like [`Artifact::header`], returning the opened file handle so callers can `read_exact_at` a single
    /// small section without mapping or unmapping the artifact.
    pub fn header_file(path: &Path, hash: &Hash) -> Result<(Header, Directory, std::fs::File), String> {
        use std::os::unix::fs::FileExt;
        let fail = |e: String| format!("{}: {e}", path.display());
        let file = std::fs::File::open(path).map_err(|e| fail(leap_sys::mmap::unless_limit(e).to_string()))?;
        // Only the pages read: readahead around them would read the artifact's first sections into the page cache.
        lean_rt::region::try_advise_random(&file, 0, 0).map_err(|e| fail(e.to_string()))?;
        let len = file.metadata().map_err(|e| fail(e.to_string()))?.len() as usize;
        let read = |at: usize, n: usize| -> Result<Vec<u8>, String> {
            let mut b = vec![0; n];
            file.read_exact_at(&mut b, at as u64).map_err(|e| fail(e.to_string()))?;
            Ok(b)
        };
        // The header's first page and the directory at its end; what the module was built over, between them, is not read. The header's length follows the magic and the format version.
        let mut head = read(0, len.min(PAGE))?;
        let header_len = head.get(12..16).map_or(0, |l| u32::from_le_bytes(l.try_into().unwrap()) as usize).min(len);
        if head.len() < header_len && Self::read_head(&head).is_err() {
            // Direct imports past the first page.
            head = read(0, header_len)?;
        }
        let tail_at = header_len.saturating_sub(8 + 56 * SECTIONS.len());
        let tail = if header_len <= head.len() { head[tail_at..header_len].to_vec() } else { read(tail_at, header_len - tail_at)? };
        let (header, imports_at, entries, header_len) = Self::read_header_of(hash, &head, &tail, tail_at, len).map_err(fail)?;
        Ok((header, Directory::new(imports_at, header_len, entries), file))
    }

    /// Map the artifact at `path`, named by `hash`, whose header and directory an earlier read took ([`Artifact::header`],
    /// [`Artifact::directory`]).
    pub fn remap(path: &Path, hash: &Hash, header: &Header, directory: &Directory) -> Result<Artifact, String> {
        let fail = |e: String| format!("{}: {e}", path.display());
        let file = std::fs::File::open(path).map_err(|e| fail(leap_sys::mmap::unless_limit(e).to_string()))?;
        let map = map_immutable(&file).map_err(|e| fail(e.to_string()))?;
        advise(&map).map_err(|e| fail(e.to_string()))?;
        directory.readable(hash, map.len()).map_err(fail)?;
        Ok(Artifact { path: path.to_path_buf(), file, map, hash: *hash, header: header.clone(), directory: directory.clone() })
    }

    /// Check `bytes`, the prefix up to `cut` of the artifact named `hash` (`build::partial`): its header and directory
    /// hash to `hash`, every section that ends by the cut has its directory hash, the cut is at the Constants section's
    /// first theorem-proof node (`proof_at`: where in a Constants section of the given length, of which the bytes are
    /// a prefix holding the node tables, the proof nodes begin), and only sections that [`is_deferred`] names follow.
    pub fn check_prefix(bytes: &[u8], hash: &Hash, cut: usize, proof_at: impl Fn(&[u8], usize) -> Result<usize, String>) -> Result<(), String> {
        if bytes.len() != cut { return Err(format!("{} bytes, not the cut {cut}", bytes.len())); }
        let (_, _, header_len) = Self::read_head(bytes)?;
        if header_len > cut { return Err("the cut falls in the header".into()); }
        if blake3::hash(&bytes[..header_len]).as_bytes() != hash { return Err("the header and directory are not the artifact's".into()); }
        // The one directory that reads back over a file cut at `cut`.
        let (_, _, entries, _) = Self::read_header(bytes, bytes, 0, Extent::Cut(cut))?;
        let mut at_proofs = false;
        for e in &entries {
            let end = e.offset + e.len;
            if e.section == Section::Constants {
                if e.offset >= cut { return Err("the cut is before the Constants section".into()); }
                let present = &bytes[e.offset..end.min(cut)];
                if e.offset + proof_at(present, e.len)? != cut { return Err("the cut is not at the Constants section's first proof node".into()); }
                at_proofs = true;
            }
            if end <= cut {
                if blake3::hash(&bytes[e.offset..end]).as_bytes() != &e.hash { return Err(format!("section {:?} is not its directory's", e.section)); }
            } else if e.offset < cut && e.section != Section::Constants {
                return Err(format!("the cut falls in section {:?}", e.section));
            } else if e.offset >= cut && !is_deferred(e.section) {
                return Err(format!("section {:?} after the cut", e.section));
            }
        }
        if !at_proofs { return Err("no Constants section".into()); }
        Ok(())
    }

    /// The header and the directory that `bytes` are, of the artifact `hash`, whose file is not here.
    pub fn header_alone(bytes: &[u8], hash: &Hash) -> Result<(Header, Directory), String> {
        if blake3::hash(bytes).as_bytes() != hash { return Err("the header and directory are not the artifact's".into()); }
        let (header, imports_at, entries, header_len) = Self::read_header(bytes, bytes, 0, Extent::Header(bytes.len()))?;
        Ok((header, Directory::new(imports_at, header_len, entries)))
    }

    /// The header that `bytes`, a file's first bytes up to its imports at least, begin with.
    pub fn head(bytes: &[u8]) -> Result<Header, String> {
        Self::read_head(bytes).map(|(header, _, _)| header)
    }

    /// The bytes that the artifact's hash is of: its header and directory.
    pub fn header_bytes(&self) -> &[u8] { &self.map[..self.directory.header_len] }

    /// The artifact's directory, for [`Artifact::remap`].
    pub fn directory(&self) -> &Directory {
        &self.directory
    }

    /// Whether `other` is of the same elaboration as this one: both have the same imports and the same in every section but the kernel's, which a
    /// module gets anew when it is checked again over other builds of its imports.
    pub fn is_elaborated_as(&self, other: &Artifact) -> bool {
        let sections = |a: &Artifact| -> Vec<(u32, Hash)> { a.directory.entries.iter().filter(|e| e.section != Section::Kernel).map(|e| (e.section as u32, e.hash)).collect() };
        self.header.module == other.header.module && self.header.direct == other.header.direct && sections(self) == sections(other)
    }

    /// Whether the file is a partial artifact's prefix, which lacks the sections past its cut.
    pub fn is_partial(&self) -> bool {
        self.map.len() < self.directory.end()
    }

    /// Check a partial artifact's prefix against `digest`, its record's BLAKE3 of the prefix, and its header and
    /// directory against the artifact's hash: what [`Artifact::verify`] checks of a complete artifact.
    pub fn verify_prefix(&self, digest: &str) -> Result<(), String> {
        let fail = |e: String| format!("{}: {e}", self.path.display());
        if !self.is_partial() { return Err(fail("a complete artifact, not a prefix".into())); }
        let header = *blake3::hash(&self.map[..self.directory.header_len]).as_bytes();
        if header != self.hash { return Err(fail(format!("its header hashes to {}", hex(&header)))); }
        let mut hasher = blake3::Hasher::new();
        for chunk in self.map.chunks(VERIFY_BUF) { hasher.update(chunk); }
        if hasher.finalize().to_hex().as_str() != digest { return Err(fail("not the prefix its record names".into())); }
        Ok(())
    }

    /// Check that the header and directory hash to the artifact's name and every section to its directory entry.
    ///
    /// Streams `self.file` sequentially with `read_at` into a bounded buffer rather than scanning `self.map`, so
    /// that full verification faults no lazy section into the process's page tables.
    pub fn verify(&self) -> Result<(), String> {
        let mut buf = vec![0u8; VERIFY_BUF];
        self.verify_with_buf(&mut buf)
    }

    /// Like [`Artifact::verify`], reusing caller-provided scratch storage `buf` (at least one byte).
    pub fn verify_with_buf(&self, buf: &mut [u8]) -> Result<(), String> {
        assert!(!buf.is_empty(), "verify buffer must be non-empty");
        let fail = |e: String| format!("{}: {e}", self.path.display());
        let expected_end = self.directory.entries.last().map_or(self.directory.header_len, |e| e.offset + e.len);
        if self.map.len() != expected_end {
            return Err(fail(format!("{} bytes, not the {expected_end} its directory names", self.map.len())));
        }
        struct Stream<'a> {
            file: &'a std::fs::File,
            path: &'a Path,
            buf: &'a mut [u8],
            file_pos: usize,
            buf_pos: usize,
            buf_end: usize,
        }
        impl<'a> Stream<'a> {
            fn pos(&self) -> usize {
                self.file_pos - (self.buf_end - self.buf_pos)
            }
            fn advance_to(&mut self, target: usize, mut hasher: Option<&mut blake3::Hasher>) -> Result<(), String> {
                while self.pos() < target {
                    if self.buf_pos == self.buf_end {
                        let n = read_at_retry(self.file, self.buf, self.file_pos as u64)
                            .map_err(|e| format!("{}: {e}", self.path.display()))?;
                        if n == 0 {
                            return Err(format!("{}: artifact truncated at {}", self.path.display(), self.file_pos));
                        }
                        self.file_pos += n;
                        self.buf_pos = 0;
                        self.buf_end = n;
                    }
                    let take = (target - self.pos()).min(self.buf_end - self.buf_pos);
                    if let Some(h) = hasher.as_deref_mut() {
                        h.update(&self.buf[self.buf_pos..self.buf_pos + take]);
                    }
                    self.buf_pos += take;
                }
                Ok(())
            }
        }
        let mut s = Stream { file: &self.file, path: &self.path, buf, file_pos: 0, buf_pos: 0, buf_end: 0 };
        let mut header_hasher = blake3::Hasher::new();
        s.advance_to(self.directory.header_len, Some(&mut header_hasher))?;
        let hash = *header_hasher.finalize().as_bytes();
        if hash != self.hash {
            return Err(format!("{}: its header hashes to {}", self.path.display(), hex(&hash)));
        }
        for e in &self.directory.entries {
            if e.offset > s.pos() {
                s.advance_to(e.offset, None)?;
            }
            let mut sec_hasher = blake3::Hasher::new();
            s.advance_to(e.offset + e.len, Some(&mut sec_hasher))?;
            if sec_hasher.finalize().as_bytes() != &e.hash {
                return Err(format!("{}: {:?} content hash mismatch", self.path.display(), e.section));
            }
        }
        if s.buf_pos < s.buf_end {
            return Err(fail("trailing module artifact bytes".into()));
        }
        let mut extra = [0u8; 1];
        if read_at_retry(&self.file, &mut extra, expected_end as u64).map_err(|e| fail(e.to_string()))? != 0 {
            return Err(fail("trailing module artifact bytes".into()));
        }
        Ok(())
    }

    /// What the module was built over.
    pub fn imports(&self) -> Result<Imports, String> {
        self.directory.imports(self.header_bytes()).map_err(|e| format!("{}: {e}", self.path.display()))
    }

    /// [`Artifact::read_header`] of the file of `len` bytes of the artifact `hash`: complete, or else the partial
    /// artifact's prefix the user's cache records it cut at `len`.
    fn read_header_of(hash: &Hash, head: &[u8], tail: &[u8], tail_at: usize, len: usize) -> Result<(Header, usize, Vec<Entry>, usize), String> {
        Self::read_header(head, tail, tail_at, Extent::Whole(len)).or_else(|whole| match recorded_cut(hash)? {
            Some(cut) if cut == len => Self::read_header(head, tail, tail_at, Extent::Cut(len)),
            _ => Err(whole),
        })
    }

    /// The header, where its imports begin, the directory and the header's length, of the file of `extent` that
    /// `head` begins, `tail` holding its bytes from `tail_at` to at least the header's end. The directory ends the header,
    /// so it is read from the header's end and the imports between them are not touched ([`Artifact::imports`] reads them).
    fn read_header(head: &[u8], tail: &[u8], tail_at: usize, extent: Extent) -> Result<(Header, usize, Vec<Entry>, usize), String> {
        let (header, imports_at, header_len) = Self::read_head(head)?;
        if header_len > extent.len() { return Err("artifact header length exceeds file".into()); }
        // The directory: its section count and a reserved word, then 56 bytes per section, up to the header's end. Of the
        // section counts the format allows, exactly one reads back as a directory that lays out the whole file.
        let directories: Vec<Vec<Entry>> = (1..=SECTIONS.len())
            .filter_map(|n| Self::read_directory(tail, tail_at, extent, header_len, n, imports_at).ok()).collect();
        let [entries] = <[Vec<Entry>; 1]>::try_from(directories).map_err(|d| format!("{} readings of the section directory", d.len()))?;
        Ok((header, imports_at, entries, header_len))
    }

    /// The header up to its imports, where the imports begin and the header's length, from `b`, which begins the
    /// file and holds at least that much of it.
    fn read_head(b: &[u8]) -> Result<(Header, usize, usize), String> {
        let mut r = R { b, at: 0 };
        if r.take(8)? != MAGIC { return Err("not a module artifact".into()); }
        let version = r.u32()?;
        if version != VERSION { return Err(format!("artifact format {version}, not {VERSION}")); }
        let header_len = r.u32()? as usize;
        r.b = &b[..header_len.min(b.len())];
        if r.take(LEAN.len())? != LEAN { return Err("an artifact of another Lean version".into()); }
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

    /// The directory of `n` sections that ends the header of `header_len` bytes of a file of `extent`, after the
    /// imports at `imports_at`, from `tail`, the file's bytes from `tail_at`: when it reads back as one, its sections
    /// lie in [`FILE_ORDER`] from the header to the file's end, or, for a partial artifact's prefix, past its cut, which
    /// lies within the Constants section, the Kernel, ColdEntries and Ilean sections after.
    fn read_directory(tail: &[u8], tail_at: usize, extent: Extent, header_len: usize, n: usize, imports_at: usize) -> Result<Vec<Entry>, String> {
        let at = header_len.checked_sub(8 + 56 * n).filter(|&at| at >= imports_at + 4 && at >= tail_at).ok_or("no room for the directory")?;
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
            if Some(offset) != end.checked_next_multiple_of(section.align()) || offset.checked_add(size).is_none_or(|end| matches!(extent, Extent::Whole(len) if end > len)) {
                return Err(format!("section {section:?} at {offset}+{size} outside the file"));
            }
            if entries.last().is_some_and(|e| file_position(e.section) >= file_position(section)) {
                return Err(format!("section {section:?} out of the file order"));
            }
            end = offset + size;
            entries.push(Entry { section, offset, len: size, hash });
        }
        let directory = Directory::new(imports_at, header_len, entries);
        match extent {
            Extent::Whole(len) if directory.end() != len => Err("trailing module artifact bytes".into()),
            Extent::Header(len) if header_len != len => Err("bytes after the directory".into()),
            Extent::Cut(cut) if !(cut < directory.end() && directory.cut_at(cut)) => Err(format!("no partial artifact's cut at {cut}")),
            _ => Ok(directory.entries),
        }
    }

    fn entry(&self, section: Section) -> Result<&Entry, String> {
        self.directory.entry(section).map_err(|e| format!("{}: {e}", self.path.display()))
    }

    /// The entry of `section` when its bytes are in the file: a partial artifact lacks those past its cut.
    fn readable_entry(&self, section: Section) -> Result<&Entry, String> {
        let e = self.entry(section)?;
        if e.offset + e.len > self.map.len() {
            return Err(format!("{}: its {section:?} section lies past the partial artifact's cut, {}", self.path.display(), self.map.len()));
        }
        Ok(e)
    }

    /// The bytes of `section`, requesting the whole section into page cache.
    pub fn section(&self, section: Section) -> Result<&[u8], String> {
        let e = self.readable_entry(section)?;
        // Its caller reads it whole: one request for its pages.
        if e.len >= 64 * 1024 {
            let start = e.offset - e.offset % PAGE;
            self.map.advise_range(memmap2::Advice::WillNeed, start, e.offset + e.len - start).map_err(|err| err.to_string())?;
        }
        Ok(&self.map[e.offset..e.offset + e.len])
    }

    /// The mapping and the range of `section` in it, the file closed: for a reader that keeps more sections mapped than
    /// it may hold files open.
    pub fn into_section(self, section: Section) -> Result<(memmap2::Mmap, std::ops::Range<usize>), String> {
        let e = self.readable_entry(section)?;
        let range = e.offset..e.offset + e.len;
        Ok((self.map, range))
    }

    /// [`Artifact::into_section`] of the bytes of `section` the file has, as [`Artifact::section_prefix`] gives them.
    pub fn into_section_prefix(self, section: Section) -> Result<(memmap2::Mmap, std::ops::Range<usize>), String> {
        let e = self.entry(section)?;
        let end = (e.offset + e.len).min(self.map.len());
        let range = e.offset.min(end)..end;
        Ok((self.map, range))
    }

    /// The bytes of `section` without requesting the whole section into page cache (for sparse header/index reads).
    pub fn section_lazy(&self, section: Section) -> Result<&[u8], String> {
        let e = self.readable_entry(section)?;
        Ok(&self.map[e.offset..e.offset + e.len])
    }

    /// The bytes of `section` the file has: all of them, or those before a partial artifact's cut.
    pub fn section_prefix(&self, section: Section) -> Result<&[u8], String> {
        let e = self.entry(section)?;
        let end = (e.offset + e.len).min(self.map.len());
        Ok(&self.map[e.offset.min(end)..end])
    }

    /// Where `section` lies in the file, and its hash.
    pub fn place(&self, section: Section) -> Result<(usize, usize, Hash), String> {
        self.directory.place(section).map_err(|e| format!("{}: {e}", self.path.display()))
    }

    /// Whether the artifact contains `section`.
    pub fn has_section(&self, section: Section) -> bool {
        self.directory.has_section(section)
    }

    /// Whether any section body of the artifact contains `needle` as a contiguous byte sequence: of a complete artifact,
    /// as a partial one lacks some.
    pub fn contains_bytes(&self, needle: &[u8]) -> Result<bool, String> {
        if self.is_partial() {
            return Err(format!("{}: a partial artifact, whose sections past its cut are not here to search", self.path.display()));
        }
        if needle.is_empty() {
            return Ok(false);
        }
        let finder = memchr::memmem::Finder::new(needle);
        Ok(self.directory.entries.iter().any(|e| finder.find(&self.map[e.offset..e.offset + e.len]).is_some()))
    }
}

impl Directory {
    #[inline]
    fn entry(&self, section: Section) -> Result<&Entry, String> {
        let idx = self.section_idx[section as usize];
        if idx != 0 {
            if let Some(e) = self.entries.get((idx - 1) as usize) {
                return Ok(e);
            }
        }
        Err(format!("no {section:?} section"))
    }

    /// Whether the directory contains `section`.
    #[inline]
    pub fn has_section(&self, section: Section) -> bool {
        self.section_idx[section as usize] != 0
    }

    /// Where `section` lies in the artifact's file, and its hash.
    pub fn place(&self, section: Section) -> Result<(usize, usize, Hash), String> {
        let e = self.entry(section)?;
        Ok((e.offset, e.len, e.hash))
    }

    /// Where the artifact's file ends, complete.
    pub fn end(&self) -> usize {
        self.entries.last().map_or(self.header_len, |e| e.offset + e.len)
    }

    /// How many bytes of the file of `len` bytes of the artifact `hash` there are to read: all of a complete file, a
    /// partial artifact's prefix up to the cut the user's cache records for it. Another length is an error, as a
    /// mapping past the file's end reads zeros or faults.
    pub fn readable(&self, hash: &Hash, len: usize) -> Result<usize, String> {
        let end = self.end();
        if len == end { return Ok(len); }
        match recorded_cut(hash)? {
            Some(cut) if cut == len && len < end && self.cut_at(cut) => Ok(len),
            _ => Err(format!("{len} bytes, not the {end} its directory names")),
        }
    }

    /// Whether `cut` may end a partial artifact of this directory: within its Constants section, every section after
    /// that a deferred one ([`is_deferred`]).
    fn cut_at(&self, cut: usize) -> bool {
        let Ok(c) = self.entry(Section::Constants) else { return false };
        c.offset < cut && cut <= c.offset + c.len
            && self.entries.iter().all(|e| e.offset + e.len <= c.offset + c.len || is_deferred(e.section))
    }

    /// Whether the bytes of `section`, which the artifact has, lie within the file's first `readable` bytes
    /// ([`Directory::readable`]).
    pub fn within(&self, section: Section, readable: usize) -> bool {
        self.entry(section).is_ok_and(|e| e.offset + e.len <= readable)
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

    fn store_over(dir: &Path, header: &Header, imports: &Imports, sections: &[(Section, &[u8])]) -> std::io::Result<Hash> {
        store_raw(dir, header, imports, &sections.iter().map(|&(s, b)| (s, b, None)).collect::<Vec<_>>())
    }

    fn store(dir: &Path, header: &Header, closure: &[Import], sections: &[(Section, &[u8])]) -> std::io::Result<Hash> {
        store_over(dir, header, &over(header, closure), sections)
    }

    fn encode(header: &Header, closure: &[Import], sections: &[(Section, &[u8])]) -> (Vec<u8>, Hash) {
        let sections = &in_file_order(sections)[..];
        let (header, entries) = directory(header, &over(header, closure), sections);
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

    fn over(header: &Header, closure: &[Import]) -> Imports {
        Imports::over_unsorted(&header.direct, closure.iter().map(|i| ImportRef { module: &i.module, hash: i.hash, stand_in: i.stand_in }).collect())
    }

    /// What a module's import closure decides of its artifact: each part, whatever the order it is given in.
    #[test]
    fn imports_bind_the_closure_s_modules_and_artifacts() {
        let import = |module: &str, n: u8, stand_in| Import { module: module.into(), hash: [n; 32], stand_in };
        let base = [import("A", 1, false), import("Deep.B", 2, false), import("Z", 3, false)];
        let is = over(&header(), &base);
        // `A`, which the header names twice, is a direct import once; no other module is one.
        assert_eq!((is.direct(), is.stand_ins()), (&base[..1], false));
        for order in [[2, 1, 0], [1, 0, 2]] { assert_eq!(over(&header(), &order.map(|i| base[i].clone())), is); }
        let other = |change: &dyn Fn(&mut Vec<Import>)| { let mut closure = base.to_vec(); change(&mut closure); over(&header(), &closure) };
        for at in 0..3 {
            for changed in [other(&|c| c[at].hash[31] ^= 1), other(&|c| c[at].stand_in = true), other(&|c| { c.remove(at); })] { assert_ne!(changed, is); }
            assert!(other(&|c| c[at].stand_in = true).stand_ins());
        }
        assert_ne!(other(&|c| c.push(import("Y", 4, false))), is);
        // Two artifacts that change places.
        assert_ne!(other(&|c| { let (a, b) = (c[1].hash, c[2].hash); c[1].hash = b; c[2].hash = a; }), is);
        // A toolchain module that the header names is no import here, and changes nothing.
        let mut more = header();
        more.direct.insert(0, DirectImport { module: "Init".into(), public: true, all: false, meta: false });
        assert_eq!(over(&more, &base), is);
        // The direct imports come in the header's order.
        more.direct.insert(0, DirectImport { module: "Z".into(), public: true, all: false, meta: false });
        assert_eq!(over(&more, &base).direct().iter().map(|i| i.module.as_str()).collect::<Vec<_>>(), ["Z", "A"]);
        assert!(std::panic::catch_unwind(|| over(&header(), &[base[0].clone(), base[0].clone()])).is_err(), "a module twice");
    }

    fn manifest() -> Vec<Import> {
        vec![Import { module: "A".into(), hash: [1; 32], stand_in: false }, Import { module: "Z.Y".into(), hash: [2; 32], stand_in: true }]
    }

    #[test]
    fn an_artifact_maps_back_to_its_header_and_sections() {
        let dir = std::env::temp_dir().join(format!("leap-artifact-test-{}", std::process::id()));
        let region = vec![3u8; 5000];
        let ir = vec![7u8; 100];
        let states = vec![9u8; 64];
        let cold = vec![11u8; 128];
        let sections: [(Section, &[u8]); 6] = [
            (Section::Constants, b"consts"), (Section::Entries, &region), (Section::Records, b""),
            (Section::Ir, &ir), (Section::States, &states), (Section::ColdEntries, &cold),
        ];
        let hash = store(&dir, &header(), &manifest(), &sections).unwrap();
        assert_eq!(store(&dir, &header(), &manifest(), &sections).unwrap(), hash);
        assert!(path(&dir, &hash).extension().is_some_and(|e| e == "oleap"));
        let a = Artifact::open(&dir, &hash).unwrap();
        a.verify().unwrap();
        assert_eq!(a.header, header());
        assert_eq!(a.imports().unwrap(), over(&header(), &manifest()));
        assert_ne!(a.imports().unwrap(), over(&header(), &manifest()[..1]));
        // Imports that count one less than there are, with it before the directory: refused by their reader itself.
        let at = a.directory().imports_at + 32 + 4;
        let mut bytes = std::fs::read(path(&dir, &hash)).unwrap();
        assert_eq!(bytes[at..at + 4], 1u32.to_le_bytes());
        bytes[at..at + 4].copy_from_slice(&0u32.to_le_bytes());
        let short = dir.join("short.oleap");
        std::fs::write(&short, bytes).unwrap();
        let error = Artifact::map(&short, &hash).unwrap().imports().unwrap_err();
        assert!(error.contains("not at the directory"), "{error}");
        assert_eq!(a.section(Section::Constants).unwrap(), b"consts");
        assert_eq!(a.section(Section::Entries).unwrap(), &region[..]);
        assert_eq!(a.section(Section::Records).unwrap(), b"");
        assert_eq!(a.section(Section::Ir).unwrap(), &ir[..]);
        assert_eq!(a.section(Section::States).unwrap(), &states[..]);
        assert_eq!(a.section(Section::ColdEntries).unwrap(), &cold[..]);
        assert_eq!(a.place(Section::Entries).unwrap().0 % PAGE, 0);
        assert_eq!(a.place(Section::Ir).unwrap().0 % PAGE, 0);
        assert_eq!(a.place(Section::States).unwrap().0 % PAGE, 0);
        assert_eq!(a.place(Section::ColdEntries).unwrap().0 % PAGE, 0);
        assert!(a.has_section(Section::Ir));
        assert!(a.has_section(Section::States));
        assert!(a.has_section(Section::ColdEntries));
        assert!(!a.has_section(Section::Module));
        assert!(a.section(Section::Module).is_err());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// Sections lie in the file order whatever order their writer gives, with the deferred tier's parts last; a file
    /// whose directory leaves that order does not read back.
    #[test]
    fn sections_lie_in_the_file_order() {
        let sections: [(Section, &[u8]); 4] =
            [(Section::ColdEntries, b"cold"), (Section::Kernel, b"kernel"), (Section::Constants, b"c"), (Section::Records, b"r")];
        let mut reversed = sections;
        reversed.reverse();
        let (bytes, hash) = encode(&header(), &manifest(), &sections);
        assert_eq!(encode(&header(), &manifest(), &reversed), (bytes.clone(), hash));
        let dir = std::env::temp_dir().join(format!("leap-artifact-order-{}", std::process::id()));
        let hash = store(&dir, &header(), &manifest(), &sections).unwrap();
        let a = Artifact::open(&dir, &hash).unwrap();
        let at = |s| a.place(s).unwrap().0;
        assert!(at(Section::Records) < at(Section::Constants) && at(Section::Constants) < at(Section::Kernel) && at(Section::Kernel) < at(Section::ColdEntries));
        // The directory's Records and Constants entries swapped (both 64-byte aligned): in the file, Constants before Records.
        let (mut swapped, _) = encode(&header(), &manifest(), &sections);
        let (header_len, entries) = { let d = a.directory(); (d.header_len, d.entries.clone()) };
        let index = |s| entries.iter().position(|e: &Entry| e.section == s).unwrap();
        let code_at = |i: usize| header_len - 56 * (entries.len() - i);
        let (r, c) = (index(Section::Records), index(Section::Constants));
        swapped[code_at(r)..code_at(r) + 4].copy_from_slice(&(Section::Constants as u32).to_le_bytes());
        swapped[code_at(c)..code_at(c) + 4].copy_from_slice(&(Section::Records as u32).to_le_bytes());
        assert!(Artifact::read_header(&swapped, &swapped, 0, Extent::Whole(swapped.len())).is_err());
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

    /// A partial artifact's prefix reads back as one only cut within its Constants section, the Kernel, ColdEntries and
    /// Ilean sections after.
    #[test]
    fn a_prefix_reads_back_cut_in_its_constants_section() {
        let sections: [(Section, &[u8]); 5] = [(Section::Ilean, b"references"), (Section::Records, b"records"),
            (Section::Constants, &[5; 300]), (Section::Kernel, b"kernel"), (Section::ColdEntries, &[6; 5000])];
        let (bytes, _) = encode(&header(), &manifest(), &sections);
        let (_, _, entries, _) = Artifact::read_header(&bytes, &bytes, 0, Extent::Whole(bytes.len())).unwrap();
        let at = |s| entries.iter().find(|e: &&Entry| e.section == s).unwrap().offset;
        let cut = |n: usize| Artifact::read_header(&bytes[..n], &bytes[..n], 0, Extent::Cut(n));
        // The header alone: neither shorter nor longer, and of its artifact alone.
        let (_, _, _, header_len) = Artifact::read_header(&bytes, &bytes, 0, Extent::Whole(bytes.len())).unwrap();
        let alone = |n: usize| Artifact::header_alone(&bytes[..n], blake3::hash(&bytes[..n]).as_bytes());
        assert_eq!(alone(header_len).unwrap().1.entries.iter().map(|e| (e.offset, e.len, e.hash)).collect::<Vec<_>>(), entries.iter().map(|e| (e.offset, e.len, e.hash)).collect::<Vec<_>>());
        assert_eq!(alone(header_len).unwrap().1.imports(&bytes[..header_len]), Directory::new(Artifact::read_header(&bytes, &bytes, 0, Extent::Whole(bytes.len())).unwrap().1, header_len, entries.clone()).imports(&bytes));
        assert!(alone(header_len - 1).is_err() && alone(header_len + 1).is_err() && Artifact::header_alone(&bytes[..header_len], &[0; 32]).is_err());
        assert!(cut(at(Section::Constants) + 100).is_ok());
        assert!(cut(at(Section::Constants) + 300).is_ok());
        for n in [at(Section::Constants), at(Section::Records) + 3, at(Section::Kernel) + 2, at(Section::ColdEntries) + 10, at(Section::Ilean) + 4] {
            assert!(cut(n).is_err(), "cut at {n}");
        }
        assert!(Artifact::read_header(&bytes[..at(Section::Constants) + 100], &bytes, 0, Extent::Whole(at(Section::Constants) + 100)).is_err());
    }

    #[test]
    fn truncated_or_foreign_files_are_refused() {
        let (bytes, _) = encode(&header(), &manifest(), &[(Section::Constants, b"consts")]);
        for cut in [0, 7, 20, bytes.len() - 1] {
            assert!(Artifact::read_header(&bytes[..cut], &bytes[..cut], 0, Extent::Whole(cut)).is_err(), "cut at {cut}");
        }
        let mut other = bytes.clone();
        other[8] = VERSION as u8 + 1;
        assert!(Artifact::read_header(&other, &other, 0, Extent::Whole(other.len())).is_err());
    }

    #[test]
    fn a_header_read_without_mapping_is_the_mapping_s() {
        let dir = std::env::temp_dir().join(format!("leap-artifact-header-{}", std::process::id()));
        // A header within a page; imports longer than a page, which are not read; and direct imports past the first
        // page, which a second read takes.
        let long: Vec<Import> = (0..200u8).map(|i| Import { module: format!("Some.Long.Module.Name.{i}"), hash: [i; 32], stand_in: false }).collect();
        let mut wide = header();
        wide.direct = (0..200u8).map(|i| DirectImport { module: format!("Some.Long.Module.Name.{i}"), public: i % 2 == 0, all: false, meta: i % 3 == 0 }).collect();
        for (header, closure) in [(header(), manifest()), (header(), long.clone()), (wide, long)] {
            let sections: [(Section, &[u8]); 2] = [(Section::Constants, b"consts"), (Section::Entries, &[3; 5000])];
            let hash = store(&dir, &header, &closure, &sections).unwrap();
            let a = Artifact::open(&dir, &hash).unwrap();
            let (h, d) = Artifact::header(&path(&dir, &hash), &hash).unwrap();
            assert_eq!(h, a.header);
            assert_eq!(format!("{d:?}"), format!("{:?}", a.directory()));
            assert_eq!(Artifact::remap(&a.path, &hash, &h, &d).unwrap().imports().unwrap(), over(&header, &closure));
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn verification_refuses_a_section_whose_bytes_do_not_match_its_digest() {
        let dir = std::env::temp_dir().join(format!("leap-artifact-corrupt-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let sections: [(Section, &[u8]); 1] = [(Section::Entries, b"entries")];
        let hash = store(&dir, &header(), &manifest(), &sections).unwrap();
        let path = path(&dir, &hash);
        let mut bytes = std::fs::read(&path).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        std::fs::write(&path, bytes).unwrap();
        let artifact = Artifact::open(&dir, &hash).unwrap();
        assert!(artifact.verify().is_err());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn streaming_verification_covers_header_manifest_eager_lazy_truncation_and_large_sections() {
        let dir = std::env::temp_dir().join(format!("leap-artifact-stream-verify-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let module_bytes = b"{\"module\":\"A.B\"}".to_vec();
        let kernel_bytes = vec![0x22u8; 4096];
        let records_bytes = vec![0x33u8; 512];
        let entries_bytes = vec![0x44u8; 6000];
        // Lazy/never-read sections larger than VERIFY_BUF to exercise multi-chunk streaming across alignment padding.
        let const_bytes = vec![0x55u8; VERIFY_BUF + 13_337];
        let cold_bytes = vec![0x66u8; VERIFY_BUF + 4_097];
        let ir_bytes = vec![0x77u8; 8192];
        let states_bytes = vec![0x88u8; 4096];
        let sections: [(Section, &[u8]); 8] = [
            (Section::Module, &module_bytes),
            (Section::Constants, &const_bytes),
            (Section::Kernel, &kernel_bytes),
            (Section::Records, &records_bytes),
            (Section::Entries, &entries_bytes),
            (Section::ColdEntries, &cold_bytes),
            (Section::Ir, &ir_bytes),
            (Section::States, &states_bytes),
        ];
        let hash = store(&dir, &header(), &manifest(), &sections).unwrap();
        let art_path = path(&dir, &hash);
        let orig = std::fs::read(&art_path).unwrap();
        let mut buf = vec![0u8; VERIFY_BUF];

        // Baseline valid artifact verifies cleanly (also with a tiny buffer to test boundary chunking).
        let a = Artifact::open(&dir, &hash).unwrap();
        a.verify_with_buf(&mut buf).unwrap();
        let mut small = [0u8; 73];
        a.verify_with_buf(&mut small).unwrap();

        // 1. Corrupt header (module name byte) -> header hash mismatch.
        let mut bad_hdr = orig.clone();
        let mod_pos = orig.windows(3).position(|w| w == b"A.B").unwrap();
        bad_hdr[mod_pos] ^= 1;
        std::fs::write(&art_path, &bad_hdr).unwrap();
        let err = Artifact::open(&dir, &hash).unwrap().verify_with_buf(&mut buf).unwrap_err();
        assert!(err.contains("its header hashes to"), "unexpected header err: {err}");

        // 2. A byte of an import's hash -> header hash mismatch.
        let mut bad_man = orig.clone();
        bad_man[a.directory.imports_at + 4] ^= 1;
        std::fs::write(&art_path, &bad_man).unwrap();
        let err = Artifact::open(&dir, &hash).unwrap().verify_with_buf(&mut buf).unwrap_err();
        assert!(err.contains("its header hashes to"), "unexpected manifest err: {err}");

        // 3. Corrupt every eager and lazy/never-read section individually (start, middle, end).
        for &(sec, _) in &sections {
            let (off, len, _) = a.place(sec).unwrap();
            for flip_at in [off, off + len / 2, off + len - 1] {
                let mut bad = orig.clone();
                bad[flip_at] ^= 0x80;
                std::fs::write(&art_path, &bad).unwrap();
                let err = Artifact::open(&dir, &hash).unwrap().verify_with_buf(&mut buf).unwrap_err();
                assert!(err.contains(&format!("{sec:?} content hash mismatch")), "sec={sec:?} flip={flip_at}: {err}");
            }
        }

        // 4. Truncation after open fails cleanly without SIGBUS.
        std::fs::write(&art_path, &orig).unwrap();
        let opened = Artifact::open(&dir, &hash).unwrap();
        std::fs::OpenOptions::new().write(true).open(&art_path).unwrap().set_len((orig.len() - 17) as u64).unwrap();
        let err = opened.verify_with_buf(&mut buf).unwrap_err();
        assert!(err.contains("artifact truncated"), "unexpected truncation err: {err}");

        // 5. Appending trailing bytes after open is caught by verify_with_buf's EOF probe (both with large buffer
        //    reading past expected_end into buf and with an exact-sized buffer hitting the final read_at probe).
        std::fs::write(&art_path, &orig).unwrap();
        let opened_buf = Artifact::open(&dir, &hash).unwrap();
        let opened_probe = Artifact::open(&dir, &hash).unwrap();
        std::fs::OpenOptions::new().append(true).open(&art_path).unwrap().write_all(&[0xEE]).unwrap();
        let err = opened_buf.verify_with_buf(&mut buf).unwrap_err();
        assert!(err.contains("trailing module artifact bytes"), "unexpected trailing buf err: {err}");
        let mut exact_buf = vec![0u8; orig.len()];
        let err = opened_probe.verify_with_buf(&mut exact_buf).unwrap_err();
        assert!(err.contains("trailing module artifact bytes"), "unexpected trailing probe err: {err}");

        // 6. Replacement with trailing bytes before open is rejected by Artifact::open.
        let mut trailing = orig.clone();
        trailing.push(0);
        std::fs::write(&art_path, &trailing).unwrap();
        assert!(Artifact::open(&dir, &hash).is_err());

        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn contains_bytes_scans_section_bodies_only() {
        let dir = std::env::temp_dir().join(format!("leap-artifact-contains-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let sections: [(Section, &[u8]); 2] = [
            (Section::Module, b"{\"module\":\"A.B\"}"),
            (Section::Constants, b"\xffprefix /checkout-a/Src/Foo.lean suffix\x00"),
        ];
        let hash = store(&dir, &header(), &manifest(), &sections).unwrap();
        let a = Artifact::open(&dir, &hash).unwrap();
        assert!(a.contains_bytes(b"/checkout-a/Src/Foo.lean").unwrap());
        assert!(!a.contains_bytes(b"/checkout-b/Src/Foo.lean").unwrap());
        assert!(a.contains_bytes(b"\xffprefix").unwrap());
        assert!(a.contains_bytes(b"suffix\x00").unwrap());
        assert!(!a.contains_bytes(b"}\xffprefix").unwrap());
        assert!(!a.contains_bytes(b"").unwrap());
        assert!(!a.contains_bytes(b"leapmod\0").unwrap(), "must scan section bodies, not container header");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn canonical_order_is_topological_with_ties_by_name() {
        let names = ["M", "B", "A", "C"];
        let imports = |k| match k { 0 => vec![1, 2, 3], 3 => vec![1], _ => vec![] };
        let order = canonical_order(&[0, 1, 2, 3], &imports, &|k| names[k].to_string());
        assert_eq!(order, [2, 1, 3, 0]);
    }

    #[test]
    fn of_hex_roundtrips_and_rejects_invalid_inputs() {
        let h = *blake3::hash(b"wave3e-of-hex").as_bytes();
        let lower = hex(&h);
        let upper = lower.to_ascii_uppercase();
        assert_eq!(of_hex(&lower).unwrap(), h);
        assert_eq!(of_hex(&upper).unwrap(), h);
        assert!(of_hex(&lower[..63]).is_err());
        assert!(of_hex(&format!("{lower}0")).is_err());
        let mut bad_char = lower.clone();
        bad_char.replace_range(10..11, "g");
        assert!(of_hex(&bad_char).is_err());
        let mut bad_non_ascii = lower;
        bad_non_ascii.replace_range(0..2, "é");
        assert!(of_hex(&bad_non_ascii).is_err());
    }

    #[test]
    fn path_matches_join_format() {
        let h = *blake3::hash(b"artifact-path-test").as_bytes();
        let expected_name = format!("{}.oleap", hex(&h));
        for dir in ["", "/", "/tmp/store", "/tmp/store/", "relative/dir"] {
            let d = Path::new(dir);
            assert_eq!(path(d, &h), d.join(&expected_name), "dir={dir:?}");
        }
    }

    #[test]
    fn directory_section_index_round_trips_and_clears() {
        let h1 = *blake3::hash(b"sec-entries").as_bytes();
        let h2 = *blake3::hash(b"sec-ir").as_bytes();
        let dir = Directory::new(
            64,
            256,
            vec![
                Entry { section: Section::Entries, offset: 4096, len: 128, hash: h1 },
                Entry { section: Section::Ir, offset: 8192, len: 256, hash: h2 },
            ],
        );
        let check = |d: &Directory| {
            assert!(d.has_section(Section::Entries));
            assert!(d.has_section(Section::Ir));
            assert!(!d.has_section(Section::ColdEntries));
            assert!(!d.has_section(Section::Kernel));
            assert_eq!(d.place(Section::Entries).unwrap(), (4096, 128, h1));
            assert_eq!(d.place(Section::Ir).unwrap(), (8192, 256, h2));
            assert!(d.place(Section::ColdEntries).is_err());
        };
        check(&dir);

        let mut flat = Vec::new();
        dir.encode_flat(&mut flat);
        let mut cur = flat.as_slice();
        let from_flat = Directory::decode_flat(&mut cur).expect("decode_flat");
        assert!(cur.is_empty());
        check(&from_flat);

        let json = serde_json::to_vec(&dir).unwrap();
        let from_json: Directory = serde_json::from_slice(&json).unwrap();
        check(&from_json);

        let mut cleared = from_flat;
        cleared.clear();
        assert!(!cleared.has_section(Section::Entries));
        assert!(!cleared.has_section(Section::Ir));
        assert!(cleared.place(Section::Entries).is_err());
    }

    #[test]
    fn a_given_section_hash_gives_the_same_artifact() {
        let base = std::env::temp_dir().join(format!("leap-artifact-prehashed-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let dir1 = base.join("a");
        let dir2 = base.join("b");
        let header = Header {
            origin: Origin::Built,
            base: [7u8; 32],
            module: "Test.Prehashed".to_owned(),
            direct: vec![DirectImport { module: "Init".to_owned(), public: true, all: false, meta: false }],
        };
        let imports = over(&header, &[Import { module: "A".into(), hash: [9u8; 32], stand_in: false }]);
        let c_bytes = b"constants-payload";
        let r_bytes = b"records-payload";
        let m_bytes = b"{\"module\":false}";
        let k_bytes = b"kernel-payload";
        let h1 = store_over(
            &dir1,
            &header,
            &imports,
            &[
                (Section::Constants, c_bytes),
                (Section::Records, r_bytes),
                (Section::Module, m_bytes),
                (Section::Kernel, k_bytes),
            ],
        )
        .unwrap();
        let h2 = store_raw(
            &dir2,
            &header,
            &imports,
            &[
                (Section::Constants, c_bytes, Some(*blake3::hash(c_bytes).as_bytes())),
                (Section::Records, r_bytes, Some(*blake3::hash(r_bytes).as_bytes())),
                (Section::Module, m_bytes, None),
                (Section::Kernel, k_bytes, None),
            ],
        )
        .unwrap();
        assert_eq!(h1, h2);
        assert_eq!(
            std::fs::read(path(&dir1, &h1)).unwrap(),
            std::fs::read(path(&dir2, &h2)).unwrap(),
        );
        let _ = std::fs::remove_dir_all(&base);
    }
}
